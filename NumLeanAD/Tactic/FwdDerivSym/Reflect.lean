import NumLeanAD.Tactic.FwdDerivSym.Preprocess
import NumLeanAD.Tactic.FwdDerivSym.ProductContext

namespace NumLean.Tactic.FwdDerivSym

open Lean Meta

private structure SharedTerm where
  expr : Expr
  type : Expr
  deriving Inhabited

private structure ReflectedGoal where
  scalar : SharedTerm
  sourceTangent : SharedTerm
  sourcePoint : SharedTerm
  structures : CalculusStructures
  fn : SharedTerm
  x : SharedTerm
  y : SharedTerm
  xdx : SharedTerm
  outputType : SharedTerm
  context : ContextId

private structure S2Execution where
  goal : ReflectedGoal
  analysis : DependencyResult
  recipe : ProjectionRecipe
  stats : Option SharingStats

private partial def auditDAG (roots : Array Expr) : Nat × Nat × PHashSet Lean.Meta.Sym.ExprPtr :=
  let rec visit (expr : Expr) (seen : PHashSet Lean.Meta.Sym.ExprPtr) : Nat × Nat × PHashSet Lean.Meta.Sym.ExprPtr :=
    let ptr : Lean.Meta.Sym.ExprPtr := { expr }
    if seen.contains ptr then (0, 1, seen) else
      let seen := seen.insert ptr
      let children := match expr with
        | .app f a => #[f, a]
        | .lam _ t b _ | .forallE _ t b _ => #[t, b]
        | .letE _ t v b _ => #[t, v, b]
        | .mdata _ b | .proj _ _ b => #[b]
        | _ => #[]
      children.foldl (init := (1, 0, seen)) fun (nodes, hits, seen) child =>
        let (childNodes, childHits, seen) := visit child seen
        (nodes + childNodes, hits + childHits, seen)
  roots.foldl (init := (0, 0, {})) fun (nodes, hits, seen) root =>
    let (rootNodes, rootHits, seen) := visit root seen
    (nodes + rootNodes, hits + rootHits, seen)

private def importTerm (expr : Expr) : Lean.Meta.Sym.SymM SharedTerm := do
  let expr ← Lean.Meta.Sym.shareCommon expr
  let type ← Lean.Meta.Sym.inferType expr
  let type ← Lean.Meta.Sym.shareCommon type
  if expr.hasExprMVar || expr.hasLevelMVar || type.hasExprMVar || type.hasLevelMVar then
    throwError "fwd_deriv_sym: unstable reflected expression or inferred type"
  pure { expr, type }

private def render (expr : Expr) : Lean.Meta.Sym.SymM String :=
  return (← ppExpr expr).pretty

private def reflectGoal (p : Preprocessed) (config : Config) : Lean.Meta.Sym.SymM (ReflectedGoal × Option SharingStats) := do
  let start ← if config.profile then IO.monoNanosNow else pure 0
  let scalar ← importTerm p.scalar
  let sourceTangent ← importTerm p.sourceTangent
  let sourcePoint ← importTerm p.sourcePoint
  let structureTerms ← p.structures.roots.mapM importTerm
  let structures : CalculusStructures := {
    field := structureTerms[0]!.expr
    sourceNormedAddCommGroup := structureTerms[1]!.expr
    sourceNormedSpace := structureTerms[2]!.expr
    targetNormedAddCommGroup := structureTerms[3]!.expr
    targetNormedSpace := structureTerms[4]!.expr
    sourceTopology := structureTerms[5]!.expr
    targetTopology := structureTerms[6]!.expr
    sourceFiberedAddTorsor := structureTerms[7]!.expr
    targetFiberedAddTorsor := structureTerms[8]!.expr }
  let fn ← importTerm p.fn
  let x ← importTerm p.x
  let y ← importTerm p.y
  let xdx ← importTerm p.xdx
  let outputType ← importTerm p.outputType
  let terms := #[scalar, sourceTangent, sourcePoint, fn, x, y, xdx, outputType] ++ structureTerms
  for term in terms do
    term.expr.checkMaxShared "fwd_deriv_sym expression"
    term.type.checkMaxShared "fwd_deriv_sym inferred type"
    let _ ← Lean.Meta.Sym.getMaxFVar? term.expr
    let _ ← Lean.Meta.Sym.getMaxFVar? term.type
  let context ← registerContext p.localContext
  let stats ← if config.profile then
    let roots := terms.flatMap fun term => #[term.expr, term.type]
    let (nodes, hits, _) := auditDAG roots
    let (_, uniqueTypes) := terms.foldl
        (init := (({} : PHashSet Lean.Meta.Sym.ExprPtr), 0)) fun (seen, count) term =>
      let ptr : Lean.Meta.Sym.ExprPtr := { expr := term.type }
      if seen.contains ptr then (seen, count) else (seen.insert ptr, count + 1)
    let elapsed := (← IO.monoNanosNow) - start
    let stats : SharingStats := {
      uniqueDagNodes := nodes, repeatedDagEdges := hits,
      uniqueTypePointers := uniqueTypes, reflectionNs := elapsed }
    modifyDomainState fun s => { s with sharingChecks := stats }
    pure (some stats)
  else pure none
  pure ({ scalar, sourceTangent, sourcePoint, structures, fn, x, y, xdx, outputType, context }, stats)

private def renderOption : Option Expr → Lean.Meta.Sym.SymM String
  | some e => render e
  | none => pure "<empty>"

private def renderReport (execution : S2Execution) (config : Config) : Lean.Meta.Sym.SymM ReflectionReport := do
  let start ← if config.profile then IO.monoNanosNow else pure 0
  let report : ReflectionReport := {
    context := execution.goal.context.index
    scalar := ← render execution.goal.scalar.expr
    function := ← render execution.goal.fn.expr
    point := ← render execution.goal.x.expr
    primal := ← render execution.goal.y.expr
    dualInput := ← render execution.goal.xdx.expr
    outputType := ← render execution.goal.outputType.expr
    dependencies := execution.analysis.bits.toBools
    dependencyKind := toString (repr execution.analysis.kind)
    selectedSlots := execution.recipe.selectedSlots
    primalProductType := ← renderOption execution.recipe.primalProductType
    tangentProductType := ← renderOption execution.recipe.tangentProductType
    projectionShape := toString (repr execution.recipe.paths)
    compressedPoint := ← renderOption execution.recipe.compressedX
    compressedDualInput := ← renderOption execution.recipe.compressedXdx
    restrictedBody := ← render execution.recipe.restrictedBody
    stats := execution.stats
  }
  if config.profile then
    let elapsed := (← IO.monoNanosNow) - start
    pure { report with stats := report.stats.map fun stats => { stats with renderingNs := elapsed } }
  else pure report

private def executeS2 (p : Preprocessed) (config : Config) : Lean.Meta.Sym.SymM S2Execution := do
  let (goal, baseStats) ← reflectGoal p config
  let dependencyStart ← if config.profile then IO.monoNanosNow else pure 0
  let context ← reflectProductContextExact goal.x.expr goal.scalar.expr goal.sourceTangent.expr
    goal.sourcePoint.expr goal.structures
  let analysis ← analyzeDependencyDAG goal.context context goal.y.expr
  let dependencyNs ← if config.profile then (· - dependencyStart) <$> IO.monoNanosNow else pure 0
  let recipeStart ← if config.profile then IO.monoNanosNow else pure 0
  let recipe ← buildProjectionRecipe context analysis.bits goal.xdx.expr goal.y.expr
  let recipeNs ← if config.profile then (· - recipeStart) <$> IO.monoNanosNow else pure 0
  let stats := baseStats.map fun stats => { stats with
    dependencyNodes := analysis.stats.uniqueNodes
    dependencyMemoHits := analysis.stats.memoHits
    dependencyCacheHits := analysis.stats.cacheHits
    dependencyCacheMisses := analysis.stats.cacheMisses
    bitsetUnions := analysis.stats.bitsetUnions
    selectedDimensions := recipe.selectedSlots.size
    replacementNodes := recipe.replacementNodes
    replacementPointerReuse := recipe.pointerReuse
    dependencyNs := dependencyNs
    recipeNs := recipeNs }
  pure { goal, analysis, recipe, stats }

/-- Execute S2 and render only at the diagnostic API boundary. -/
def reflectReport (p : Preprocessed) (config : Config) : Lean.Meta.Sym.SymM ReflectionReport := do
  renderReport (← executeS2 p config) config

end NumLean.Tactic.FwdDerivSym
