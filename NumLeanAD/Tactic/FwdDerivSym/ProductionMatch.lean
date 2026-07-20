import NumLeanAD.Tactic.FwdDerivSym.Pattern
import NumLeanAD.Tactic.FwdDerivSym.ProductContext
import NumLeanAD.AD.ProductProjection

namespace NumLean.Tactic.FwdDerivSym

open Lean Meta

inductive ProductionRejection where
  | malformedTarget | targetOutput | targetMetavariables | targetArgumentMetavariables (index : Nat)
  | targetOutputTypeMetavariables | targetUniverseMetavariables
  | patternMismatch | resultDimensions | universeMapping
  | recursivePremise (binder : Nat) | forallRecursivePremise (binder : Nat)
  | propositionPremise (binder : Nat) | autoParamPremise (binder : Nat)
  | undeterminedData (binder : Nat) | instanceSynthesis (binder : Nat)
  | unresolvedArgument (binder : Nat) | outputUnassigned | outputType
  | unstableExpression | temporaryLocal | theoremApplicationType
  | productCoherence (message : String) | exception (message : String)
  | depthLimit | stepLimit | cycle
  deriving Inhabited, BEq, Hashable, Repr

structure ProductionPhaseStats where
  setupNs : Nat := 0
  patternNs : Nat := 0
  coarseCaptureSkips : Nat := 0
  recursiveDispatchNs : Nat := 0
  structuralDispatchNs : Nat := 0
  argumentsNs : Nat := 0
  outputNs : Nat := 0
  stabilityNs : Nat := 0
  rollbackNs : Nat := 0
  resharingNs : Nat := 0
  projectionExactStructureNs : Nat := 0
  projectionParallelDescriptorNs : Nat := 0
  projectionSourceStructureDecompositionNs : Nat := 0
  projectionProductProgramNs : Nat := 0
  projectionReplacementNs : Nat := 0
  projectionChildTargetNs : Nat := 0
  projectionChildSearchNs : Nat := 0
  projectionCompatibilityNs : Nat := 0
  termDimensions : Nat := 0
  universeDimensions : Nat := 0
  pendingArguments : Nat := 0
  synthesizedInstances : Nat := 0
  deriving Inhabited, Repr

abbrev SolutionId := Nat

structure SolutionRef where
  id : SolutionId
  generation : Nat
  deriving Inhabited, BEq, Hashable, Repr

inductive StructuralRecipeKind where
  | identity | constant | projection | productProjection
  deriving Inhabited, BEq, Hashable, Repr

inductive ArgumentPlan where
  | expression (value : Expr)
  | instance (value : Expr)
  | child (ref : SolutionRef)
  deriving Inhabited

structure ProductProjectionPayload where
  scalar : Expr
  structures : CalculusStructures
  projection : Expr
  compressedX : Expr
  restrictedFn : Expr
  parentFn : Expr
  parentX : Expr
  parentY : Expr
  parentXdx : Expr
  descriptor : ProjectionRecipe
  child? : Option SolutionRef := none
  deriving Inhabited

/-- Complete binder-indexed recipe data. Every registered theorem binder has one plan. -/
structure RuleRecipe where
  structural? : Option StructuralRecipeKind := none
  productProjection? : Option ProductProjectionPayload := none
  ruleName : Name
  universes : List Level
  arguments : Array ArgumentPlan
  output : Expr
  owner : ContextId
  generation : Nat := 0
  arenaIndex : Nat := 0
  deriving Inhabited

structure ProductionMatch where
  rule : Name
  recipe? : Option RuleRecipe
  rejection? : Option ProductionRejection
  stats : ProductionPhaseStats := {}
  depth : Nat := 0
  targetDagSize : Nat := 0
  deriving Inhabited

structure ProductionSearchContext where
  target : Expr
  targetArgs : Array Expr
  normalizedTargetArgs : Array Expr
  x : Expr
  y : Expr
  keyTarget : Expr
  keyHash : UInt64
  preparationNs : Nat
  callerOutput : MVarId
  outputType : Expr
  allowedFVars : FVarIdSet
  lineage : ContextId
  profile : Bool
  debugProjectionLeafMemo : Bool
  debugCoarseCaptureGuard : Bool

structure ProductionSelection where
  recipe? : Option RuleRecipe
  attempts : Array ProductionMatch
  rejectionCounts : Std.HashMap ProductionRejection Nat
  elapsedNs : Nat
  recipes : Array RuleRecipe := #[]
  successCacheHits : Nat := 0
  failureCacheHits : Nat := 0
  maxRecursionDepth : Nat := 0
  stepsUsed : Nat := 0
  candidatesAttempted : Nat := 0
  orderedFailures : Array ProductionRejection := #[]
  primaryFailure? : Option ProductionRejection := none
  stabilityCacheHits : Nat := 0
  stabilityCacheMisses : Nat := 0
  targetPreparationNs : Nat := 0
  cacheNs : Nat := 0
  coarseLookupNs : Nat := 0
  recipeTreeNs : Nat := 0
  finalAuditNs : Nat := 0
  projectionPromotionAuditNs : Nat := 0
  uninstrumentedNs : Nat := 0

def ProductionRejection.publicName : ProductionRejection → String
  | .malformedTarget => "malformed target"
  | .targetOutput => "invalid target output"
  | .targetMetavariables => "target metavariables"
  | .targetArgumentMetavariables i => s!"target argument {i} has metavariables"
  | .targetOutputTypeMetavariables => "output type metavariables"
  | .targetUniverseMetavariables => "target universe metavariables"
  | .patternMismatch => "pattern mismatch"
  | .resultDimensions => "result dimension mismatch"
  | .universeMapping => "universe mapping failed"
  | .recursivePremise i => s!"recursive premise {i} failed"
  | .forallRecursivePremise i => s!"forall-recursive premise {i} is unsupported"
  | .propositionPremise i => s!"proposition premise {i} is unsupported"
  | .autoParamPremise i => s!"auto-param premise {i} is unsupported"
  | .undeterminedData i => s!"data binder {i} is undetermined"
  | .instanceSynthesis i => s!"instance binder {i} could not be synthesized"
  | .unresolvedArgument i => s!"argument {i} is unresolved"
  | .outputUnassigned => "candidate output is unassigned"
  | .outputType => "candidate output has the wrong type"
  | .unstableExpression => "unstable candidate expression"
  | .temporaryLocal => "candidate references a temporary local"
  | .theoremApplicationType => "theorem application has the wrong type"
  | .productCoherence _ => "product calculus coherence failed"
  | .exception _ => "candidate elaboration failed"
  | .depthLimit => "depth limit reached"
  | .stepLimit => "step limit reached"
  | .cycle => "recursive search cycle"

def ProductionSelection.recipeDag? (selection : ProductionSelection) : Option RecipeDagReport := do
  let root ← selection.recipe?
  let mut incoming := Array.replicate selection.recipes.size 0
  let mut edgeCount := 0
  for recipe in selection.recipes do
    for plan in recipe.arguments do
      if let .child ref := plan then
        incoming := incoming.set! ref.id (incoming[ref.id]! + 1)
        edgeCount := edgeCount + 1
  let nodes := selection.recipes.mapIdx fun id recipe =>
    let children := recipe.arguments.filterMap fun
      | .child ref => some ref.id
      | _ => none
    let kind := match recipe.structural? with
      | none => .rule
      | some .identity => .identity
      | some .constant => .constant
      | some .projection => .rule
      | some .productProjection => .productProjection
    { id, rule := recipe.ruleName, kind, children, incomingReferences := incoming[id]! }
  let reusedChildReferences := incoming.foldl (init := 0) fun reused count =>
    reused + (if count > 1 then count - 1 else 0)
  some { nodes, rootId := root.arenaIndex, edgeCount, reusedChildReferences }

def ProductionSelection.orderedRejectionCounts
    (selection : ProductionSelection) : Array (ProductionRejection × Nat) :=
  selection.orderedFailures.foldl (init := #[]) fun result reason =>
    if result.any (·.1 == reason) then result
    else result.push (reason, selection.rejectionCounts[reason]?.getD 0)

def ProductionSelection.rejectionSummary (selection : ProductionSelection) : String :=
  String.intercalate ", " <| selection.orderedRejectionCounts.toList.map fun (reason, count) =>
    s!"{reason.publicName}={count}"

/-- Fail with the deterministic, bounded-search diagnostic used by both public entry points. -/
def ProductionSelection.ensureSupported (selection : ProductionSelection)
    (maxDepth maxSteps : Nat) : Sym.SymM Unit := do
  if selection.recipe?.isSome then return
  let primary := selection.primaryFailure?.map (·.publicName) |>.getD "no candidate rule"
  let attempted := selection.attempts.map (·.rule)
  let coherence := selection.orderedFailures.filterMap fun
    | .productCoherence detail => some detail
    | _ => none
  let coherenceMessage := if coherence.isEmpty then m!"" else
    m!"\ncoherence failures: {coherence}"
  throwError "fwd_deriv_sym: unsupported\nprimary reason: {primary}\nattempted rules: {attempted}\nlimits: maxDepth={maxDepth}, maxSteps={maxSteps}, depthReached={selection.maxRecursionDepth}, stepsUsed={selection.stepsUsed}\nrejections: {selection.rejectionSummary}{coherenceMessage}"

private def rejected (rule : Name) (reason : ProductionRejection)
    (stats : ProductionPhaseStats := {}) : ProductionMatch :=
  { rule, recipe? := none, rejection? := some reason, stats }

private def profileNow (enabled : Bool) : IO Nat :=
  if enabled then IO.monoNanosNow else pure 0

private def profileElapsed (enabled : Bool) (start : Nat) : IO Nat :=
  if enabled then (· - start) <$> IO.monoNanosNow else pure 0

initialize recipeArenaNonce : IO.Ref Nat ← IO.mkRef 1

/-- Execute candidate-local work and restore both owners before returning or propagating. -/
def runOwnerLocalTransaction (profile : Bool) (action : Sym.SymM α) :
    Sym.SymM (Except (Exception × Nat) (α × Nat)) := do
  let metaSaved ← Meta.saveState
  let symSaved : Sym.State ← get
  try
    let value ← action
    let rollbackStart ← profileNow profile
    metaSaved.restore
    set symSaved
    pure (.ok (value, ← profileElapsed profile rollbackStart))
  catch ex =>
    let rollbackStart ← profileNow profile
    metaSaved.restore
    set symSaved
    let rollbackNs ← profileElapsed profile rollbackStart
    pure (.error (ex, rollbackNs))

inductive OwnerLocalTransactionResult (α : Type) where
  | ok (value : α) (rollbackNs : Nat)
  | ordinaryFailure (exception : Exception) (message : String) (rollbackNs : Nat)

private def isFatalOwnerLocalException (ex : Exception) : Bool :=
  ex.isInterrupt || ex.isMaxRecDepth || ex.isMaxHeartbeat || ex.isRuntime ||
    (match ex with | .internal .. => true | _ => false)

/-- Restore both owner-local states, retain ordinary failures as data, and rethrow fatal failures. -/
def runOwnerLocalTransactionChecked (profile : Bool) (action : Sym.SymM α) :
    Sym.SymM (OwnerLocalTransactionResult α) := do
  match ← runOwnerLocalTransaction profile action with
  | .ok (value, rollbackNs) => return .ok value rollbackNs
  | .error (ex, rollbackNs) =>
    if isFatalOwnerLocalException ex then throw ex
    return .ordinaryFailure ex (← ex.toMessageData.toString) rollbackNs

private def onlyOutputMVar (target : Expr) (output : MVarId) : Bool :=
  (target.collectMVars {}).result.all (· == output)

/-- Sanitize a target once before candidate enumeration. -/
def prepareProductionSearch (target : Expr) (lineage : ContextId) (profile : Bool := false)
    (debugProjectionLeafMemo : Bool := true) (debugCoarseCaptureGuard : Bool := true)
    (allowOpenMetadata : Bool := false) : Sym.SymM
    (Except ProductionRejection ProductionSearchContext) := do
  let preparationStart ← profileNow profile
  -- Argument roots must belong to the same sharing lineage used by S2/cache keys.
  let target ← if allowOpenMetadata then pure target else Sym.shareCommon target
  let args := target.getAppArgs
  unless RelationLayout.isRelationApp target do
    return .error .malformedTarget
  let outputIndex := RelationLayout.outputIndex args
  let functionIndex := RelationLayout.functionIndex args
  let dualInputIndex := RelationLayout.dualInputIndex args
  let .mvar output := args[outputIndex]! | return .error .targetOutput
  if ← output.isAssigned then return .error .targetOutput
  if !allowOpenMetadata && target.hasLevelMVar then return .error .targetUniverseMetavariables
  unless allowOpenMetadata || onlyOutputMVar target output do return .error .targetMetavariables
  unless allowOpenMetadata do
    for i in [:outputIndex] do
      if args[i]!.hasExprMVar then return .error (.targetArgumentMetavariables i)
  let outputType ← instantiateMVars (← Sym.inferType args[outputIndex]!)
  let outputType ← if allowOpenMetadata then pure outputType else Sym.shareCommon outputType
  if !allowOpenMetadata && (outputType.hasExprMVar || outputType.hasLevelMVar) then
    return .error .targetOutputTypeMetavariables
  let some slots ← contextSlots? lineage | return .error .temporaryLocal
  unless (collectFVars {} target).fvarIds.all slots.contains do return .error .temporaryLocal
  let normalizedTargetArgs := args
  let x ← RelationLayout.point args[dualInputIndex]!
  let x ← if allowOpenMetadata then pure x else Sym.shareCommon x
  let y ← RelationLayout.body args[functionIndex]! x
  let y ← if allowOpenMetadata then pure y else Sym.shareCommon y
  let keyTarget := mkAppN target.getAppFn ((args.extract 0 outputIndex).push y)
  let keyTarget ← if allowOpenMetadata then pure keyTarget else Sym.shareCommon keyTarget
  let keyHash := hash keyTarget
  let preparationNs ← profileElapsed profile preparationStart
  let search : ProductionSearchContext := {
    target := target
    targetArgs := args
    normalizedTargetArgs
    x
    y
    keyTarget
    keyHash
    preparationNs
    callerOutput := output
    outputType := outputType
    allowedFVars := slots.foldl (init := {}) (·.insert ·)
    lineage := lineage
    profile := profile
    debugProjectionLeafMemo
    debugCoarseCaptureGuard }
  pure (.ok search)

private def instantiateBinderType (rule : BackwardRule) (args : Array Expr)
    (us : List Level) (i : Nat) : Expr :=
  (rule.productionPattern.varTypes[i]!.instantiateLevelParams
    rule.productionPattern.levelParams us).instantiateRev args[:i]

private structure SearchKey where
  context : ContextId
  ruleSet : UInt64
  targetHash : UInt64
  target : Expr
  deriving BEq

private instance : Hashable SearchKey where
  hash key := mixHash (hash key.context) <| mixHash key.ruleSet key.targetHash

mutual
  private inductive TreeArgument where
    | expression (value : Expr)
    | instance (value : Expr)
    | child (recipe : RecipeTree)

  private structure RecipeTree where
    structural? : Option StructuralRecipeKind := none
    productProjection? : Option ProductProjectionPayload := none
    ruleName : Name
    universes : List Level
    arguments : Array TreeArgument
    output : Expr
    conclusion : Expr
    owner : ContextId
    key : SearchKey
    certifiedRoots : Array Expr := #[]
end

private structure RecursiveResult where
  recipe : RecipeTree
  output : Expr
  conclusion : Expr
  inclusiveNs : Nat
  certifiedRoots : Array Expr
  dispatchNs : Nat := 0

private abbrev RecursiveSolver := Expr → Sym.SymM (Except ProductionRejection RecursiveResult)

private def oneRejection (reason : ProductionRejection) :
    Std.HashMap ProductionRejection Nat :=
  ({} : Std.HashMap ProductionRejection Nat).insert reason 1

private partial def scanClosed (allowed : FVarIdSet) (roots : Array Expr) :
    Option ProductionRejection := Id.run do
  let mut seen : PHashSet Sym.ExprPtr := {}
  let rec visit (e : Expr) : StateM (PHashSet Sym.ExprPtr) (Option ProductionRejection) := do
    let ptr : Sym.ExprPtr := { expr := e }
    if (← get).contains ptr then return none
    modify (·.insert ptr)
    if e.hasLevelMVar then return some .unstableExpression
    match e with
    | .mvar _ => return some .unstableExpression
    | .fvar id => if allowed.contains id then return none else return some .temporaryLocal
    | .app f a => if let some r ← visit f then return some r else visit a
    | .lam _ t b _ | .forallE _ t b _ => if let some r ← visit t then return some r else visit b
    | .letE _ t v b _ =>
      if let some r ← visit t then return some r
      if let some r ← visit v then return some r
      visit b
    | .mdata _ b | .proj _ _ b => visit b
    | _ => return none
  for root in roots do
    let (result, next) := (visit root).run seen
    seen := next
    if result.isSome then return result
  return none

private partial def scanClosedCached (context : ContextId) (allowed : FVarIdSet)
    (cache : IO.Ref (Std.HashMap ContextId (PHashSet Sym.ExprPtr)))
    (hits misses : Option (IO.Ref Nat))
    (roots : Array Expr) : Sym.SymM (Option ProductionRejection) := do
  let caches ← cache.get
  let initial := caches[context]?.getD {}
  let rec visit (known : PHashSet Sym.ExprPtr) (e : Expr) :
      StateM (PHashSet Sym.ExprPtr × Nat × Nat)
      (Option ProductionRejection) := do
    let ptr : Sym.ExprPtr := { expr := e }
    let (seen, hitCount, missCount) ← get
    if known.contains ptr then
      set (seen, hitCount + 1, missCount)
      return none
    if seen.contains ptr then return none
    set (seen.insert ptr, hitCount, missCount + 1)
    if e.hasLevelMVar then return some .unstableExpression
    match e with
    | .mvar _ => return some .unstableExpression
    | .fvar id => if !allowed.contains id then return some .temporaryLocal
    | .app f a =>
      if let some reason ← visit known f then return some reason
      if let some reason ← visit known a then return some reason
    | .lam _ t b _ | .forallE _ t b _ =>
      if let some reason ← visit known t then return some reason
      if let some reason ← visit known b then return some reason
    | .letE _ t v b _ =>
      if let some reason ← visit known t then return some reason
      if let some reason ← visit known v then return some reason
      if let some reason ← visit known b then return some reason
    | .mdata _ b | .proj _ _ b => if let some reason ← visit known b then return some reason
    | _ => pure ()
    pure none
  let mut known := initial
  let mut hitCount := 0
  let mut missCount := 0
  for root in roots do
    let (result, _, h, m) :=
      let (result, state) := (visit known root).run ({}, 0, 0)
      (result, state.1, state.2.1, state.2.2)
    hitCount := hitCount + h
    missCount := missCount + m
    if let some reason := result then
      cache.set (caches.insert context known)
      if let some hits := hits then hits.modify (· + hitCount)
      if let some misses := misses then misses.modify (· + missCount)
      return some reason
    known := known.insert { expr := root }
  cache.set (caches.insert context known)
  if let some hits := hits then hits.modify (· + hitCount)
  if let some misses := misses then misses.modify (· + missCount)
  pure none

private partial def exprDagSize (root : Expr) : Nat := Id.run do
  let rec visit (e : Expr) : StateM (PHashSet Sym.ExprPtr) Nat := do
    let ptr : Sym.ExprPtr := { expr := e }
    if (← get).contains ptr then return 0
    modify (·.insert ptr)
    let children := match e with
      | .app f a => #[f, a]
      | .lam _ t b _ | .forallE _ t b _ => #[t, b]
      | .letE _ t v b _ => #[t, v, b]
      | .mdata _ b | .proj _ _ b => #[b]
      | _ => #[]
    let mut size := 1
    for child in children do size := size + (← visit child)
    pure size
  return ((visit root).run {}).1

private structure CandidateMatch where
  rule : Name
  recipe? : Option RecipeTree
  rejection? : Option ProductionRejection
  stats : ProductionPhaseStats := {}

private def candidateRejected (rule : Name) (reason : ProductionRejection)
    (stats : ProductionPhaseStats := {}) : CandidateMatch :=
  { rule, recipe? := none, rejection? := some reason, stats }

private def canonicalLeadingLet? (fn : Expr) : MetaM (Option Expr) :=
  lambdaTelescope fn fun xs body => do
    let #[x] := xs | return none
    let .letE name type value letBody _ := body.consumeMData | return none
    withLocalDeclD name type fun y => do
      let g ← mkLambdaFVars #[x] value
      let f ← mkLambdaFVars #[y, x] (letBody.instantiate1 y)
      mkLambdaFVars #[x] (mkApp2 f (mkApp g x) x) <&> some

private def canonicalProjectionComposition? (fn : Expr) : MetaM (Option Expr) :=
  lambdaTelescope fn fun xs body => do
    let #[x] := xs | return none
    let body ← withConfig (fun config => { config with zeta := false, zetaDelta := false }) do
      whnf body.consumeMData
    let build (source : Expr) (project : Expr → MetaM Expr) : MetaM (Option Expr) := do
      if source == x then return none
      let sourceType ← inferType source
      withLocalDeclD `projectionSource sourceType fun y => do
        let g ← mkLambdaFVars #[x] source
        let f ← mkLambdaFVars #[y] (← project y)
        mkLambdaFVars #[x] (mkApp f (mkApp g x)) <&> some
    match body with
    | .proj typeName index source =>
      if typeName != ``Prod || index > 1 then return none
      build source fun y => mkAppM (if index == 0 then ``Prod.fst else ``Prod.snd) #[y]
    | _ =>
      let head? := body.getAppFn.constName?
      unless head? == some ``Prod.fst || head? == some ``Prod.snd do return none
      let args := body.getAppArgs
      let some source := args.back? | return none
      build source fun y => pure <| mkAppN body.getAppFn (args.set! (args.size - 1) y)

private def foldDirectProductProjection? (fn : Expr) : MetaM (Option (Nat × Expr)) :=
  lambdaTelescope fn fun xs body => do
    let #[x] := xs | return none
    let body ← withConfig (fun config => { config with zeta := false, zetaDelta := false }) do
      whnf body.consumeMData
    let .proj ``Prod index source := body | return none
    unless index < 2 && source == x do return none
    let projected ← mkAppM (if index == 0 then ``Prod.fst else ``Prod.snd) #[x]
    pure (some (index, ← mkLambdaFVars #[x] projected))

private def matchCore (rule : BackwardRule) (search : ProductionSearchContext)
    (key : SearchKey) (stabilityCache : IO.Ref (Std.HashMap ContextId (PHashSet Sym.ExprPtr)))
    (stabilityHits stabilityMisses : Option (IO.Ref Nat))
    (solve : RecursiveSolver) : Sym.SymM CandidateMatch := do
  unless rule.productionEligibility.recursiveEligible do
    if let some i := rule.productionEligibility.forallRecursiveBinders[0]? then
      return candidateRejected rule.name (.forallRecursivePremise i)
    if let some i := rule.productionEligibility.unresolvedFlatBinders[0]? then
      return candidateRejected rule.name <| match rule.binders[i]!.kind with
        | .proposition => .propositionPremise i
        | .autoParam => .autoParamPremise i
        | .data => .undeterminedData i
        | _ => .unresolvedArgument i
    return candidateRejected rule.name .patternMismatch
  let setupStart ← profileNow search.profile
  let candidateOutput ← mkFreshExprMVar (some search.outputType)
  let mut candidateArgs := search.normalizedTargetArgs.set!
    (RelationLayout.outputIndex search.normalizedTargetArgs) candidateOutput
  if rule.name == ``NumLean.hasFwdDeriv_let then
    if let some fn ← canonicalLeadingLet?
        candidateArgs[RelationLayout.functionIndex candidateArgs]! then
      candidateArgs := candidateArgs.set! (RelationLayout.functionIndex candidateArgs) fn
  else if rule.name == ``NumLean.hasFwdDeriv_comp then
    if let some fn ← canonicalProjectionComposition?
        candidateArgs[RelationLayout.functionIndex candidateArgs]! then
      candidateArgs := candidateArgs.set! (RelationLayout.functionIndex candidateArgs) fn
  else if rule.name == ``NumLean.hasFwdDeriv_fst || rule.name == ``NumLean.hasFwdDeriv_snd then
    if let some (index, fn) ← foldDirectProductProjection?
        candidateArgs[RelationLayout.functionIndex candidateArgs]! then
      if (index == 0) == (rule.name == ``NumLean.hasFwdDeriv_fst) then
        candidateArgs := candidateArgs.set! (RelationLayout.functionIndex candidateArgs) fn
  let candidateTarget := mkAppN search.target.getAppFn candidateArgs
  let setupNs ← profileElapsed search.profile setupStart
  let patternStart ← profileNow search.profile
  let result? ← rule.productionPattern.unify? candidateTarget
  let patternNs ← profileElapsed search.profile patternStart
  let initialStats : ProductionPhaseStats := { setupNs := setupNs, patternNs := patternNs }
  let some result := result? | return candidateRejected rule.name .patternMismatch initialStats
  let result := { result with us := ← result.us.mapM instantiateLevelMVars }
  let base : ProductionPhaseStats := {
    setupNs := setupNs
    patternNs := patternNs
    termDimensions := result.args.size
    universeDimensions := result.us.length
    pendingArguments := result.args.countP (fun e => e.hasExprMVar) }
  unless result.args.size == rule.binders.size && result.us.length == rule.universeParams.length do
    return candidateRejected rule.name .resultDimensions base

  let argumentsStart ← profileNow search.profile
  let mut args := result.args
  let mut synthesizedInstances := 0
  let mut childInclusiveNs := 0
  let mut recursiveDispatchNs := 0
  let mut childPlans : Std.HashMap Nat RecipeTree := {}
  let argumentOrder :=
    ((Array.range args.size).filter fun i => rule.binders[i]!.kind == .recursive) ++
    ((Array.range args.size).filter fun i => rule.binders[i]!.kind != .recursive)
  for i in argumentOrder do
    let arg ← instantiateMVars args[i]!
    if let .mvar mvarId := arg then
      if !(← mvarId.isAssigned) then
        match rule.binders[i]!.kind with
        | .instance =>
          let type ← instantiateMVars (instantiateBinderType rule args result.us i)
          try
            mvarId.assign (← synthInstance type)
            synthesizedInstances := synthesizedInstances + 1
          catch _ => return candidateRejected rule.name (.instanceSynthesis i) base
        | .recursive =>
          let type ← instantiateMVars (instantiateBinderType rule args result.us i)
          let dispatchStart ← profileNow search.profile
          match ← solve type with
          | .error reason => return candidateRejected rule.name reason base
          | .ok child =>
            let dispatchInclusiveNs ← profileElapsed search.profile dispatchStart
            childInclusiveNs := childInclusiveNs + child.inclusiveNs
            recursiveDispatchNs := recursiveDispatchNs + (dispatchInclusiveNs - child.inclusiveNs)
            -- Child search rolled its Meta state back; replay its inferred relation metadata here.
            let premiseType ← instantiateMVars type
            unless RelationLayout.isRelationApp premiseType do
              return candidateRejected rule.name (.recursivePremise i) base
            unless ← isDefEq premiseType child.conclusion do
              return candidateRejected rule.name (.recursivePremise i) base
            childPlans := childPlans.insert i child.recipe
        | .forallRecursive => return candidateRejected rule.name (.forallRecursivePremise i) base
        | .proposition => return candidateRejected rule.name (.propositionPremise i) base
        | .autoParam => return candidateRejected rule.name (.autoParamPremise i) base
        | .data => pure ()
    args := args.set! i (← instantiateMVars arg)
  let argumentsInclusiveNs ← profileElapsed search.profile argumentsStart
  let argumentsNs := argumentsInclusiveNs - childInclusiveNs - recursiveDispatchNs
  let stats := { base with argumentsNs, recursiveDispatchNs, synthesizedInstances }
  args ← args.mapM instantiateMVars
  for i in [:args.size] do
    if rule.binders[i]!.kind != .recursive &&
        (args[i]!.hasExprMVar || args[i]!.hasLevelMVar) then
      if rule.binders[i]!.kind == .data then
        return candidateRejected rule.name (.undeterminedData i) stats
      return candidateRejected rule.name (.unresolvedArgument i) stats

  let outputStart ← profileNow search.profile
  unless ← candidateOutput.mvarId!.isAssigned do return candidateRejected rule.name .outputUnassigned stats
  let output ← instantiateMVars candidateOutput
  let actualOutputType ← Sym.inferType output
  unless ← Sym.isDefEqI actualOutputType search.outputType do
    return candidateRejected rule.name .outputType stats
  let outputNs ← profileElapsed search.profile outputStart
  let stabilityStart ← profileNow search.profile
  let mut plans := #[]
  let mut roots := #[output]
  for i in [:args.size] do
    if rule.binders[i]!.kind == .recursive then
      if let some child := childPlans[i]? then
        plans := plans.push (.child child)
      else
        let value := args[i]!
        if value.hasExprMVar || value.hasLevelMVar then
          return candidateRejected rule.name (.recursivePremise i) { stats with outputNs }
        roots := roots.push value
        plans := plans.push (.expression value)
    else
      let value := args[i]!
      roots := roots.push value
      plans := plans.push <| if rule.binders[i]!.kind == .instance then
        .instance value else .expression value
  if let some reason ← scanClosedCached search.lineage search.allowedFVars stabilityCache
      stabilityHits stabilityMisses roots then
    return candidateRejected rule.name reason { stats with outputNs }
  let stabilityNs ← profileElapsed search.profile stabilityStart
  let finalStats := { stats with outputNs := outputNs }
  let finalStats := { finalStats with stabilityNs := stabilityNs }
  let universes ← result.us.mapM instantiateLevelMVars
  unless universes.all fun u => !u.hasMVar do
    return candidateRejected rule.name .universeMapping finalStats
  let theoremExpr := rule.theoremTemplate.instantiateLevelParams rule.universeParams universes
  let conclusion ← instantiateMVars (← inferType (mkAppN theoremExpr args))
  let recipe : RecipeTree := {
    ruleName := rule.name, universes, arguments := plans,
    output, conclusion, owner := search.lineage, key, certifiedRoots := roots }
  pure ⟨rule.name, some recipe, none, finalStats⟩

/-- Candidate-local transaction inside the existing Sym owner. -/
private def matchProductionCandidate (rule : BackwardRule)
    (search : ProductionSearchContext) (key : SearchKey)
    (stabilityCache : IO.Ref (Std.HashMap ContextId (PHashSet Sym.ExprPtr)))
    (stabilityHits stabilityMisses : Option (IO.Ref Nat))
    (solve : RecursiveSolver) : Sym.SymM CandidateMatch := do
  let transaction ← runOwnerLocalTransaction search.profile
    (matchCore rule search key stabilityCache stabilityHits stabilityMisses solve)
  let mut result ← match transaction with
  | .ok (result, rollbackNs) =>
    pure { result with stats := { result.stats with rollbackNs } }
  | .error (ex, rollbackNs) =>
    if ex.isInterrupt || ex.isMaxRecDepth || ex.isMaxHeartbeat ||
        (match ex with | .internal _ _ => true | _ => false) then
      throw ex
    let message ← ex.toMessageData.toString
    pure (candidateRejected rule.name (.exception message) { rollbackNs := rollbackNs })
  pure result

private def projectionSource? (name : Name) (e : Expr) : Option Expr :=
  match e with
  | .proj ``Prod 0 source => if name == ``Prod.fst then some source else none
  | .proj ``Prod 1 source => if name == ``Prod.snd then some source else none
  | _ => if e.getAppFn.constName? == some name then e.getAppArgs.back? else none

private partial def contractProductEta : Expr → Expr
  | .mdata _ body => contractProductEta body
  | .letE name type value body nondep =>
    .letE name (contractProductEta type) (contractProductEta value)
      (contractProductEta body) nondep
  | .app f a =>
    let e := .app (contractProductEta f) (contractProductEta a)
    if e.getAppFn.constName? == some ``Prod.mk then
      let args := e.getAppArgs
      if args.size >= 2 then
        let left := args[args.size - 2]!
        let right := args[args.size - 1]!
        match projectionSource? ``Prod.fst left, projectionSource? ``Prod.snd right with
        | some leftSource, some rightSource =>
          if leftSource == rightSource then leftSource else e
        | _, _ => e
      else e
    else e
  | .lam name type body bi => .lam name (contractProductEta type) (contractProductEta body) bi
  | .forallE name type body bi =>
    .forallE name (contractProductEta type) (contractProductEta body) bi
  | .proj name index body =>
    let body := contractProductEta body
    if name == ``Prod && index < 2 && body.getAppFn.constName? == some ``Prod.mk then
      let args := body.getAppArgs
      if args.size >= 2 then args[args.size - 2 + index]! else .proj name index body
    else .proj name index body
  | e => e

private def projectionCandidateCore (search : ProductionSearchContext) (key : SearchKey)
    (solve : RecursiveSolver) : Sym.SymM (Option CandidateMatch × Bool) := do
  let structuralStart ← profileNow search.profile
    let some structures := CalculusStructures.ofHasFwdDerivArgs search.targetArgs
      | return (some (candidateRejected
          ``NumLean.hasFwdDeriv_productProjection_compatibleSource .malformedTarget), false)
    let context ← reflectProductContextExact search.x search.targetArgs[0]!
      search.targetArgs[1]! search.targetArgs[3]! structures
    let analysis ← analyzeDependencyDAG search.lineage context search.y
    unless analysis.kind == .proper && analysis.bits.count > 0 do
      return (none, false)
    let (descriptor, buildStats) ← buildProjectionRecipeProfiled context analysis.bits
      search.targetArgs[RelationLayout.dualInputIndex search.targetArgs]! search.y search.profile
        search.debugProjectionLeafMemo
    let some compressedX := descriptor.compressedX
      | throwError "fwd_deriv_sym: malformed nonempty ProductProjection compressed point"
    let some compressedXdx := descriptor.compressedXdx
      | throwError "fwd_deriv_sym: malformed nonempty ProductProjection compressed dual input"
    let programStart ← profileNow search.profile
    let projection ← withOptions (fun options =>
      maxRecDepth.set options (max (maxRecDepth.get options) 10000)) do
      buildProductProjectionProgram descriptor
    let programNs ← profileElapsed search.profile programStart
    let childTargetStart ← profileNow search.profile
    let (restrictedFn, childTarget) ← withOptions (fun options =>
      maxRecDepth.set options (max (maxRecDepth.get options) 10000)) do
      let restrictedFn := descriptor.restrictedBody
      let childOutput ← mkFreshExprMVar (some search.outputType)
      let projectedTangent ← productSpaceField ``NumLean.ProductSpace.Tangent descriptor.projectedSpace
      let projectedPoint ← productSpaceField ``NumLean.ProductSpace.Point descriptor.projectedSpace
      let projectedNg ← productSpaceField ``NumLean.ProductSpace.normedAddCommGroup descriptor.projectedSpace
      let projectedNs ← productSpaceField ``NumLean.ProductSpace.normedSpace descriptor.projectedSpace
      let projectedTop ← productSpaceField ``NumLean.ProductSpace.topologicalSpace descriptor.projectedSpace
      let projectedTorsor ← productSpaceField ``NumLean.ProductSpace.fiberedAddTorsor descriptor.projectedSpace
      let childArgs := #[search.targetArgs[0]!, projectedTangent, search.targetArgs[2]!,
        projectedPoint, search.targetArgs[4]!, structures.field, projectedNg, projectedNs,
        structures.targetNormedAddCommGroup, structures.targetNormedSpace, projectedTop,
        structures.targetTopology, projectedTorsor, structures.targetFiberedAddTorsor,
        restrictedFn, compressedXdx, childOutput]
      let childTarget := mkAppN search.target.getAppFn childArgs
      discard <| inferType childTarget
      pure (restrictedFn, childTarget)
    let childTargetNs ← profileElapsed search.profile childTargetStart
    let childSearchStart ← profileNow search.profile
    let result ← withOptions (fun options =>
      maxRecDepth.set options (max (maxRecDepth.get options) 10000)) <| solve childTarget
    let childSearchNs ← profileElapsed search.profile childSearchStart
    let candidate ← match result with
      | .error reason => pure (candidateRejected ``NumLean.hasFwdDeriv_productProjection_compatibleSource reason)
      | .ok child =>
        let payload : ProductProjectionPayload := {
          scalar := search.targetArgs[0]!, structures, projection, compressedX, restrictedFn
          parentFn := search.targetArgs[RelationLayout.functionIndex search.targetArgs]!,
          parentX := search.x
          parentY := search.y
          parentXdx := search.targetArgs[RelationLayout.dualInputIndex search.targetArgs]!, descriptor }
        let tree : RecipeTree := {
          structural? := some .productProjection
          productProjection? := some payload
          ruleName := ``NumLean.hasFwdDeriv_productProjection_compatibleSource
          universes := []
          arguments := #[.child child.recipe]
          output := child.output
          conclusion := mkAppN search.target.getAppFn
            (search.targetArgs.set! (RelationLayout.outputIndex search.targetArgs) child.output)
          owner := search.lineage
          key
          certifiedRoots := #[child.output, projection, compressedX, compressedXdx,
            restrictedFn] }
        let structuralInclusiveNs ← profileElapsed search.profile structuralStart
        pure {
          rule := ``NumLean.hasFwdDeriv_productProjection_compatibleSource
          recipe? := some tree
          rejection? := none
          stats := {
            structuralDispatchNs := structuralInclusiveNs - child.inclusiveNs
            projectionExactStructureNs := buildStats.exactStructureNs
            projectionParallelDescriptorNs := buildStats.parallelDescriptorNs
            projectionSourceStructureDecompositionNs := buildStats.sourceStructureDecompositionNs
            projectionProductProgramNs := buildStats.productProgramNs + programNs
            projectionReplacementNs := buildStats.replacementNs
            projectionChildTargetNs := childTargetNs
            projectionChildSearchNs := childSearchNs
            projectionCompatibilityNs := buildStats.compatibilityNs } }
    pure (some candidate, analysis.stats.cacheHits == 1)

private inductive ProjectionDispatch where
  | inapplicable
  | candidate (result : CandidateMatch)

private partial def isProjectionContextRoot (root : Expr) : Bool := Id.run do
  let rec visit (current : Expr) : StateM FVarIdSet Bool := do
    let current := current.consumeMData
    if current.isAppOfArity ``Prod.mk 4 then
      let left := current.getAppArgs[2]!.consumeMData
      let .fvar id := left | return false
      if (← get).contains id then return false
      modify (·.insert id)
      visit current.getAppArgs[3]!
    else
      let .fvar id := current | return false
      return !(← get).contains id
  return (visit root).run' {}

def projectionExceptionReason (message : String) : ProductionRejection :=
  let coherencePrefix := "fwd_deriv_sym: product calculus coherence rejection: "
  if message.startsWith coherencePrefix then
    .productCoherence (message.drop coherencePrefix.length).toString
  else .exception s!"ProductProjection dispatch failed: {message}"

private def projectionCandidate (search : ProductionSearchContext) (key : SearchKey)
    (solve : RecursiveSolver) : Sym.SymM ProjectionDispatch := do
  unless isProjectionContextRoot search.x do return .inapplicable
  match ← runOwnerLocalTransactionChecked search.profile
      (projectionCandidateCore search key solve) with
  | .ok (result, dependencyCacheHit) rollbackNs =>
    if dependencyCacheHit then Internal.recordDependencyCacheHitAfterRollback
    return result.map (fun candidate => .candidate {
      candidate with stats := { candidate.stats with rollbackNs } }) |>.getD .inapplicable
  | .ordinaryFailure _ message rollbackNs =>
    return .candidate (candidateRejected
      ``NumLean.hasFwdDeriv_productProjection_compatibleSource
      (projectionExceptionReason message) { rollbackNs })

private def planExpr? : ArgumentPlan → Option Expr
  | .expression e | .instance e => some e
  | .child _ => none

/-- Debug-only proof materialization validates complete binder order and child types. -/
def debugValidateProductionRecipe (search : ProductionSearchContext)
    (recipe : RuleRecipe) (arena : Array RuleRecipe := #[]) : Sym.SymM Bool := do
  let rec materialize (recipe : RuleRecipe) (fuel : Nat) : MetaM (Option Expr) := do
    if fuel == 0 then return none
    let mut args := #[]
    for plan in recipe.arguments do
      match plan with
      | .expression e | .instance e => args := args.push e
      | .child ref =>
        unless ref.generation == recipe.generation do return none
        let some child := arena[ref.id]? | return none
        unless child.generation == ref.generation && child.arenaIndex == ref.id do return none
        let proof? ← match fuel with
          | 0 => pure none
          | fuel + 1 => materialize child fuel
        let some proof := proof? | return none
        args := args.push proof
    if let some payload := recipe.productProjection? then
      unless args.size == 1 do return none
      let childType ← whnf (← inferType args[0]!)
      let childTypeArgs := childType.getAppArgs
      unless RelationLayout.isRelationApp childType do
        return none
      let primal ← mkAppM ``NumLean.ProductProjection.primal #[payload.projection]
      let parentType ← inferType payload.parentX
      let factor ← withLocalDeclD `z parentType fun z => do
        let projected ← mkAppM' primal #[z]
        mkLambdaFVars #[z] (← mkAppM' payload.restrictedFn #[projected])
      let hfType ← mkAppM ``Eq #[payload.parentFn, factor]
      let hf ← mkAppM ``Eq.refl #[payload.parentFn]
      unless ← isDefEq (← inferType hf) hfType do return none
      let mut bridge ← mkConstWithFreshMVarLevels ``NumLean.hasFwdDeriv_productProjection_compatibleSource
      let mut bridgeType ← inferType bridge
      let mut pendingInstances : Array MVarId := #[]
      while bridgeType.isForall do
        let .forallE name binderType body bi := bridgeType | unreachable!
        let fixed? := match name with
          | `𝕜 => some payload.scalar
          | `PX => some payload.descriptor.sourceSpace
          | `PY => some payload.descriptor.projectedSpace
          | `TZ => some childTypeArgs[2]!
          | `Z => some childTypeArgs[4]!
          | `ngZ => some payload.structures.targetNormedAddCommGroup
          | `nsZ => some payload.structures.targetNormedSpace
          | `topZ => some payload.structures.targetTopology
          | `torsorZ => some payload.structures.targetFiberedAddTorsor
          | `sourceTorsor => some payload.structures.sourceFiberedAddTorsor
          | `sourceCompatible => some payload.descriptor.sourceVAddCompatibility
          | `p => some payload.projection
          | `f => some payload.parentFn
          | `g => some payload.restrictedFn
          | `xdx => some payload.parentXdx
          | `ydy => some recipe.output
          | `hg => some args[0]!
          | `hf => some hf
          | _ => none
        let arg ← match fixed? with
          | some arg => pure arg
          | none =>
            let arg ← mkFreshExprMVar binderType
            if bi.isInstImplicit then pendingInstances := pendingInstances.push arg.mvarId!
            pure arg
        unless ← isDefEq (← inferType arg) binderType do return none
        bridge := mkApp bridge arg
        bridgeType := body.instantiate1 arg
      for instanceId in pendingInstances do
        unless ← instanceId.isAssigned do
          instanceId.assign (← synthInstance (← instantiateMVars (← instanceId.getType)))
      pure (some (← instantiateMVars bridge))
    else
      if recipe.structural? == some .identity then
        unless args.size == 2 do return none
        let mut proof ← mkConstWithFreshMVarLevels ``NumLean.hasFwdDeriv_id
        let mut proofType ← inferType proof
        let mut pendingInstances : Array MVarId := #[]
        while proofType.isForall do
          let .forallE name binderType body bi := proofType | unreachable!
          let fixed? := match name with
            | `𝕜 => some args[0]!
            | `xdx => some args[1]!
            | _ => none
          let arg ← match fixed? with
            | some arg => pure arg
            | none =>
              let arg ← mkFreshExprMVar binderType
              if bi.isInstImplicit then pendingInstances := pendingInstances.push arg.mvarId!
              pure arg
          unless ← isDefEq (← inferType arg) binderType do return none
          proof := mkApp proof arg
          proofType := body.instantiate1 arg
        for instanceId in pendingInstances do
          unless ← instanceId.isAssigned do
            instanceId.assign (← synthInstance (← instantiateMVars (← instanceId.getType)))
        pure (some (← instantiateMVars proof))
      else
        pure (some (mkAppN (mkConst recipe.ruleName recipe.universes) args))
  termination_by fuel
  decreasing_by simp_all +arith
  try
    unless recipe.owner == search.lineage do return false
    unless recipe.arenaIndex < arena.size || arena.isEmpty do return false
    unless arena.isEmpty || arena.all fun node => node.generation == recipe.generation &&
        node.arenaIndex < arena.size && arena[node.arenaIndex]!.arenaIndex == node.arenaIndex do
      return false
    match recipe.productProjection?, recipe.structural? with
    | some payload, some .productProjection =>
      unless recipe.ruleName == ``NumLean.hasFwdDeriv_productProjection_compatibleSource do return false
      let children := recipe.arguments.filterMap fun
        | .child ref => some ref
        | _ => none
      unless children.size == 1 && payload.child? == children[0]? do return false
    | none, some .productProjection | some _, _ => return false
    | none, _ =>
      if recipe.ruleName == ``NumLean.hasFwdDeriv_productProjection_compatibleSource then return false
    let roots := recipe.arguments.filterMap planExpr? |>.push recipe.output
    let roots := match recipe.productProjection? with
      | none => roots
      | some payload => roots ++ #[payload.projection, payload.compressedX,
          payload.scalar, payload.restrictedFn, payload.parentFn, payload.parentX,
           payload.parentY, payload.parentXdx, payload.descriptor.sourceVAddCompatibility] ++
          payload.structures.roots
    let some slots ← contextSlots? recipe.owner | return false
    unless roots.all fun e => (collectFVars {} e).fvarIds.all slots.contains do return false
    let some proof ← materialize recipe (arena.size + 1) | return false
    let expected := mkAppN search.target.getAppFn
      (search.targetArgs.set! (RelationLayout.outputIndex search.targetArgs) recipe.output)
    isDefEq (← inferType proof) expected
  catch _ => pure false

def debugCheckRecipePromotion (arena : Array RuleRecipe) (root : RuleRecipe)
    (destination : ContextId) : Sym.SymM Bool := do
  let rec visit (recipe : RuleRecipe) (fuel : Nat) : Sym.SymM Bool := do
    if fuel == 0 then return false
    let roots := recipe.arguments.filterMap planExpr? |>.push recipe.output
    for expr in roots do
      unless (← checkScopeTranslation recipe.owner destination expr).isOk do return false
    for plan in recipe.arguments do
      if let .child ref := plan then
        unless ref.generation == recipe.generation do return false
        let some child := arena[ref.id]? | return false
        unless child.generation == ref.generation && child.arenaIndex == ref.id do return false
        let ok ← match fuel with | 0 => pure false | fuel + 1 => visit child fuel
        unless ok do return false
    pure true
  termination_by fuel
  decreasing_by simp_all +arith
  visit root (arena.size + 1)

private def stableFailure : ProductionRejection → Bool
  | .patternMismatch | .resultDimensions | .universeMapping
  | .forallRecursivePremise _ | .propositionPremise _ | .autoParamPremise _
  | .undeterminedData _ | .unresolvedArgument _ | .outputUnassigned | .outputType => true
  | _ => false

private structure OrchestrationAcc where
  targetPreparationNs : Nat := 0
  cacheNs : Nat := 0
  coarseLookupNs : Nat := 0
  recipeTreeNs : Nat := 0
  finalAuditNs : Nat := 0
  deriving Inhabited

private structure SearchLog where
  attempts : Array ProductionMatch := #[]
  failures : Array ProductionRejection := #[]
  counts : Std.HashMap ProductionRejection Nat := {}
  candidates : Nat := 0
  deriving Inhabited

private def structuralIdentitySearch? (search : ProductionSearchContext) :
    Sym.SymM (Option ProductionSearchContext) := do
  let functionIndex := RelationLayout.functionIndex search.targetArgs
  let .lam name type body bi := search.targetArgs[functionIndex]!.consumeMData
    | return none
  let identity := .lam name type (.bvar 0) bi
  let guardedDefEq (left right : Expr) : Sym.SymM Bool := do
    if left.hasExprMVar || right.hasExprMVar || left.hasLevelMVar || right.hasLevelMVar then
      return false
    let saved ← Meta.saveState
    try
      let result ← isDefEq left right
      saved.restore
      pure result
    catch _ =>
      saved.restore
      pure false
  unless contractProductEta body == .bvar 0 ||
      (← guardedDefEq search.targetArgs[functionIndex]! identity) do
    return none
  let primal := contractProductEta search.y
  let input := contractProductEta search.x
  let equal ← if primal == input then pure true else guardedDefEq primal input
  unless equal do return none
  let args := search.targetArgs.set! functionIndex identity
  let target := mkAppN search.target.getAppFn args
  let normalizedTargetArgs := search.normalizedTargetArgs.set! functionIndex identity
  pure (some { search with target, targetArgs := args, normalizedTargetArgs, y := search.x })

private def identityCandidate (search : ProductionSearchContext) (key : SearchKey)
    (stabilityCache : IO.Ref (Std.HashMap ContextId (PHashSet Sym.ExprPtr)))
    (stabilityHits stabilityMisses : Option (IO.Ref Nat)) : Sym.SymM CandidateMatch := do
  let output := search.targetArgs[RelationLayout.dualInputIndex search.targetArgs]!
  unless ← Sym.isDefEqI (← Sym.inferType output) search.outputType do
    return candidateRejected ``NumLean.hasFwdDeriv_id .outputType
  let roots := #[search.targetArgs[0]!, output]
  if let some reason ← scanClosedCached search.lineage search.allowedFVars stabilityCache
      stabilityHits stabilityMisses roots then
    return candidateRejected ``NumLean.hasFwdDeriv_id reason
  let recipe : RecipeTree := {
    structural? := some .identity
    ruleName := ``NumLean.hasFwdDeriv_id
    universes := []
    arguments := #[.expression search.targetArgs[0]!, .expression output]
    output
    conclusion := mkAppN search.target.getAppFn
      (search.targetArgs.set! (RelationLayout.outputIndex search.targetArgs) output)
    owner := search.lineage
    key
    certifiedRoots := roots }
  pure { rule := ``NumLean.hasFwdDeriv_id, recipe? := some recipe, rejection? := none }

private def structuralProof (name : Name) (fixed : Std.HashMap Name Expr) : Sym.SymM Expr := do
  let mut proof ← mkConstWithFreshMVarLevels name
  let mut type ← inferType proof
  let mut instances : Array MVarId := #[]
  while type.isForall do
    let .forallE binder binderType body bi := type | unreachable!
    let arg ← match fixed[binder]? with
      | some value => pure value
      | none =>
        let value ← mkFreshExprMVar binderType
        if bi.isInstImplicit then instances := instances.push value.mvarId!
        pure value
    unless ← isDefEq (← inferType arg) binderType do
      throwError "fwd_deriv_sym: structural argument type mismatch for {name}.{binder}"
    proof := mkApp proof arg
    type := body.instantiate1 arg
  for id in instances do
    unless ← id.isAssigned do id.assign (← synthInstance (← instantiateMVars (← id.getType)))
  instantiateMVars proof

private def directProjectionCandidate (ruleName : Name) (search : ProductionSearchContext)
    (key : SearchKey) (stabilityCache : IO.Ref (Std.HashMap ContextId (PHashSet Sym.ExprPtr)))
    (stabilityHits stabilityMisses : Option (IO.Ref Nat)) : Sym.SymM CandidateMatch := do
  let fn := search.targetArgs[RelationLayout.functionIndex search.targetArgs]!
  let directIndex? := if fn.getAppFn.constName? == some ``Prod.fst then some 0
    else if fn.getAppFn.constName? == some ``Prod.snd then some 1 else none
  let index? ← match directIndex? with
    | some index => pure (some index)
    | none => pure ((← foldDirectProductProjection? fn).map (·.1))
  let some index := index?
    | return candidateRejected ruleName .patternMismatch
  unless (index == 0) == (ruleName == ``NumLean.hasFwdDeriv_fst) do
    return candidateRejected ruleName .patternMismatch
  let xdx := search.targetArgs[RelationLayout.dualInputIndex search.targetArgs]!
  let proof ← structuralProof ruleName <| ({} : Std.HashMap Name Expr)
    |>.insert `𝕜 search.targetArgs[0]! |>.insert `xydxy xdx
  let conclusion ← instantiateMVars (← inferType proof)
  let conclusionArgs := conclusion.getAppArgs
  unless RelationLayout.isRelationApp conclusion do
    return candidateRejected ruleName .theoremApplicationType
  let output := conclusionArgs[RelationLayout.outputIndex conclusionArgs]!
  unless ← Sym.isDefEqI (← Sym.inferType output) search.outputType do
    return candidateRejected ruleName .outputType
  let roots := #[search.targetArgs[0]!, xdx, output]
  if let some reason ← scanClosedCached search.lineage search.allowedFVars stabilityCache
      stabilityHits stabilityMisses roots then
    return candidateRejected ruleName reason
  let recipe : RecipeTree := {
    structural? := some .projection
    ruleName
    universes := []
    arguments := #[.expression search.targetArgs[0]!, .expression xdx]
    output
    conclusion
    owner := search.lineage
    key
    certifiedRoots := roots }
  pure { rule := ruleName, recipe? := some recipe, rejection? := none }

private def structuralCandidates (db : CompiledRules) (fn : Expr) : Array BackwardRule :=
  match fn with
  | .lam _ _ (.bvar 0) _ => db.structuralRules.filter (·.name == ``NumLean.hasFwdDeriv_id)
  | .lam _ _ body _ =>
    if contractProductEta body == .bvar 0 then
      db.structuralRules.filter (·.name == ``NumLean.hasFwdDeriv_id)
    else if body.getAppFn.constName? == some ``Prod.mk then
      db.structuralRules.filter (·.name == ``NumLean.hasFwdDeriv_id)
    else if body.hasLooseBVars then #[]
    else db.structuralRules.filter (·.name == ``NumLean.hasFwdDeriv_const)
  | _ => #[]

private def violatesShapeGuard (rule : BackwardRule) (fn : Expr) : MetaM Bool := do
  let some guard := rule.productionShapeGuard? | return false
  let .lam name type body bi := fn | return false
  withLocalDecl name bi type fun x => do
    let body := body.instantiate1 x
    unless body.getAppFn.constName? == some guard.head do return false
    let args := body.getAppArgs
    unless args.size == guard.arity do return false
    for i in guard.independentArgs do
      if (← whnf args[i]!).containsFVar x.fvarId! then return true
    return false

/-- Test-only oracle comparing the coarse capture decision with the unchanged raw pattern matcher. -/
def debugCaptureGuardProbe (rule : BackwardRule) (search : ProductionSearchContext) :
    Sym.SymM (Bool × Bool) := do
  let guarded ← violatesShapeGuard rule
    search.targetArgs[RelationLayout.functionIndex search.targetArgs]!
  let transaction ← runOwnerLocalTransaction false do
    let output ← mkFreshExprMVar (some search.outputType)
    let target := mkAppN search.target.getAppFn
      (search.normalizedTargetArgs.set! (RelationLayout.outputIndex search.normalizedTargetArgs)
        output)
    pure (← rule.productionPattern.unify? target).isSome
  let rawMatches ← match transaction with
    | .ok (matched, _) => pure matched
    | .error (ex, _) => throw ex
  pure (guarded, rawMatches)

private def promoteExpr (source destination : ContextId) (e : Expr) : Sym.SymM Expr := do
  match ← checkScopeTranslation source destination e with
  | .ok e => Sym.shareCommon e
  | .error message => throwError "fwd_deriv_sym: recipe promotion failed: {message}"

private def promoteProjectionPayload (source destination : ContextId)
    (payload : ProductProjectionPayload) : Sym.SymM ProductProjectionPayload := do
  let promote := promoteExpr source destination
  let descriptor := payload.descriptor
  let descriptor := { descriptor with
    scalar := ← promote descriptor.scalar
    selectedLeaves := ← descriptor.selectedLeaves.mapM promote
    primalProductType := ← descriptor.primalProductType.mapM promote
    tangentProductType := ← descriptor.tangentProductType.mapM promote
    primalLeafTypes := ← descriptor.primalLeafTypes.mapM promote
    tangentLeafTypes := ← descriptor.tangentLeafTypes.mapM promote
    leafNormedAddCommGroups := ← descriptor.leafNormedAddCommGroups.mapM promote
    leafNormedSpaces := ← descriptor.leafNormedSpaces.mapM promote
    leafTopologies := ← descriptor.leafTopologies.mapM promote
    leafFiberedAddTorsors := ← descriptor.leafFiberedAddTorsors.mapM promote
    leafSpaces := ← descriptor.leafSpaces.mapM promote
    sourceSpace := ← promote descriptor.sourceSpace
    sourceVAddCompatibility := ← promote descriptor.sourceVAddCompatibility
    projectedSpace := ← promote descriptor.projectedSpace
    compressedX := ← descriptor.compressedX.mapM promote
    compressedXdx := ← descriptor.compressedXdx.mapM promote
    restrictedBody := ← promote descriptor.restrictedBody }
  pure {
    scalar := ← promote payload.scalar
    structures := {
      field := ← promote payload.structures.field
      sourceNormedAddCommGroup := ← promote payload.structures.sourceNormedAddCommGroup
      sourceNormedSpace := ← promote payload.structures.sourceNormedSpace
      targetNormedAddCommGroup := ← promote payload.structures.targetNormedAddCommGroup
      targetNormedSpace := ← promote payload.structures.targetNormedSpace
      sourceTopology := ← promote payload.structures.sourceTopology
      targetTopology := ← promote payload.structures.targetTopology
      sourceFiberedAddTorsor := ← promote payload.structures.sourceFiberedAddTorsor
      targetFiberedAddTorsor := ← promote payload.structures.targetFiberedAddTorsor }
    projection := ← promote payload.projection
    compressedX := ← promote payload.compressedX
    restrictedFn := ← promote payload.restrictedFn
    parentFn := ← promote payload.parentFn
    parentX := ← promote payload.parentX
    parentY := ← promote payload.parentY
    parentXdx := ← promote payload.parentXdx
    descriptor }

private def internRecipeTree (rootOwner : ContextId) (root : RecipeTree) (budget nonce : Nat) : Sym.SymM
    (Array RuleRecipe × SolutionId) := do
  let rec visit (tree : RecipeTree) (arena : Array RuleRecipe)
      (ids : Std.HashMap SearchKey SolutionId) (fuel : Nat) : Sym.SymM
      (Array RuleRecipe × Std.HashMap SearchKey SolutionId × SolutionId) := do
    if fuel == 0 then throwError "fwd_deriv_sym: recipe promotion budget exhausted"
    if let some id := ids[tree.key]? then
      unless id < arena.size && arena[id]!.generation == nonce && arena[id]!.arenaIndex == id do
        throwError "fwd_deriv_sym: stale recipe cache generation"
      return (arena, ids, id)
    let mut arena := arena
    let mut ids := ids
    let mut plans := #[]
    for plan in tree.arguments do
      match plan with
      | .expression e => plans := plans.push (.expression (← promoteExpr tree.owner rootOwner e))
      | .instance e => plans := plans.push (.instance (← promoteExpr tree.owner rootOwner e))
      | .child child =>
        let (nextArena, nextIds, id) ← match fuel with
          | 0 => throwError "fwd_deriv_sym: recipe promotion budget exhausted"
          | fuel + 1 => visit child arena ids fuel
        arena := nextArena
        ids := nextIds
        plans := plans.push (.child { id, generation := nonce })
    let output ← promoteExpr tree.owner rootOwner tree.output
    let productProjection? ← tree.productProjection?.mapM
      (promoteProjectionPayload tree.owner rootOwner)
    let id := arena.size
    for plan in plans do
      if let .child child := plan then unless child.generation == nonce && child.id < id do
        throwError "fwd_deriv_sym: child recipe is not earlier than its parent"
    let structural? := if tree.ruleName == ``NumLean.hasFwdDeriv_id then some .identity
      else if tree.ruleName == ``NumLean.hasFwdDeriv_const then some .constant else none
    let structural? := match tree.structural? with | some kind => some kind | none => structural?
    let productProjection? := productProjection?.map fun payload =>
      { payload with child? := plans.findSome? fun
          | .child ref => some ref
          | _ => none }
    let recipe : RuleRecipe := {
      structural?
      productProjection?, ruleName := tree.ruleName, universes := tree.universes,
      arguments := plans, output, owner := rootOwner, generation := nonce, arenaIndex := id }
    arena := arena.push recipe
    ids := ids.insert tree.key id
    pure (arena, ids, id)
  termination_by fuel
  decreasing_by simp_all +arith
  let (arena, _, id) ← visit root #[] {} budget
  pure (arena, id)

private def theoremBinderCount (name : Name) : MetaM Nat := do
  let some info := (← getEnv).find? name
    | throwError "fwd_deriv_sym: final arena references unknown theorem {name}"
  let rec count : Expr → Nat
    | .forallE _ _ body _ => count body + 1
    | _ => 0
  pure (count info.type)

/-- Validate all immutable arena invariants before any proof-mode decision. -/
def finalArenaAudit (arena : Array RuleRecipe) (generation : Nat) : Sym.SymM Unit := do
  for i in [:arena.size] do
    let recipe := arena[i]!
    unless recipe.generation == generation && recipe.arenaIndex == i do
      throwError "fwd_deriv_sym: final arena generation/index audit failed"
    let binderCount ← theoremBinderCount recipe.ruleName
    match recipe.structural? with
    | none =>
      unless recipe.arguments.size == binderCount do
        throwError "fwd_deriv_sym: final ArgumentPlan binder count audit failed"
    | some .identity =>
      unless recipe.ruleName == ``NumLean.hasFwdDeriv_id && recipe.arguments.size == 2 &&
          recipe.productProjection?.isNone do
        throwError "fwd_deriv_sym: identity structural payload audit failed"
    | some .constant =>
      unless recipe.ruleName == ``NumLean.hasFwdDeriv_const &&
          recipe.arguments.size == binderCount && recipe.productProjection?.isNone do
        throwError "fwd_deriv_sym: constant structural payload audit failed"
    | some .projection =>
      unless (recipe.ruleName == ``NumLean.hasFwdDeriv_fst ||
          recipe.ruleName == ``NumLean.hasFwdDeriv_snd) && recipe.arguments.size == 2 &&
          recipe.productProjection?.isNone do
        throwError "fwd_deriv_sym: projection structural payload audit failed"
    | some .productProjection =>
      unless recipe.ruleName == ``NumLean.hasFwdDeriv_productProjection_compatibleSource &&
          recipe.arguments.size == 1 && recipe.productProjection?.isSome do
        throwError "fwd_deriv_sym: ProductProjection structural payload audit failed"
    let some slots ← contextSlots? recipe.owner
      | throwError "fwd_deriv_sym: final arena owner does not exist"
    let allowed := slots.foldl (init := {}) (·.insert ·)
    let mut roots := recipe.arguments.filterMap planExpr? |>.push recipe.output
    for plan in recipe.arguments do
      if let .child ref := plan then
        unless ref.generation == generation && ref.id < i && ref.id < arena.size do
          throwError "fwd_deriv_sym: final arena child reference audit failed"
    if let some payload := recipe.productProjection? then
      unless recipe.structural? == some .productProjection &&
          recipe.ruleName == ``NumLean.hasFwdDeriv_productProjection_compatibleSource do
        throwError "fwd_deriv_sym: ProductProjection payload/schema audit failed"
      let children := recipe.arguments.filterMap fun
        | .child ref => some ref
        | _ => none
      unless children.size == 1 && payload.child? == children[0]? do
        throwError "fwd_deriv_sym: ProductProjection child audit failed"
      roots := roots ++ #[payload.scalar, payload.projection, payload.compressedX,
        payload.restrictedFn, payload.parentFn, payload.parentX, payload.parentY,
        payload.parentXdx, payload.descriptor.restrictedBody, payload.descriptor.sourceSpace,
        payload.descriptor.sourceVAddCompatibility, payload.descriptor.projectedSpace] ++
        payload.structures.roots
      roots := roots ++ payload.descriptor.selectedLeaves ++ payload.descriptor.primalLeafTypes ++
        payload.descriptor.tangentLeafTypes
      roots := roots ++ payload.descriptor.leafNormedAddCommGroups ++
        payload.descriptor.leafNormedSpaces ++ payload.descriptor.leafTopologies ++
        payload.descriptor.leafFiberedAddTorsors ++ payload.descriptor.leafSpaces
      roots := roots ++ #[payload.descriptor.primalProductType,
        payload.descriptor.tangentProductType, payload.descriptor.compressedX,
        payload.descriptor.compressedXdx].filterMap id
    else if recipe.structural? == some .productProjection ||
        recipe.ruleName == ``NumLean.hasFwdDeriv_productProjection_compatibleSource then
      throwError "fwd_deriv_sym: ProductProjection structural node has no payload"
    if let some reason := scanClosed allowed roots then
      throwError "fwd_deriv_sym: final complete arena closure audit failed: {repr reason}"

/-- Root depth is zero. Each distinct uncached target consumes one shared step on its first entry;
cache hits, active cycles, and retries of transient failures consume none. `maxDepth = 0` permits the
root and rejects every child. -/
def selectProductionRecipe (db : CompiledRules) (search : ProductionSearchContext)
    (maxDepth : Nat := 100) (maxSteps : Nat := 10000) : Sym.SymM ProductionSelection := do
  let start ← profileNow search.profile
  let stepsRef ← IO.mkRef maxSteps
  let activeRef ← IO.mkRef (#[] : Array SearchKey)
  let successRef ← IO.mkRef ({} : Std.HashMap SearchKey RecipeTree)
  let failureRef ← IO.mkRef ({} : Std.HashMap SearchKey ProductionRejection)
  let enteredRef ← IO.mkRef ({} : Std.HashSet SearchKey)
  let successHitsRef ← if search.profile then some <$> IO.mkRef 0 else pure none
  let failureHitsRef ← if search.profile then some <$> IO.mkRef 0 else pure none
  let maxDepthRef ← IO.mkRef 0
  let stabilityCache ← IO.mkRef ({} : Std.HashMap ContextId (PHashSet Sym.ExprPtr))
  let stabilityHitsRef ← if search.profile then some <$> IO.mkRef 0 else pure none
  let stabilityMissesRef ← if search.profile then some <$> IO.mkRef 0 else pure none
  let orchestrationRef ← if search.profile then some <$> IO.mkRef ({} : OrchestrationAcc)
    else pure none
  let recordPhase (f : OrchestrationAcc → OrchestrationAcc) : IO Unit := do
    if let some phases := orchestrationRef then phases.modify f
  let increment (counter : Option (IO.Ref Nat)) : IO Unit := do
    if let some counter := counter then counter.modify (· + 1)
  let readCounter : Option (IO.Ref Nat) → IO Nat
    | some counter => counter.get
    | none => pure 0
  let searchLogRef ← IO.mkRef ({} : SearchLog)
  let recordFailure (reason : ProductionRejection) : IO Unit := do
    searchLogRef.modify fun log => { log with
      failures := log.failures.push reason
      counts := log.counts.insert reason (log.counts[reason]?.getD 0 + 1) }
  let recordCandidate (attempt : ProductionMatch) : IO Unit := do
    if search.profile || attempt.rejection?.isSome then
      searchLogRef.modify fun log => { log with
        attempts := log.attempts.push attempt
        candidates := log.candidates + (if search.profile then 1 else 0) }
  let ruleSet := db.fingerprint
  let rec searchTarget (current : ProductionSearchContext) (depth : Nat) (fuel : Nat) : Sym.SymM
      (Option RecipeTree × Array ProductionMatch × Std.HashMap ProductionRejection Nat) := do
    recordPhase fun phases =>
      { phases with targetPreparationNs := phases.targetPreparationNs + current.preparationNs }
    if depth > maxDepth then
      recordFailure .depthLimit
      return (none, #[], oneRejection .depthLimit)
    maxDepthRef.modify (·.max depth)
    let key : SearchKey := {
      context := current.lineage, ruleSet, targetHash := current.keyHash, target := current.keyTarget }
    let cacheStart ← profileNow current.profile
    if let some tree := (← successRef.get)[key]? then
      let cacheNs ← profileElapsed current.profile cacheStart
      recordPhase fun phases => { phases with cacheNs := phases.cacheNs + cacheNs }
      increment successHitsRef
      return (some tree, #[], {})
    if let some reason := (← failureRef.get)[key]? then
      let cacheNs ← profileElapsed current.profile cacheStart
      recordPhase fun phases => { phases with cacheNs := phases.cacheNs + cacheNs }
      increment failureHitsRef
      recordFailure reason
      return (none, #[], oneRejection reason)
    if (← activeRef.get).contains key then
      let cacheNs ← profileElapsed current.profile cacheStart
      recordPhase fun phases => { phases with cacheNs := phases.cacheNs + cacheNs }
      recordFailure .cycle
      return (none, #[], oneRejection .cycle)
    let cacheNs ← profileElapsed current.profile cacheStart
    recordPhase fun phases => { phases with cacheNs := phases.cacheNs + cacheNs }
    unless (← enteredRef.get).contains key do
      let steps ← stepsRef.get
      if steps == 0 then
        recordFailure .stepLimit
        return (none, #[], oneRejection .stepLimit)
      stepsRef.set (steps - 1)
      enteredRef.modify (·.insert key)
    activeRef.modify (·.push key)
    let targetDagSize := if current.profile then exprDagSize current.target else 0
    let mut attempts := #[]
    let mut counts : Std.HashMap ProductionRejection Nat := {}
    let mut failureOrder : Array ProductionRejection := #[]
    let solve : RecursiveSolver := fun target => do
      let childStart ← profileNow current.profile
      let targetArgs := target.getAppArgs
      unless RelationLayout.isRelationApp target do return .error .malformedTarget
      let outputType ← inferType targetArgs[RelationLayout.outputIndex targetArgs]!
      let childOutput ← mkFreshExprMVar (some outputType)
      let openTarget := mkAppN target.getAppFn
        (targetArgs.set! (RelationLayout.outputIndex targetArgs) childOutput)
      let prepared ← prepareProductionSearch openTarget current.lineage current.profile
        current.debugProjectionLeafMemo current.debugCoarseCaptureGuard true
      let childSearch ← match prepared with
        | .ok childSearch => pure childSearch
        | .error reason => return .error reason
      let failureCursor := (← searchLogRef.get).failures.size
      let (tree?, _, _) ← match fuel with
        | 0 => return .error .depthLimit
        | fuel + 1 => searchTarget childSearch (depth + 1) fuel
      let some tree := tree? | return .error <|
        (← searchLogRef.get).failures[failureCursor]?.getD .patternMismatch
      let inclusiveNs ← profileElapsed current.profile childStart
      let result : RecursiveResult := {
        recipe := tree
        output := tree.output
        conclusion := tree.conclusion
        inclusiveNs := inclusiveNs
        certifiedRoots := tree.certifiedRoots }
      pure (.ok result)
    match ← projectionCandidate current key solve with
    | .candidate result =>
      let publicResult : ProductionMatch := {
        rule := result.rule, recipe? := none, rejection? := result.rejection?, stats := result.stats
        depth, targetDagSize }
      attempts := attempts.push publicResult
      recordCandidate publicResult
      if let some reason := result.rejection? then
        counts := counts.insert reason (counts[reason]?.getD 0 + 1)
        failureOrder := failureOrder.push reason
        recordFailure reason
      if let some tree := result.recipe? then
        activeRef.modify (·.pop)
        successRef.modify (·.insert key tree)
        return (some tree, attempts, counts)
    | .inapplicable => pure ()
    let lookupStart ← profileNow current.profile
    let fn := current.targetArgs[RelationLayout.functionIndex current.targetArgs]!.consumeMData
    let directProjectionIndex? ← if fn.getAppFn.constName? == some ``Prod.fst then pure (some 0)
      else if fn.getAppFn.constName? == some ``Prod.snd then pure (some 1)
      else pure ((← foldDirectProductProjection? fn).map (·.1))
    let structural := match directProjectionIndex? with
      | some 0 => db.rules.filter (·.name == ``NumLean.hasFwdDeriv_fst)
      | some 1 => db.rules.filter (·.name == ``NumLean.hasFwdDeriv_snd)
      | _ => match current.y.consumeMData with
      | .letE .. => db.structuralRules.filter (·.name == ``NumLean.hasFwdDeriv_let)
      | .proj ``Prod 0 _ => db.rules.filter (·.name == ``NumLean.hasFwdDeriv_fst)
      | .proj ``Prod 1 _ => db.rules.filter (·.name == ``NumLean.hasFwdDeriv_snd)
      | _ => match coarseHead? current.y with
        | some ``Prod.fst => db.rules.filter (·.name == ``NumLean.hasFwdDeriv_fst)
        | some ``Prod.snd => db.rules.filter (·.name == ``NumLean.hasFwdDeriv_snd)
        | _ => structuralCandidates db fn
    let candidates := structural ++ coarseCandidates db (coarseHead? current.y)
    let lookupNs ← profileElapsed current.profile lookupStart
    recordPhase fun phases =>
      { phases with coarseLookupNs := phases.coarseLookupNs + lookupNs }
    for rule in candidates do
      let result ← if current.debugCoarseCaptureGuard && (← violatesShapeGuard rule fn) then
        pure (candidateRejected rule.name .patternMismatch { coarseCaptureSkips := 1 })
      else if rule.name == ``NumLean.hasFwdDeriv_id then
        let structuralStart ← profileNow current.profile
        let result ← match ← structuralIdentitySearch? current with
        | some identitySearch =>
          identityCandidate identitySearch key stabilityCache stabilityHitsRef stabilityMissesRef
        | none => pure (candidateRejected rule.name .patternMismatch)
        let structuralNs ← profileElapsed current.profile structuralStart
        pure { result with stats := { result.stats with structuralDispatchNs := structuralNs } }
      else if rule.name == ``NumLean.hasFwdDeriv_fst || rule.name == ``NumLean.hasFwdDeriv_snd then
        directProjectionCandidate rule.name current key stabilityCache
          stabilityHitsRef stabilityMissesRef
      else
        matchProductionCandidate rule current key stabilityCache
          stabilityHitsRef stabilityMissesRef solve
      let publicResult : ProductionMatch := {
        rule := result.rule, recipe? := none, rejection? := result.rejection?, stats := result.stats
        depth, targetDagSize }
      attempts := attempts.push publicResult
      recordCandidate publicResult
      if let some reason := result.rejection? then
        counts := counts.insert reason (counts[reason]?.getD 0 + 1)
        failureOrder := failureOrder.push reason
        recordFailure reason
      if let some tree := result.recipe? then
        activeRef.modify (·.pop)
        successRef.modify (·.insert key tree)
        return (some tree, attempts, counts)
    activeRef.modify (·.pop)
    if !failureOrder.isEmpty && failureOrder.all stableFailure then
      failureRef.modify (·.insert key failureOrder[0]!)
    return (none, attempts, counts)
  termination_by fuel
  decreasing_by simp_all +arith
  let (tree?, _, _) ← searchTarget search 0 (maxDepth + 1)
  let (recipes, recipe?, projectionPromotionAuditNs) ← match tree? with
    | none => pure (#[], none, 0)
    | some tree =>
      let projectionPayload := tree.productProjection?.isSome
      let recipeStart ← profileNow search.profile
      let nonce ← recipeArenaNonce.modifyGet fun nonce => (nonce, nonce + 1)
      let (recipes, id) ← internRecipeTree search.lineage tree (maxSteps + 1) nonce
      let recipeNs ← profileElapsed search.profile recipeStart
      recordPhase fun phases => { phases with recipeTreeNs := phases.recipeTreeNs + recipeNs }
      let auditStart ← profileNow search.profile
      finalArenaAudit recipes nonce
      let auditNs ← profileElapsed search.profile auditStart
      recordPhase fun phases => { phases with finalAuditNs := phases.finalAuditNs + auditNs }
      pure (recipes, recipes[id]?, if projectionPayload then recipeNs + auditNs else 0)
  let elapsedNs := (← profileElapsed search.profile start) + search.preparationNs
  let searchLog ← searchLogRef.get
  let attempts := searchLog.attempts
  let rejectionCounts := searchLog.counts
  let orderedFailures := searchLog.failures
  let orchestration ← match orchestrationRef with
    | some phases => phases.get
    | none => pure {}
  let attributed := attempts.foldl (init := 0) fun total attempt => total +
    attempt.stats.setupNs + attempt.stats.patternNs + attempt.stats.recursiveDispatchNs +
    attempt.stats.structuralDispatchNs + attempt.stats.argumentsNs + attempt.stats.outputNs +
    attempt.stats.stabilityNs + attempt.stats.rollbackNs + attempt.stats.resharingNs
  let attributed := attributed + orchestration.targetPreparationNs + orchestration.cacheNs +
    orchestration.coarseLookupNs + orchestration.recipeTreeNs + orchestration.finalAuditNs
  if attributed > elapsedNs then
    throwError "fwd_deriv_sym: overlapping S4 profile phases: attributed={attributed} total={elapsedNs}"
  let uninstrumentedNs := elapsedNs - attributed
  let successCacheHits ← readCounter successHitsRef
  let failureCacheHits ← readCounter failureHitsRef
  let stabilityCacheHits ← readCounter stabilityHitsRef
  let stabilityCacheMisses ← readCounter stabilityMissesRef
  pure {
    recipe?, attempts, rejectionCounts, elapsedNs, recipes
    successCacheHits
    failureCacheHits
    maxRecursionDepth := ← maxDepthRef.get
    stepsUsed := maxSteps - (← stepsRef.get)
    candidatesAttempted := searchLog.candidates
    orderedFailures
    primaryFailure? := orderedFailures[0]?
    stabilityCacheHits
    stabilityCacheMisses
    targetPreparationNs := orchestration.targetPreparationNs
    cacheNs := orchestration.cacheNs
    coarseLookupNs := orchestration.coarseLookupNs
    recipeTreeNs := orchestration.recipeTreeNs
    finalAuditNs := orchestration.finalAuditNs
    projectionPromotionAuditNs
    uninstrumentedNs }

end NumLean.Tactic.FwdDerivSym
