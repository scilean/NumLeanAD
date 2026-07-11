import NumLeanAD.Tactic.FwdDeriv.Projection

namespace NumLean.Tactic.FwdDeriv.Test

open Lean Meta

private def mkClass (name : Name) (args : Array Expr) : MetaM Expr := do
  let mut application ← mkConstWithFreshMVarLevels name
  let mut type ← inferType application
  let mut next := 0
  while type.isForall do
    let .forallE _ binderType body binderInfo := type | unreachable!
    let arg ← if binderInfo.isExplicit then
      let arg := args[next]!
      next := next + 1
      pure arg
    else synthInstance binderType
    application := mkApp application arg
    type := body.instantiate1 arg
  unless next == args.size do throwError "unused test class arguments"
  pure application

private def assertConstHead (expected : Name) (value : Expr) : MetaM Unit := do
  unless value.getAppFn.isConstOf expected do
    throwError "expected {expected}, got{indentExpr value}"

run_meta do
  let leaf := mkConst ``Int
  let pair ← mkAppM ``Prod #[leaf, leaf]
  let nested ← mkAppM ``Prod #[pair, leaf]
  let request ← mkClass ``NumLean.FiberedAddTorsor #[nested, nested]
  let leafRequest ← mkClass ``NumLean.FiberedAddTorsor #[leaf, leaf]
  let action : FwdDerivM (Expr × Expr) := do
    let first ← Internal.synthesizeStructuralInstanceForTest request
    let second ← Internal.synthesizeStructuralInstanceForTest request
    pure (first, second)
  let ((first, second), state) ← withLocalDecl `leafTorsor .instImplicit leafRequest fun _ =>
    (action.run {}).run {}
  assertConstHead ``NumLean.FiberedAddTorsor.instProd first
  assertConstHead ``NumLean.FiberedAddTorsor.instProd second
  unless state.statistics.structuralInstanceConstructorBuilds >= 2 do
    throwError "nested product synthesis did not recursively build product constructors"
  unless state.statistics.structuralInstanceCacheHits > 0 do
    throwError "repeated canonical product synthesis did not hit the cache"
  unless state.statistics.structuralInstanceOrdinarySynthCalls > 0 do
    throwError "constructor prerequisites did not use ordinary instance synthesis"

run_meta do
  let leaf := mkConst ``Real
  let pair ← mkAppM ``Prod #[leaf, leaf]
  let request ← mkClass
    ``NumLean.FiberedAddTorsor.TopologicalFiberedAddTorsor #[pair, pair]
  let (result, state) ← ((Internal.synthesizeStructuralInstanceForTest request).run {}).run {}
  assertConstHead ``NumLean.FiberedAddTorsor.instTopologicalFiberedAddTorsorProd result
  unless state.statistics.structuralInstanceConstructorBuilds == 1 do
    throwError "topological product synthesis built {state.statistics.structuralInstanceConstructorBuilds}, expected one constructor"

run_meta do
  let leaf := mkConst ``Int
  let request ← mkClass ``AddGroup #[leaf]
  let (result, state) ← ((Internal.synthesizeStructuralInstanceForTest request).run {}).run {}
  unless ← isDefEq (← inferType result) request do
    throwError "ordinary fallback returned an incompatible instance"
  unless state.statistics.structuralInstanceOrdinarySynthCalls == 1 do
    throwError "unsupported class did not make exactly one ordinary synthesis call"

run_meta do
  let leaf := mkConst ``Int
  let request ← mkClass
    ``NumLean.FiberedAddTorsor.TopologicalFiberedAddTorsor #[leaf, leaf]
  let instanceType := request
  let (_, firstState) ← withLocalDecl `firstInstance .instImplicit instanceType fun _ =>
    ((Internal.synthesizeStructuralInstanceForTest request).run {}).run {}
  let secondState ← withLocalDecl `secondInstance .instImplicit instanceType fun secondInstance => do
    let (result, state) ← ((Internal.synthesizeStructuralInstanceForTest request).run {}).run firstState
    unless (← result.collectFVars.run {}).2.fvarIds.contains secondInstance.fvarId! do
      throwError "ordinary synthesis did not select the active local instance"
    unless ← isDefEq (← inferType result) request do
      throwError "local-context synthesis returned an incompatible instance"
    pure state
  unless secondState.statistics.structuralInstanceCacheHits ==
      firstState.statistics.structuralInstanceCacheHits do
    throwError "cache entry escaped across different local-instance contexts"

run_meta do
  let leaf := mkConst ``Real
  let pair ← mkAppM ``Prod #[leaf, leaf]
  let tangent ← mkFreshExprMVar (some (mkSort (.succ .zero)))
  unless ← isDefEq tangent pair do throwError "failed to assign the tangent metavariable"
  let request ← mkClass ``NumLean.FiberedAddTorsor #[tangent, pair]
  let (result, state) ← ((Internal.synthesizeStructuralInstanceForTest request).run {}).run {}
  assertConstHead ``NumLean.FiberedAddTorsor.instProd result
  unless state.statistics.structuralInstanceConstructorBuilds == 1 do
    throwError "assigned-metavariable request built {state.statistics.structuralInstanceConstructorBuilds}, expected one constructor"

axiom identityFixture (x dx : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) out

axiom constantFixture (x dx k : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun _ : ℝ => k) x k (x, dx) out

axiom oneFixture (a b c da db dc : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ × (ℝ × ℝ) => z.2.1)
    (a, (b, c)) b ((a, (b, c)), (da, (db, dc))) out

axiom sparseFixture (a b c d e da db dc dd de : ℝ)
    (out : (ℝ × ℝ) × (ℝ × ℝ)) :
  HasFwdDeriv ℝ (fun z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) => (z.1, z.2.2.2.1))
    (a, (b, (c, (d, e)))) (a, d)
    ((a, (b, (c, (d, e)))), (da, (db, (dc, (dd, de))))) out

private partial def synthStructural (goal : Goal) : FwdDerivM Result := do
  let some result ← dispatchStructural goal synthStructural
    | throwError "structural test callback reached a non-structural goal"
  pure result

private def runFixture (name : Name) (expected : Array Expr → MetaM Expr)
    (expectedProjections : Nat) : MetaM Unit := do
  let info ← getConstInfo name
  forallTelescope info.type fun xs target => do
    let targetArgs := target.getAppArgs
    let outputType ← inferType targetArgs.back!
    let run (mode : ProofMode) := do
      let output ← mkFreshExprSyntheticOpaqueMVar outputType
      let candidateTarget := mkAppN target.getAppFn
        (targetArgs.set! (targetArgs.size - 1) output)
      let proofGoal ← mkFreshExprSyntheticOpaqueMVar candidateTarget
      let decl ← recognize proofGoal.mvarId!
      let (result, state) ← ((synthStructural decl.goal).run
        { config := { proof := mode } }).run {}
      pure (decl, result, state)
    let (decl, result, state) ← run .full
    let (_, synthetic, syntheticState) ← run .synthetic
    let expectedOutput ← expected xs
    unless ← isDefEq result.ydy expectedOutput do
      throwError "{name}: generated output{indentExpr result.ydy}\ndoes not match{indentExpr expectedOutput}"
    let some proof := result.proof | throwError "{name}: no full proof was generated"
    if result.ydy.hasExprMVar || proof.hasExprMVar || (← hasUnresolvedLevelMVars result.ydy) ||
        (← hasUnresolvedLevelMVars proof) then
      throwError "{name}: full projection retained unresolved metavariables"
    unless ← isDefEq (← inferType proof) (mkApp decl.goal.abstractedTarget result.ydy) do
      throwError "{name}: generated proof has the wrong type"
    unless state.statistics.projectionCount == expectedProjections do
      throwError "{name}: expected {expectedProjections} projection dispatches, got {state.statistics.projectionCount}"
    unless ← isDefEq result.ydy synthetic.ydy do
      throwError "{name}: full and synthetic projection outputs differ"
    if synthetic.proof.isSome then throwError "{name}: synthetic projection retained a proof"
    unless syntheticState.statistics.projectionCount == expectedProjections do
      throwError "{name}: synthetic mode selected a different structural path"

run_meta runFixture ``identityFixture (fun xs => mkAppM ``Prod.mk #[xs[0]!, xs[1]!]) 0
run_meta do
  runFixture ``constantFixture (fun xs => do
    let zeroInst ← synthInstance (mkApp (← mkConstWithFreshMVarLevels ``Zero) (← inferType xs[2]!))
    let zero := mkApp2 (← mkConstWithFreshMVarLevels ``Zero.zero) (← inferType xs[2]!) zeroInst
    mkAppM ``Prod.mk #[xs[2]!, zero]) 0
run_meta do
  runFixture ``oneFixture (fun xs => mkAppM ``Prod.mk #[xs[1]!, xs[4]!]) 1
run_meta do
  runFixture ``sparseFixture (fun xs => do
    let primal ← mkAppM ``Prod.mk #[xs[0]!, xs[3]!]
    let tangent ← mkAppM ``Prod.mk #[xs[5]!, xs[8]!]
    mkAppM ``Prod.mk #[primal, tangent]) 1

end NumLean.Tactic.FwdDeriv.Test
