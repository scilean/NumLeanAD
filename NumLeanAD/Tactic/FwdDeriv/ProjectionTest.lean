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

private partial def stripBinders : Expr → Expr
  | .lam _ _ body _ | .letE _ _ _ body _ => stripBinders body
  | .mdata _ body => stripBinders body
  | e => e

private partial def containsConst (name : Name) : Expr → Bool
  | .const current _ => current == name
  | .app f a => containsConst name f || containsConst name a
  | .lam _ t b _ | .forallE _ t b _ => containsConst name t || containsConst name b
  | .letE _ t v b _ => containsConst name t || containsConst name v || containsConst name b
  | .mdata _ b | .proj _ _ b => containsConst name b
  | _ => false

private def legacyDerivativeTheorems : Array Name :=
  #[``NumLean.FiberedAddTorsor.hasTDerivAt_id,
    ``NumLean.FiberedAddTorsor.hasTDerivAt_fst,
    ``NumLean.FiberedAddTorsor.hasTDerivAt_snd,
    ``NumLean.FiberedAddTorsor.HasTDerivAt.comp,
    ``NumLean.FiberedAddTorsor.HasTDerivAt.prodMk]

run_meta do
  let ordinary := Exception.error .missing m!"ordinary projection non-applicability"
  let fatal := Exception.internal Lean.Meta.isDefEqStuckExceptionId
  if Internal.isFatalProjectionExceptionForTest ordinary then
    throwError "ordinary projection exception was classified as fatal"
  unless Internal.isFatalProjectionExceptionForTest fatal do
    throwError "internal projection exception was not classified as fatal"
  let marker ← mkFreshExprMVar (mkConst ``Nat)
  let mutate : FwdDerivM Unit := modify fun state =>
    { state with statistics := { state.statistics with projectionCount := 17 } }
  let ordinaryAttempt : FwdDerivM (Option Unit) := do
    mutate
    marker.mvarId!.assign (mkNatLit 1)
    throw ordinary
  let (ordinaryResult, ordinaryState) ←
    ((Internal.transactionalForTest ordinaryAttempt).run {}).run {}
  unless ordinaryResult.isNone && ordinaryState.statistics.projectionCount == 0 do
    throwError "ordinary transactional failure did not restore tactic state"
  if ← marker.mvarId!.isAssigned then
    throwError "ordinary transactional failure did not restore Meta state"
  let fatalAttempt : FwdDerivM (Option Unit) := do
    mutate
    throw fatal
  try
    let _ ← ((Internal.transactionalForTest fatalAttempt).run {}).run {}
    throwError "fatal transactional exception was swallowed"
  catch ex =>
    unless Internal.isFatalProjectionExceptionForTest ex do throw ex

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

axiom deepFixture (a b c d e f g da db dc dd de df dg : ℝ)
    (out : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ))) :
  HasFwdDeriv ℝ
    (fun z : ℝ × (ℝ × (ℝ × (ℝ × (ℝ × (ℝ × ℝ))))) => (z.1, z.2.2.2.1, z.2.2.2.2.2.2))
    (a, (b, (c, (d, (e, (f, g)))))) (a, d, g)
    ((a, (b, (c, (d, (e, (f, g)))))), (da, (db, (dc, (dd, (de, (df, dg))))))) out

universe u v₁ v₂ w₁ w₂
axiom heterogeneousFixture
    {𝕜 : Type u} {TA : Type w₁} {TB : Type w₂} {A : Type v₁} {B : Type v₂}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup TA] [NormedSpace 𝕜 TA]
    [NormedAddCommGroup TB] [NormedSpace 𝕜 TB]
    [TopologicalSpace A] [NumLean.FiberedAddTorsor.TopologicalFiberedAddTorsor TA A]
    [TopologicalSpace B] [NumLean.FiberedAddTorsor.TopologicalFiberedAddTorsor TB B]
    (a : A) (b : B) (da : TA) (db : TB) (out : B × TB) :
    HasFwdDeriv 𝕜 (fun z : A × B => z.2) (a, b) b ((a, b), (da, db)) out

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
    let run (mode : ProofMode) (productProjection := true) := do
      let output ← mkFreshExprSyntheticOpaqueMVar outputType
      let candidateTarget := mkAppN target.getAppFn
        (targetArgs.set! (targetArgs.size - 1) output)
      let proofGoal ← mkFreshExprSyntheticOpaqueMVar candidateTarget
      let decl ← recognize proofGoal.mvarId!
      let (result, state) ← ((synthStructural decl.goal).run
        { config := { proof := mode, productProjection } }).run {}
      pure (decl, result, state)
    let (decl, result, state) ← run .full
    let (_, synthetic, syntheticState) ← run .synthetic
    let (_, legacy, legacyState) ← run .full false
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
    unless ← isDefEq result.ydy legacy.ydy do
      throwError "{name}: legacy and ProductProjection outputs differ"
    if synthetic.proof.isSome then throwError "{name}: synthetic projection retained a proof"
    unless syntheticState.statistics.projectionCount == expectedProjections do
      throwError "{name}: synthetic mode selected a different structural path"
    unless legacyState.statistics.projectionCount == expectedProjections do
      throwError "{name}: explicit legacy mode selected a different structural path"
    unless state.statistics.projectionCount == expectedProjections do
      throwError "{name}: ProductProjection selected a different structural path"
    if expectedProjections > 0 then
      unless state.statistics.productProjectionSuccesses == expectedProjections &&
          state.statistics.productProjectionFailures == 0 &&
          state.statistics.productProjectionLegacyFallbacks == 0 &&
          state.statistics.legacyCertificateConstructions == 0 do
        throwError "{name}: default reflected path counters show failure or legacy construction"
      unless legacyState.statistics.productProjectionSuccesses == 0 &&
          legacyState.statistics.productProjectionFailures == 0 &&
          legacyState.statistics.productProjectionLegacyFallbacks == 0 &&
          legacyState.statistics.legacyCertificateConstructions == expectedProjections do
        throwError "{name}: explicit false did not exclusively use legacy construction"
      let some reflectedProof := result.proof
        | throwError "{name}: ProductProjection did not retain its proof"
      assertConstHead ``NumLean.hasFwdDeriv_productProjection (stripBinders reflectedProof).getAppFn
      if legacyDerivativeTheorems.any (containsConst · reflectedProof) then
        throwError "{name}: reflected proof contains a tactic-generated derivative certificate"

private def runHeterogeneousFixture : MetaM Unit := do
  let info ← getConstInfo ``heterogeneousFixture
  forallTelescope info.type fun _ target => do
    let targetArgs := target.getAppArgs
    let outputType ← inferType targetArgs.back!
    let run (config : Config := {}) := do
      let output ← mkFreshExprSyntheticOpaqueMVar outputType
      let candidateTarget := mkAppN target.getAppFn
        (targetArgs.set! (targetArgs.size - 1) output)
      let proofGoal ← mkFreshExprSyntheticOpaqueMVar candidateTarget
      let decl ← recognize proofGoal.mvarId!
      let (result, state) ← ((synthStructural decl.goal).run
        { config }).run {}
      pure (decl, result, state)
    let (_, legacy, legacyState) ← run { productProjection := false }
    let (decl, reflected, state) ← run
    unless ← isDefEq legacy.ydy reflected.ydy do
      throwError "heterogeneous fixture produced different legacy and reflected outputs"
    let some proof := reflected.proof | throwError "heterogeneous fixture retained no proof"
    unless ← isDefEq (← inferType proof) (mkApp decl.goal.abstractedTarget reflected.ydy) do
      throwError "heterogeneous reflected proof has the wrong type"
    unless state.statistics.productProjectionSuccesses == 1 &&
        state.statistics.legacyCertificateConstructions == 0 do
      throwError "heterogeneous fixture did not use the reflected path exclusively"
    unless legacyState.statistics.productProjectionSuccesses == 0 &&
        legacyState.statistics.legacyCertificateConstructions == 1 do
      throwError "heterogeneous fixture explicit false did not use the legacy path"


private def runFallbackFixture : MetaM Unit := do
  let info ← getConstInfo ``heterogeneousFixture
  forallTelescope info.type fun _ target => do
    let targetArgs := target.getAppArgs
    let outputType ← inferType targetArgs.back!
    let prepare := do
      let output ← mkFreshExprSyntheticOpaqueMVar outputType
      let candidateTarget := mkAppN target.getAppFn
        (targetArgs.set! (targetArgs.size - 1) output)
      let proofGoal ← mkFreshExprSyntheticOpaqueMVar candidateTarget
      recognize proofGoal.mvarId!
    let legacyDecl ← prepare
    let (legacy, _) ← ((synthStructural legacyDecl.goal).run
      { config := { productProjection := false } }).run {}
    let reflectedDecl ← prepare
    let (fallback, state) ← ((synthStructural reflectedDecl.goal).run
      { config := { transparency := .default } }).run {}
    unless ← isDefEq legacy.ydy fallback.ydy do
      throwError "legacy fallback changed the heterogeneous projection output"
    let some proof := fallback.proof | throwError "legacy fallback retained no proof"
    unless ← isDefEq (← inferType proof) (mkApp reflectedDecl.goal.abstractedTarget fallback.ydy) do
      throwError "legacy fallback proof has the wrong type"
    unless state.statistics.productProjectionFailures == 1 &&
        state.statistics.productProjectionLegacyFallbacks == 1 &&
        state.statistics.legacyCertificateConstructions == 1 &&
        state.statistics.productProjectionSuccesses == 0 &&
        state.statistics.productProjectionLastFailure.isSome do
      throwError m!"controlled reflected failure did not record a legacy fallback\nfailures={state.statistics.productProjectionFailures}, fallbacks={state.statistics.productProjectionLegacyFallbacks}, legacy={state.statistics.legacyCertificateConstructions}, successes={state.statistics.productProjectionSuccesses}, diagnostic={state.statistics.productProjectionLastFailure}"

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
run_meta do
  runFixture ``deepFixture (fun xs => do
    let middleLast ← mkAppM ``Prod.mk #[xs[3]!, xs[6]!]
    let primal ← mkAppM ``Prod.mk #[xs[0]!, middleLast]
    let tangentMiddleLast ← mkAppM ``Prod.mk #[xs[10]!, xs[13]!]
    let tangent ← mkAppM ``Prod.mk #[xs[7]!, tangentMiddleLast]
    mkAppM ``Prod.mk #[primal, tangent]) 1
run_meta runHeterogeneousFixture
run_meta runFallbackFixture


end NumLean.Tactic.FwdDeriv.Test
