import NumLeanAD.Tactic.FwdDeriv.Core

namespace NumLean.Tactic.FwdDeriv.CoreTest

open Lean Meta NumLean.Tactic.FwdDeriv

inductive AutoWitness : Prop where
  | intro : AutoWitness

axiom addFixture (x dx : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) out

axiom mulFixture (x dx : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ => z * z) x (x * x) (x, dx) out

axiom cubicFixture (x dx : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ => z * z * z) x (x * x * x) (x, dx) out

axiom pairFixture (x dx : ℝ) (out : (ℝ × ℝ) × (ℝ × ℝ)) :
  HasFwdDeriv ℝ (fun z : ℝ => (z + z, z * z)) x (x + x, x * x) (x, dx) out

axiom applyFixture (x dx : Fin 3 → ℝ) (i : Fin 3) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun z : Fin 3 → ℝ => z i) x (x i) (x, dx) out

axiom compositionFixture (x dx y : ℝ) (g : ℝ → ℝ) (f : ℝ → ℝ)
    (hgOut hfOut out : ℝ × ℝ)
    (hg : HasFwdDeriv ℝ g x (g x) (x, dx) hgOut)
    (hf : HasFwdDeriv ℝ f (g x) (f (g x)) hgOut hfOut) :
    HasFwdDeriv ℝ (fun z => f (g z)) x (f (g x)) (x, dx) out

@[fwd_deriv 5000] axiom rejectedRule (x dx : ℝ) (bad : False) :
  HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) (x + x, 37)

@[fwd_deriv 4900] axiom rollbackFallback (x dx : ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) (x + x, dx + dx)

axiom rollbackFixture (x dx : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) out

@[fwd_deriv 6000] theorem autoParamRule (x dx : ℝ)
    (_ : AutoWitness := by exact AutoWitness.intro) :
    HasFwdDeriv ℝ (fun z : ℝ => -z) x (-x) (x, dx) (-x, -dx) := by
  exact NumLean.hasFwdDeriv_neg (NumLean.hasFwdDeriv_id (𝕜 := ℝ) x (x, dx))

axiom autoParamFixture (x dx : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ => -z) x (-x) (x, dx) out

axiom opaqueFunction : ℝ → ℝ

axiom opaqueFixture (x dx : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ opaqueFunction x (opaqueFunction x) (x, dx) out

axiom projectionCacheFixture (a b da db : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ × ℝ => z.1) (a, b) a ((a, b), (da, db)) out

private def runFixture (name : Name) (expected : Array Expr → MetaM Expr)
    (checkStats : Statistics → MetaM Unit := fun _ => pure ()) : MetaM Unit := do
  let info ← getConstInfo name
  forallTelescope info.type fun xs target => do
    let args := target.getAppArgs
    let outputType ← inferType args.back!
    let run (mode : ProofMode) := do
      let output ← mkFreshExprSyntheticOpaqueMVar outputType
      let proofGoal ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN target.getAppFn (args.set! (args.size - 1) output))
      let decl ← recognize proofGoal.mvarId!
      let (result, state) ← ((synthesize decl.goal).run
        { config := { proof := mode } }).run {}
      pure (decl, result, state)
    let (decl, result, state) ← run .full
    let (_, synthetic, syntheticState) ← run .synthetic
    let expectedOutput ← expected xs
    unless ← isDefEq result.ydy expectedOutput do
      throwError "{name}: generated output{indentExpr result.ydy}\ndoes not match{indentExpr expectedOutput}"
    let some proof := result.proof | throwError "{name}: no proof was generated"
    unless ← isDefEq (← inferType proof) (mkApp decl.goal.abstractedTarget result.ydy) do
      throwError "{name}: generated proof has the wrong type"
    unless ← isDefEq result.ydy synthetic.ydy do
      throwError "{name}: full and synthetic outputs differ"
    if synthetic.proof.isSome then throwError "{name}: synthetic result retained a proof"
    for (rule, count) in state.statistics.successfulRules do
      unless (syntheticState.statistics.successfulRules.get? rule).getD 0 == count do
        throwError "{name}: full and synthetic selected different successful rules"
    for (rule, count) in syntheticState.statistics.successfulRules do
      unless (state.statistics.successfulRules.get? rule).getD 0 == count do
        throwError "{name}: synthetic selected an additional successful rule"
    checkStats state.statistics
    checkStats syntheticState.statistics

private def pair (a b : Expr) : MetaM Expr := mkAppM ``Prod.mk #[a, b]

run_meta runFixture ``addFixture fun xs => do
  pair (← mkAppM ``HAdd.hAdd #[xs[0]!, xs[0]!])
    (← mkAppM ``HAdd.hAdd #[xs[1]!, xs[1]!])

run_meta runFixture ``mulFixture fun xs => do
  pair (← mkAppM ``HMul.hMul #[xs[0]!, xs[0]!])
    (← mkAppM ``HAdd.hAdd #[← mkAppM ``HSMul.hSMul #[xs[0]!, xs[1]!],
      ← mkAppM ``HSMul.hSMul #[xs[0]!, xs[1]!]])

run_meta runFixture ``cubicFixture fun xs => do
  let xx ← mkAppM ``HMul.hMul #[xs[0]!, xs[0]!]
  let xxx ← mkAppM ``HMul.hMul #[xx, xs[0]!]
  let dxx ← mkAppM ``HAdd.hAdd #[← mkAppM ``HSMul.hSMul #[xs[0]!, xs[1]!],
    ← mkAppM ``HSMul.hSMul #[xs[0]!, xs[1]!]]
  pair xxx (← mkAppM ``HAdd.hAdd #[← mkAppM ``HSMul.hSMul #[xx, xs[1]!],
    ← mkAppM ``HSMul.hSMul #[xs[0]!, dxx]])

run_meta runFixture ``pairFixture fun xs => do
  let add ← pair (← mkAppM ``HAdd.hAdd #[xs[0]!, xs[0]!])
    (← mkAppM ``HAdd.hAdd #[xs[1]!, xs[1]!])
  let mul ← pair (← mkAppM ``HMul.hMul #[xs[0]!, xs[0]!])
    (← mkAppM ``HAdd.hAdd #[← mkAppM ``HSMul.hSMul #[xs[0]!, xs[1]!],
      ← mkAppM ``HSMul.hSMul #[xs[0]!, xs[1]!]])
  pair (← pair (← mkAppM ``Prod.fst #[add]) (← mkAppM ``Prod.fst #[mul]))
    (← pair (← mkAppM ``Prod.snd #[add]) (← mkAppM ``Prod.snd #[mul]))

run_meta runFixture ``applyFixture fun xs => do
  pair (← mkAppM' xs[0]! #[xs[2]!]) (← mkAppM' xs[1]! #[xs[2]!])

run_meta runFixture ``compositionFixture fun xs => pure xs[6]!

run_meta runFixture ``autoParamFixture (fun xs => do
    pair (← mkAppM ``Neg.neg #[xs[0]!]) (← mkAppM ``Neg.neg #[xs[1]!])) fun stats => do
  unless (stats.successfulRules.get? ``autoParamRule).getD 0 == 1 do
    throwError "the autoParam rule was not proved and selected"

run_meta runFixture ``rollbackFixture (fun xs => do
    pair (← mkAppM ``HAdd.hAdd #[xs[0]!, xs[0]!])
      (← mkAppM ``HAdd.hAdd #[xs[1]!, xs[1]!])) fun stats => do
  unless stats.sideConditionFailures > 0 do
    throwError "the rejected high-priority side condition was not recorded; attempted {stats.candidatesAttempted}, successful {repr stats.successfulRules}"
  unless (stats.successfulRules.get? ``rollbackFallback).getD 0 == 1 do
    throwError "the valid fallback was not selected after rollback"

private def recognizedFixture (name : Name) (k : Goal → MetaM Unit) : MetaM Unit := do
  let info ← getConstInfo name
  forallTelescope info.type fun _ target => do
    let output ← mkFreshExprSyntheticOpaqueMVar (← inferType target.getAppArgs.back!)
    let proofGoal ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN target.getAppFn (target.getAppArgs.set! (target.getAppArgs.size - 1) output))
    k (← recognize proofGoal.mvarId!).goal

run_meta recognizedFixture ``addFixture fun goal => do
  let (_, state) ← ((do
    discard <| synthesize goal
    discard <| synthesize goal).run {}).run {}
  unless state.statistics.successCacheHits == 1 do
    throwError "expected one success-cache hit, got {state.statistics.successCacheHits}"

run_meta recognizedFixture ``addFixture fun goal => do
  let (synthetic, state) ← ((synthesize goal).run { config := { proof := .synthetic } }).run {}
  if synthetic.proof.isSome then throwError "synthetic search retained a proof"
  let syntheticHits := state.statistics.successCacheHits
  let (full, state) ← ((synthesize goal).run {}).run state
  if full.proof.isNone then throwError "a full run reused a proofless synthetic result"
  unless state.statistics.successCacheHits == syntheticHits do
    throwError "synthetic success caching leaked across proof modes"

run_meta recognizedFixture ``cubicFixture fun goal => do
  let (first, state) ← ((synthesize goal).run
    { config := { proof := .synthetic } }).run {}
  let (second, state) ← ((synthesize goal).run
    { config := { proof := .synthetic } }).run state
  unless ← isDefEq first.ydy second.ydy do
    throwError "synthetic success-cache output differs from validated search output"
  unless state.statistics.successCacheHits > 0 do
    throwError "repeated validated synthetic subgoals did not use the synthetic cache"
  if first.proof.isSome || second.proof.isSome then
    throwError "synthetic success cache retained a proof"

run_meta do
  let info ← getConstInfo ``addFixture
  forallTelescope info.type fun _ target => do
    let args := target.getAppArgs
    let output ← mkFreshExprSyntheticOpaqueMVar (← inferType args.back!)
    let proofGoal ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN target.getAppFn (args.set! (args.size - 1) output))
    let (result, _) ← synthesizeMVar proofGoal.mvarId!
      { config := { proof := .synthetic } }
    if result.proof.isSome then throwError "synthetic Result retained a proof"
    unless ← output.mvarId!.isAssigned do throwError "synthetic commit did not assign output"
    unless ← proofGoal.mvarId!.isAssigned do throwError "synthetic commit did not close goal"
    let some assignedProof ← getExprMVarAssignment? proofGoal.mvarId!
      | throwError "synthetic commit assignment could not be retrieved"
    if assignedProof.hasExprMVar then
      throwError "synthetic commit left an expression metavariable in the caller proof"

run_meta recognizedFixture ``addFixture fun goal => do
  let (_, state) ← ((do
    discard <| lookupM goal
    discard <| lookupM goal).run {}).run {}
  unless state.statistics.discrTreeLookups == 1 && state.statistics.candidateCacheHits == 1 do
    throwError "candidate lookup cache did not eliminate the repeated DiscrTree lookup"

run_meta recognizedFixture ``addFixture fun goal => do
  let key ← instantiateMVars goal.abstractedTarget
  let initial : State := { inProgress := ({} : ExprSet).insert key }
  let (_, state) ← ((do
    try
      discard <| synthesize goal
      throwError "expected cycle rejection"
    catch _ => pure ()).run {}).run initial
  unless state.inProgress.contains key do
    throwError "cycle rejection incorrectly removed its caller's in-progress marker"

run_meta recognizedFixture ``addFixture fun goal => do
  let key ← instantiateMVars goal.abstractedTarget
  let cacheKey ← instantiateMVars goal.abstractedTarget
  let initial : State := { candidateCache := ({} : ExprMap (Array Name)).insert cacheKey #[] }
  let (first, firstState) ← ((synthesizeAttempt goal).run {}).run initial
  unless first matches .failure do throwError "expected unsupported goal to fail"
  unless firstState.failureCache.contains key do
    throwError "stable candidate exhaustion was not inserted into the failure cache"
  let (second, secondState) ← ((synthesizeAttempt goal).run {}).run firstState
  unless second matches .failure do throwError "expected cached failure"
  unless secondState.statistics.failureCacheHits == firstState.statistics.failureCacheHits + 1 do
    throwError "repeated stable failure did not hit the failure cache"

run_meta recognizedFixture ``projectionCacheFixture fun goal => do
  let descriptor ← flattenContext goal.x
  let analysis ← ((analyzeDependencies descriptor goal.y).run {}).run' {}
  let tangent ← mkAppM ``Prod.snd #[goal.xdx]
  let alternateTangent ← mkAppM ``Prod.mk
    #[← mkAppM ``Prod.snd #[tangent], ← mkAppM ``Prod.fst #[tangent]]
  let alternateXdx ← mkAppM ``Prod.mk #[goal.x, alternateTangent]
  let (first, _) ← ((buildProjectionPlan goal.𝕜 goal.xdx descriptor analysis.dependencies).run {}).run {}
  let x ← mkAppM ``Prod.fst #[goal.xdx]
  let key : ProjectionKey :=
    { 𝕜 := goal.𝕜, x, xdx := goal.xdx, context := descriptor.expression,
      dependencies := analysis.dependencies }
  let initial : State := { projectionCache := ({} : Std.HashMap ProjectionKey ProjectionPlan).insert key first }
  let (second, _) ← ((buildProjectionPlan goal.𝕜 alternateXdx descriptor analysis.dependencies).run {}).run initial
  if ← isDefEq first.projectedXdx second.projectedXdx then
    throwError "projection plans for distinct concrete xdx values were unsafely reused"

end NumLean.Tactic.FwdDeriv.CoreTest
