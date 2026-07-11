import NumLeanAD.Tactic.FwdDeriv.Decl

namespace NumLean.Tactic.FwdDeriv.Test

open Lean Meta

axiom fixture (x dx : ℝ) (ydy : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) ydy

run_meta do
  let fixtureInfo ← getConstInfo ``fixture
  let (xs, _, fixtureTarget) ← forallMetaTelescope fixtureInfo.type
  let zeroInst ← synthInstance (mkApp (← mkConstWithFreshMVarLevels ``Zero) (mkConst ``Real))
  let zero ← mkAppOptM ``Zero.zero #[some (mkConst ``Real), some zeroInst]
  xs[0]!.mvarId!.assign zero
  xs[1]!.mvarId!.assign zero
  let callerOutput ← mkFreshExprSyntheticOpaqueMVar (← inferType xs[2]!)
  let target := mkAppN fixtureTarget.getAppFn (fixtureTarget.getAppArgs.set! 18 callerOutput)
  let callerProof ← mkFreshExprSyntheticOpaqueMVar target
  let decl ← recognize callerProof.mvarId!
  let targetArgs := target.getAppArgs

  unless ← isDefEq decl.goal.𝕜 (mkConst ``Real) do
    throwError "recognition extracted the wrong scalar field"
  unless ← isDefEq decl.goal.f targetArgs[14]! do
    throwError "recognition extracted the wrong function"
  unless ← isDefEq decl.goal.x xs[0]! do
    throwError "recognition extracted the wrong symbolic input"
  unless ← isDefEq decl.goal.y xs[0]! do
    throwError "recognition extracted the wrong symbolic output"
  unless ← isDefEq decl.goal.xdx targetArgs[17]! do
    throwError "recognition extracted the wrong dual input"
  unless decl.output == callerOutput do
    throwError "recognition extracted the wrong generated output"
  unless ← isDefEq (mkApp decl.goal.abstractedTarget decl.output) target do
    throwError "output abstraction did not reconstruct the caller target"

  let .mvar outputMVarId := decl.output
    | throwError "fixture output is not a metavariable"
  let candidate ← decl.goal.mkFreshCandidate
  if ← outputMVarId.isAssigned then
    throwError "fresh candidate creation assigned the caller output"
  let .mvar candidateMVarId := candidate.ydy
    | throwError "candidate output is not a metavariable"
  if candidateMVarId == outputMVarId then
    throwError "candidate reused the caller output metavariable"
  unless ← isDefEq (← inferType candidate.target) (mkSort .zero) do
    throwError "candidate target is not a proposition"

  let invalidRejected ← try
    decl.commit { ydy := decl.goal.xdx, proof := some (mkConst ``True.intro) }
    pure false
  catch _ => pure true
  unless invalidRejected do
    throwError "commit accepted an invalid result proof"
  if ← outputMVarId.isAssigned then
    throwError "failed commit assigned the caller output"
  if ← callerProof.mvarId!.isAssigned then
    throwError "failed commit assigned the caller proof"

  let output ← closeExprLevelMVars (← instantiateMVars decl.goal.xdx)
  let proof ← mkAppM ``fixture #[xs[0]!, xs[1]!, output]
  let proof ← closeExprLevelMVars (← instantiateMVars proof)
  if output.hasExprMVar || output.hasLevelMVar then
    throwError "fixture output remains open:{indentExpr output}"
  if proof.hasExprMVar || proof.hasLevelMVar then
    throwError "fixture proof remains open:{indentExpr proof}"
  decl.commit { ydy := output, proof := some proof }
  unless ← outputMVarId.isAssigned do
    throwError "commit did not assign the caller output"
  unless ← callerProof.mvarId!.isAssigned do
    throwError "commit did not assign the caller proof"

run_meta do
  let nonFwd ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
  let rejected ← try
    discard <| recognize nonFwd.mvarId!
    pure false
  catch _ => pure true
  unless rejected do
    throwError "recognition accepted a non-HasFwdDeriv goal"

  let malformedHead ← mkConstWithFreshMVarLevels ``NumLean.HasFwdDeriv
  let malformed ← mkFreshExprSyntheticOpaqueMVar malformedHead
  let rejected ← try
    discard <| recognize malformed.mvarId!
    pure false
  catch _ => pure true
  unless rejected do
    throwError "recognition accepted an under-applied HasFwdDeriv target"

end NumLean.Tactic.FwdDeriv.Test
