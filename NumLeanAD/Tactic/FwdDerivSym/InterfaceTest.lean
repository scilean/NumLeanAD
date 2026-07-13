import NumLeanAD.Tactic.FwdDerivSym
import NumLeanAD.Tactic.FwdDeriv

namespace NumLean.Tactic.FwdDerivSym.InterfaceTest

open Lean Meta Elab Command

variable (x dx : ℝ)

example : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) ?_ := by
    fwd_deriv_sym (profile := false) (maxDepth := 4) (maxSteps := 20)
  trivial

-- Independent invocations do not retain assignments or caches.
example : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) ?_ := by fwd_deriv_sym
  have : HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) ?_ := by fwd_deriv_sym
  trivial

-- The independent implementation coexists with the legacy tactic in one module.
example : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) ?_ := by fwd_deriv_sym
  have : HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) ?_ := by fwd_deriv
  trivial

/-- error: fwd_deriv_sym: legacy option 'proof' is not supported; this interface always builds and checks a full proof and accepts profile, maxDepth, maxSteps, and debug/benchmark-only debugProjectionLeafMemo/debugCoarseCaptureGuard
---
error: Tactic `assumption` failed

case refine_1
x dx : ℝ
⊢ ℝ × ℝ -/
#guard_msgs in
example : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) ?_ := by
    fwd_deriv_sym (proof := synthetic)
  trivial

/-- error: Structure `Config` does not have a field named `bogus` -/
#guard_msgs in
example : True := by
  have : HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) ?_ := by
    fwd_deriv_sym (bogus := true)
  trivial

elab "#check_fwd_deriv_sym_failure " depth:num steps:num type:term : command =>
  runTermElabM fun _ => do
    let target ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let goal ← mkFreshExprSyntheticOpaqueMVar target
    try
      let _ ← runDiagnostic goal.mvarId! {
        maxDepth := depth.getNat
        maxSteps := steps.getNat }
      throwError "bounded interface check unexpectedly succeeded"
    catch ex =>
      let message ← ex.toMessageData.toString
      let expectedPrimary := if steps.getNat == 0 then
        "primary reason: step limit reached" else "primary reason: depth limit reached"
      unless message.contains "primary reason:" && message.contains "attempted rules:" &&
          message.contains expectedPrimary &&
          message.contains s!"limits: maxDepth={depth.getNat}, maxSteps={steps.getNat}" do
        throw ex

#check_fwd_deriv_sym_failure 0 20
  HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) _

#check_fwd_deriv_sym_failure 4 0
  HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) _

elab "#check_fwd_deriv_sym_no_profile_work " type:term : command =>
  runTermElabM fun _ => do
    let run (profile : Bool) := do
      let saved ← saveState
      try
        let target ← Term.elabType type
        Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
        let outputId := target.getAppArgs[18]!.mvarId!
        let goal ← mkFreshExprSyntheticOpaqueMVar target
        let stats ← synthesizeAndCommit goal.mvarId! { profile }
        let some output ← getExprMVarAssignment? outputId
          | throwError "tactic did not assign its output"
        let rendered := (← ppExpr output).pretty
        saved.restore
        pure (rendered, stats)
      catch ex =>
        saved.restore
        throw ex
    let (plainOutput, plain) ← run false
    let (profiledOutput, profiled) ← run true
    unless plainOutput == profiledOutput do
      throwError "profile setting changed the synthesized output"
    unless plain.recipeFingerprint == 0 && plain.selectedRecipeDag?.isNone &&
        plain.proofDagTraversals == 0 && plain.proofDagNodes == 0 &&
        plain.proofRepeatedEdges == 0 && plain.candidateSummariesAggregated == 0 &&
        plain.rejectionCountsAggregated == 0 && plain.recipeFingerprintsComputed == 0 &&
        plain.searchNs == 0 && plain.realizationNs == 0 && plain.commitNs == 0 do
      throwError "profile=false performed or retained optional profile work: {repr plain}"
    unless profiled.recipeFingerprint != 0 && profiled.selectedRecipeDag?.isSome &&
        profiled.proofDagTraversals == 1 && profiled.proofDagNodes > 0 &&
        profiled.candidateSummariesAggregated > 0 && profiled.recipeFingerprintsComputed == 1 do
      throwError "profile=true omitted expected profile work: {repr profiled}"

#check_fwd_deriv_sym_no_profile_work
  HasFwdDeriv ℝ (fun z : ℝ => (z + z) * (z + z)) x ((x + x) * (x + x)) (x, dx) _

end NumLean.Tactic.FwdDerivSym.InterfaceTest
