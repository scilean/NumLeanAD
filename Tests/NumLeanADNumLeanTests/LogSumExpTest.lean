module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `sumExp` and `logSumExp` end to end at `Float64`

The engine's pullbacks of `x ↦ x.sumExp` and `x ↦ x.logSumExp`, synthesized under the lawful
assumptions and freed of them, run at `Float64` against the exact gradients (`exp x`,
`softmax x`) and against central finite differences.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps Float64 TensorKernelOps LawfulTensorKernelOps)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of `sumExp` at `x`, applied to `dr`. -/
def pullbackSumExp {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] {n : ℕ} (x : R^[n]) (dr : R) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] [LawfulTensorKernelOps Rs R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => x.sumExp) x).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: `dr • exp x`. -/
example {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] {n : ℕ} (x : R^[n]) (dr : R) :
    pullbackSumExp x dr = dr • Tensor.ofFn fun i => ROps.exp x[i] := rfl

set_option linter.unusedVariables false in
/-- The pullback of `logSumExp` at `x`, applied to `dr`. -/
def pullbackLogSumExp {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] {n : ℕ} (x : R^[n + 1]) (dr : R) :
    R^[n + 1] :=
  assuming [ToReal R] [LawfulRealModelOps R] [LawfulTensorKernelOps Rs R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => x.logSumExp) x).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: `dr • softmax x`. -/
example {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] {n : ℕ} (x : R^[n + 1]) (dr : R) :
    pullbackLogSumExp x dr = dr • x.softmax := rfl

theorem pullbackSumExp_spec {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] [ToReal R] [LawfulRealModelOps R] [LawfulTensorKernelOps Rs R]
    {n : ℕ} :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R^[n] => x.sumExp)
      (fun x => (x.sumExp, fun dr => pullbackSumExp x dr)) := by
  data_synth

theorem pullbackLogSumExp_spec {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] [ToReal R]
    [LawfulRealModelOps R] [LawfulTensorKernelOps Rs R] {n : ℕ} :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R^[n + 1] => x.logSumExp)
      (fun x => (x.logSumExp, fun dr => pullbackLogSumExp x dr)) := by
  data_synth

/-! ## At `Float64` -/

def x3 : Float64^[2 + 1] := ⊞[0.5, -1.0, 2.0]

/-- info: [1.648721,0.367879,7.389056] -/
#guard_msgs in
#eval pullbackSumExp x3 1

/-- info: [0.175290,0.039113,0.785597] -/
#guard_msgs in
#eval pullbackLogSumExp x3 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackLogSumExp x3 1) x3.softmax ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackSumExp x3 1) (fdGrad (fun x => x.sumExp) x3 1e-6) ≤ 1e-5

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackLogSumExp x3 1) (fdGrad (fun x => x.logSumExp) x3 1e-6) ≤ 1e-6
