/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `sumExp` and `logSumExp` rules through the engine

`Tensor.sumExp.arg_x.*` on `fun x => x.sumExp` and `Tensor.logSumExp.arg_x.*` on
`fun x => x.logSumExp`, pinned through the simproc forms: the gradient of `sumExp` is the
elementwise `exp`, the gradient of `logSumExp` is `softmax`.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps)
open scoped NumLean
open NumLeanAD NumLeanADNumLeanTests

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x.sumExp) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => x.sumExp) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => x.sumExp) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n + 1] => x.logSumExp) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n + 1] => x.logSumExp) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n + 1] => x.logSumExp) f' := ⟨_, by data_synth⟩

/-- The pullback of `sumExp` is `dr ↦ dr • exp x`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => x.sumExp)) =
    (letI := rclikeOfOps R;
      fun x => (x.sumExp, fun dr => dr • Tensor.ofFn fun i => ROps.exp x[i])) := by
  simp only [revFDeriv_simproc]

/-- The forward derivative of `sumExp` is `⟪exp x, dx⟫`. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => x.sumExp)) =
    (letI := rclikeOfOps R;
      fun x dx => (x.sumExp, (Tensor.ofFn fun i => ROps.exp x[i]).dot dx)) := by
  simp only [fwdFDeriv_simproc]

/-- The pullback of `logSumExp` is `dr ↦ dr • softmax x`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n + 1] => x.logSumExp)) =
    (letI := rclikeOfOps R; fun x => (x.logSumExp, fun dr => dr • x.softmax)) := by
  simp only [revFDeriv_simproc]

/-- The forward derivative of `logSumExp` is `⟪softmax x, dx⟫`. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n + 1] => x.logSumExp)) =
    (letI := rclikeOfOps R; fun x dx => (x.logSumExp, x.softmax.dot dx)) := by
  simp only [fwdFDeriv_simproc]

/-- Composed: `logSumExp` of `A *ᵥ x`. -/
example {m : ℕ} (A : R^[n + 1, m]) :
    (letI := rclikeOfOps R; revFDeriv R (fun x : R^[m] => (A *ᵥ x).logSumExp)) =
    (letI := rclikeOfOps R;
      fun x => ((A *ᵥ x).logSumExp, fun dr => (dr • (A *ᵥ x).softmax) *ᵥ A)) := by
  simp only [revFDeriv_simproc]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): `logSumExp` of `A *ᵥ x`: the two pullbacks chained.
/--
info: fun x =>
  let y₁ := A *ᵥ x;
  let y₁_1 := y₁.logSumExp;
  (y₁_1, fun dy =>
    let dy := dy • y₁.softmax;
    let dx := dy *ᵥ A;
    dx)
-/
#guard_msgs in
example {m : ℕ} (A : R^[n + 1, m]) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[m] => (A *ᵥ x).logSumExp) f' := ⟨_, by data_synth_trace⟩
