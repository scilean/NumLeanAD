module

import NumLeanADNumLean
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `vecMatMul` rules through the engine

`Tensor.vecMatMul.arg_a0a1.*` on `fun x => x *ᵥ A`, `fun A => x *ᵥ A` and `fun w => w.1 *ᵥ w.2`,
pinned through the simproc forms (as `MatVecMulRuleTest`).
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open scoped NumLean
open NumLeanAD NumLeanADNumLeanTests

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n m : ℕ}
  (x : R^[n]) (A : R^[n, m])

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x *ᵥ A) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => x *ᵥ A) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => x *ᵥ A) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun A : R^[n, m] => x *ᵥ A) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n] × R^[n, m] => w.1 *ᵥ w.2) f' := ⟨_, by data_synth⟩

/-- The pullback of `x ↦ x *ᵥ A` is `dy ↦ A *ᵥ dy` (`matVecMul`). -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => x *ᵥ A)) =
    (letI := rclikeOfOps R; fun x => (x *ᵥ A, fun dy => A *ᵥ dy)) := by
  simp only [revFDeriv_simproc]

/-- The forward derivative of `x ↦ x *ᵥ A` (the constant's `0` tangent stays). -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => x *ᵥ A)) =
    (letI := rclikeOfOps R; fun x dx => (x *ᵥ A, x *ᵥ (0 : R^[n, m]) + dx *ᵥ A)) := by
  simp only [fwdFDeriv_simproc]

/-- The pullback of `A ↦ x *ᵥ A` is the outer product `dy ↦ x ⊗ dy`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun A : R^[n, m] => x *ᵥ A)) =
    (letI := rclikeOfOps R;
      fun A => (x *ᵥ A, fun dy => Tensor.ofFn fun ij : Fin n × Fin m => x[ij.1] * dy[ij.2])) := by
  simp only [revFDeriv_simproc]

/-- Both arguments. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun w : R^[n] × R^[n, m] => w.1 *ᵥ w.2)) =
    (letI := rclikeOfOps R;
      fun w => (w.1 *ᵥ w.2, fun dy =>
        ((0 : R^[n] × R^[n, m]).1 + w.2 *ᵥ dy,
         (0 : R^[n] × R^[n, m]).2 +
           Tensor.ofFn fun ij : Fin n × Fin m => w.1[ij.1] * dy[ij.2]))) := by
  simp only [revFDeriv_simproc]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): both arguments: the projections' pullbacks update the zero of the pair.
/--
info: fun w =>
  let y₁ := w.1;
  let y₁_1 := w.2;
  let y₁_2 := y₁ *ᵥ y₁_1;
  (y₁_2, fun dy =>
    let dA := ⊞ ij => y₁[ij.1] * dy[ij.2];
    let dx := y₁_1 *ᵥ dy;
    let dx' := 0.1;
    let dy' := 0.2;
    let dw₂ := dy' + dA;
    let dw₁ := dx' + dx;
    (dw₁, dw₂))
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n] × R^[n, m] => w.1 *ᵥ w.2) f' := ⟨_, by data_synth_trace⟩
