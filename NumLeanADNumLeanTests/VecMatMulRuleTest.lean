module

import NumLeanADNumLean

/-!
# The `vecMatMul` rules through the engine

`Tensor.vecMatMul.arg_a0a1.*` on `fun x => x *ᵥ A`, `fun A => x *ᵥ A` and `fun w => w.1 *ᵥ w.2`,
pinned through the simproc forms (as `MatVecMulRuleTest`).
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal rclikeOfRCOps)
open scoped NumLean
open NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n m : ℕ}
  (x : R^[n]) (A : R^[n, m])

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x *ᵥ A) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => x *ᵥ A) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => x *ᵥ A) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun A : R^[n, m] => x *ᵥ A) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n] × R^[n, m] => w.1 *ᵥ w.2) f' := ⟨_, by data_synth⟩

/-- The pullback of `x ↦ x *ᵥ A` is `dy ↦ A *ᵥ dy` (`matVecMul`). -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R^[n] => x *ᵥ A)) =
    (letI := rclikeOfRCOps R; fun x => (x *ᵥ A, fun dy => A *ᵥ dy)) := by
  simp only [revFDeriv_simproc]

/-- The forward derivative of `x ↦ x *ᵥ A` (the constant's `0` tangent stays). -/
example : (letI := rclikeOfRCOps R; fwdFDeriv R (fun x : R^[n] => x *ᵥ A)) =
    (letI := rclikeOfRCOps R; fun x dx => (x *ᵥ A, x *ᵥ (0 : R^[n, m]) + dx *ᵥ A)) := by
  simp only [fwdFDeriv_simproc]

/-- The pullback of `A ↦ x *ᵥ A` is the outer product `dy ↦ x ⊗ dy`. -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun A : R^[n, m] => x *ᵥ A)) =
    (letI := rclikeOfRCOps R;
      fun A => (x *ᵥ A, fun dy => Tensor.ofFn fun ij : Fin n × Fin m => x[ij.1] * dy[ij.2])) := by
  simp only [revFDeriv_simproc]

/-- Both arguments. -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun w : R^[n] × R^[n, m] => w.1 *ᵥ w.2)) =
    (letI := rclikeOfRCOps R;
      fun w => (w.1 *ᵥ w.2, fun dy =>
        ((0 : R^[n] × R^[n, m]).1 + w.2 *ᵥ dy,
         (0 : R^[n] × R^[n, m]).2 + Tensor.ofFn fun ij : Fin n × Fin m => w.1[ij.1] * dy[ij.2]))) := by
  simp only [revFDeriv_simproc]
