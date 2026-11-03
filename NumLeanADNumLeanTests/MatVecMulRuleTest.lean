module

import NumLeanADNumLean

/-!
# The `matVecMul` rules through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfRCOps R` the engine applies
`Tensor.matVecMul.arg_a0a1.*` to `fun x => A *ᵥ x` (the matrix constant), `fun A => A *ᵥ x` (the
vector constant) and `fun w => w.1 *ᵥ w.2` (both); the outputs are pinned through the simproc
forms. The pullback of a constant argument is a dead `let` and is dropped.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal rclikeOfRCOps)
open scoped NumLean
open NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n m : ℕ}
  (A : R^[n, m]) (x : R^[m])

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun x : R^[m] => A *ᵥ x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[m] => A *ᵥ x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[m] => A *ᵥ x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun A : R^[n, m] => A *ᵥ x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n, m] × R^[m] => w.1 *ᵥ w.2) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasFwdFDeriv R (fun w : R^[n, m] × R^[m] => w.1 *ᵥ w.2) f' := ⟨_, by data_synth⟩

/-- The pullback of `x ↦ A *ᵥ x` is `dy ↦ dy *ᵥ A` (`vecMatMul`). -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R^[m] => A *ᵥ x)) =
    (letI := rclikeOfRCOps R; fun x => (A *ᵥ x, fun dy => dy *ᵥ A)) := by
  simp only [revFDeriv_simproc]

/-- The forward derivative of `x ↦ A *ᵥ x` (the constant's `0` tangent stays). -/
example : (letI := rclikeOfRCOps R; fwdFDeriv R (fun x : R^[m] => A *ᵥ x)) =
    (letI := rclikeOfRCOps R; fun x dx => (A *ᵥ x, A *ᵥ dx + (0 : R^[n, m]) *ᵥ x)) := by
  simp only [fwdFDeriv_simproc]

/-- The pullback of `A ↦ A *ᵥ x` is the outer product `dy ↦ dy ⊗ x`. -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun A : R^[n, m] => A *ᵥ x)) =
    (letI := rclikeOfRCOps R;
      fun A => (A *ᵥ x, fun dy => Tensor.ofFn fun ij : Fin n × Fin m => dy[ij.1] * x[ij.2])) := by
  simp only [revFDeriv_simproc]

/-- Both arguments (the projections' pullbacks update the zero of the pair). -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun w : R^[n, m] × R^[m] => w.1 *ᵥ w.2)) =
    (letI := rclikeOfRCOps R;
      fun w => (w.1 *ᵥ w.2, fun dy =>
        ((0 : R^[n, m] × R^[m]).1 + Tensor.ofFn fun ij : Fin n × Fin m => dy[ij.1] * w.2[ij.2],
         (0 : R^[n, m] × R^[m]).2 + dy *ᵥ w.1))) := by
  simp only [revFDeriv_simproc]
