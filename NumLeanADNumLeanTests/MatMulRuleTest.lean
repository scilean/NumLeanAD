module

import NumLeanADNumLean

/-!
# The `matMul` rules through the engine

`Tensor.matMul.arg_a0a1.*` on `fun B => A *ᵥ B`, `fun A => A *ᵥ B` and `fun w => w.1 *ᵥ w.2`,
pinned through the simproc forms (as `MatVecMulRuleTest`). The transposes in the pullbacks are
`ofFn` copies.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal rclikeOfRCOps)
open scoped NumLean
open NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n m k : ℕ}
  (A : R^[n, m]) (B : R^[m, k])

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun B : R^[m, k] => A *ᵥ B) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDerivUpdate R (fun B : R^[m, k] => A *ᵥ B) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasFwdFDeriv R (fun B : R^[m, k] => A *ᵥ B) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun A : R^[n, m] => A *ᵥ B) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n, m] × R^[m, k] => w.1 *ᵥ w.2) f' := ⟨_, by data_synth⟩

/-- The pullback of `B ↦ A *ᵥ B` is `dC ↦ Aᵀ *ᵥ dC`. -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun B : R^[m, k] => A *ᵥ B)) =
    (letI := rclikeOfRCOps R;
      fun B => (A *ᵥ B, fun dC => (Tensor.ofFn fun ji : Fin m × Fin n => A[ji.2, ji.1]) *ᵥ dC)) := by
  simp only [revFDeriv_simproc]

/-- The forward derivative of `B ↦ A *ᵥ B` (the constant's `0` tangent stays). -/
example : (letI := rclikeOfRCOps R; fwdFDeriv R (fun B : R^[m, k] => A *ᵥ B)) =
    (letI := rclikeOfRCOps R; fun B dB => (A *ᵥ B, A *ᵥ dB + (0 : R^[n, m]) *ᵥ B)) := by
  simp only [fwdFDeriv_simproc]

/-- The pullback of `A ↦ A *ᵥ B` is `dC ↦ dC *ᵥ Bᵀ`. -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun A : R^[n, m] => A *ᵥ B)) =
    (letI := rclikeOfRCOps R;
      fun A => (A *ᵥ B, fun dC => dC *ᵥ (Tensor.ofFn fun lj : Fin k × Fin m => B[lj.2, lj.1]))) := by
  simp only [revFDeriv_simproc]

/-- Both arguments. -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun w : R^[n, m] × R^[m, k] => w.1 *ᵥ w.2)) =
    (letI := rclikeOfRCOps R;
      fun w => (w.1 *ᵥ w.2, fun dC =>
        ((0 : R^[n, m] × R^[m, k]).1 + dC *ᵥ (Tensor.ofFn fun lj : Fin k × Fin m => w.2[lj.2, lj.1]),
         (0 : R^[n, m] × R^[m, k]).2 +
           (Tensor.ofFn fun ji : Fin m × Fin n => w.1[ji.2, ji.1]) *ᵥ dC))) := by
  simp only [revFDeriv_simproc]
