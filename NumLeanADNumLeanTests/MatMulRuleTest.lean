module

import NumLeanADNumLean
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `matMul` rules through the engine

`Tensor.matMul.arg_a0a1.*` on `fun B => A *ᵥ B`, `fun A => A *ᵥ B` and `fun w => w.1 *ᵥ w.2`,
pinned through the simproc forms (as `MatVecMulRuleTest`). The transposes in the pullbacks are
`ofFn` copies.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open scoped NumLean
open NumLeanAD NumLeanADNumLeanTests

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n m k : ℕ}
  (A : R^[n, m]) (B : R^[m, k])

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun B : R^[m, k] => A *ᵥ B) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun B : R^[m, k] => A *ᵥ B) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun B : R^[m, k] => A *ᵥ B) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun A : R^[n, m] => A *ᵥ B) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n, m] × R^[m, k] => w.1 *ᵥ w.2) f' := ⟨_, by data_synth⟩

/-- The pullback of `B ↦ A *ᵥ B` is `dC ↦ Aᵀ *ᵥ dC`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun B : R^[m, k] => A *ᵥ B)) =
    (letI := rclikeOfOps R;
      fun B => (A *ᵥ B,
        fun dC => (Tensor.ofFn fun ji : Fin m × Fin n => A[ji.2, ji.1]) *ᵥ dC)) := by
  simp only [revFDeriv_simproc]

/-- The forward derivative of `B ↦ A *ᵥ B` (the constant's `0` tangent stays). -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun B : R^[m, k] => A *ᵥ B)) =
    (letI := rclikeOfOps R; fun B dB => (A *ᵥ B, A *ᵥ dB + (0 : R^[n, m]) *ᵥ B)) := by
  simp only [fwdFDeriv_simproc]

/-- The pullback of `A ↦ A *ᵥ B` is `dC ↦ dC *ᵥ Bᵀ`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun A : R^[n, m] => A *ᵥ B)) =
    (letI := rclikeOfOps R;
      fun A => (A *ᵥ B,
        fun dC => dC *ᵥ (Tensor.ofFn fun lj : Fin k × Fin m => B[lj.2, lj.1]))) := by
  simp only [revFDeriv_simproc]

/-- Both arguments. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun w : R^[n, m] × R^[m, k] => w.1 *ᵥ w.2)) =
    (letI := rclikeOfOps R;
      fun w => (w.1 *ᵥ w.2, fun dC =>
        ((0 : R^[n, m] × R^[m, k]).1 +
           dC *ᵥ (Tensor.ofFn fun lj : Fin k × Fin m => w.2[lj.2, lj.1]),
         (0 : R^[n, m] × R^[m, k]).2 +
           (Tensor.ofFn fun ji : Fin m × Fin n => w.1[ji.2, ji.1]) *ᵥ dC))) := by
  simp only [revFDeriv_simproc]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): both arguments: the projections' pullbacks update the zero of the pair.
/--
info: fun w =>
  let y₁ := w.1;
  let y₁_1 := w.2;
  let y₁_2 := y₁ *ᵥ y₁_1;
  (y₁_2, fun dy =>
    let dB := (⊞ ji => y₁[(ji.2, ji.1)]) *ᵥ dy;
    let dA := dy *ᵥ ⊞ lj => y₁_1[(lj.2, lj.1)];
    let dx' := 0.1;
    let dy' := 0.2;
    let dw₂ := dy' + dB;
    let dw₁ := dx' + dA;
    (dw₁, dw₂))
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n, m] × R^[m, k] => w.1 *ᵥ w.2) f' := ⟨_, by data_synth_trace⟩
