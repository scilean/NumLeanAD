/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `matVecMul` rules through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R` the engine applies
`Tensor.matVecMul.arg_a0a1.*` to `fun x => A *ᵥ x` (the matrix constant), `fun A => A *ᵥ x` (the
vector constant) and `fun w => w.1 *ᵥ w.2` (both); the outputs are pinned through the simproc
forms. The pullback of a constant argument is a dead `let` and is dropped.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open scoped NumLean
open NumLeanAD NumLeanADNumLeanTests

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n m : ℕ}
  (A : R^[n, m]) (x : R^[m])

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[m] => A *ᵥ x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[m] => A *ᵥ x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[m] => A *ᵥ x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun A : R^[n, m] => A *ᵥ x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n, m] × R^[m] => w.1 *ᵥ w.2) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun w : R^[n, m] × R^[m] => w.1 *ᵥ w.2) f' := ⟨_, by data_synth⟩

/-- The pullback of `x ↦ A *ᵥ x` is `dy ↦ dy *ᵥ A` (`vecMatMul`). -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[m] => A *ᵥ x)) =
    (letI := rclikeOfOps R; fun x => (A *ᵥ x, fun dy => dy *ᵥ A)) := by
  simp only [revFDeriv_simproc]

/-- The forward derivative of `x ↦ A *ᵥ x` (the constant's `0` tangent is removed: `matMul_zero_left`, …). -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[m] => A *ᵥ x)) =
    (letI := rclikeOfOps R; fun x dx => (A *ᵥ x, A *ᵥ dx)) := by
  simp only [fwdFDeriv_simproc]

/-- The pullback of `A ↦ A *ᵥ x` is the outer product `dy ↦ dy ⊗ x`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun A : R^[n, m] => A *ᵥ x)) =
    (letI := rclikeOfOps R;
      fun A => (A *ᵥ x, fun dy => Tensor.ofFn fun ij : Fin n × Fin m => dy[ij.1] * x[ij.2])) := by
  simp only [revFDeriv_simproc]

/-- Both arguments (the projections' pullbacks land on the components of the zero pair, which the
tier removes). -/
example : (letI := rclikeOfOps R; revFDeriv R (fun w : R^[n, m] × R^[m] => w.1 *ᵥ w.2)) =
    (letI := rclikeOfOps R;
      fun w => (w.1 *ᵥ w.2, fun dy =>
        (Tensor.ofFn fun ij : Fin n × Fin m => dy[ij.1] * w.2[ij.2], dy *ᵥ w.1))) := by
  simp only [revFDeriv_simproc]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): both arguments: the projections' pullbacks land on the components of the
-- zero pair, which the tier removes.
/--
info: fun w =>
  let y₁ := w.1;
  let y₁_1 := w.2;
  let y₁_2 := y₁ *ᵥ y₁_1;
  (y₁_2, fun dy =>
    let dx := dy *ᵥ y₁;
    let dA := ⊞ ij => dy[ij.1] * y₁_1[ij.2];
    (dA, dx))
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n, m] × R^[m] => w.1 *ᵥ w.2) f' := ⟨_, by data_synth_trace⟩
