/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `batchMatMul` rules through the engine

`Tensor.batchMatMul.arg_a0a1.*` on `fun B => batchMatMul A B`, `fun A => batchMatMul A B` and
`fun w => batchMatMul w.1 w.2`, pinned through the simproc forms (as `MatMulRuleTest`); the
vectorized forward rule on `fun A => batchMatMul A B`. The transposes of the slices in the pullbacks
are `ofFn` copies.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open scoped NumLean
open NumLeanAD NumLeanADNumLeanTests

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {b n m k : ℕ}
  (A : R^[b, n, m]) (B : R^[b, m, k])

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun B : R^[b, m, k] => Tensor.batchMatMul A B) f' :=
  ⟨_, by data_synth⟩

/-- The pullback of `B ↦ batchMatMul A B` is `dC ↦ batchMatMul Aᵀ dC`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun B : R^[b, m, k] => Tensor.batchMatMul A B)) =
    (letI := rclikeOfOps R;
      fun B => (Tensor.batchMatMul A B, fun dC =>
        Tensor.batchMatMul (Tensor.ofFn fun sji : Fin b × Fin m × Fin n => A[sji.1, sji.2.2, sji.2.1])
          dC)) := by
  simp only [revFDeriv_simproc]

/-- The pullback of `A ↦ batchMatMul A B` is `dC ↦ batchMatMul dC Bᵀ`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun A : R^[b, n, m] => Tensor.batchMatMul A B)) =
    (letI := rclikeOfOps R;
      fun A => (Tensor.batchMatMul A B, fun dC =>
        Tensor.batchMatMul dC
          (Tensor.ofFn fun slj : Fin b × Fin k × Fin m => B[slj.1, slj.2.2, slj.2.1]))) := by
  simp only [revFDeriv_simproc]

/-- The forward derivative of `A ↦ batchMatMul A B` (the constant's `0` tangent removed by
`batchMatMul_zero_right`). -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun A : R^[b, n, m] => Tensor.batchMatMul A B)) =
    (letI := rclikeOfOps R; fun A dA => (Tensor.batchMatMul A B, Tensor.batchMatMul dA B)) := by
  simp only [fwdFDeriv_simproc]

/-- Both arguments. -/
example : (letI := rclikeOfOps R;
      revFDeriv R (fun w : R^[b, n, m] × R^[b, m, k] => Tensor.batchMatMul w.1 w.2)) =
    (letI := rclikeOfOps R;
      fun w => (Tensor.batchMatMul w.1 w.2, fun dC =>
        (Tensor.batchMatMul dC
          (Tensor.ofFn fun slj : Fin b × Fin k × Fin m => w.2[slj.1, slj.2.2, slj.2.1]),
         Tensor.batchMatMul
          (Tensor.ofFn fun sji : Fin b × Fin m × Fin n => w.1[sji.1, sji.2.2, sji.2.1]) dC))) := by
  simp only [revFDeriv_simproc]

-- The vectorized forward rule: one batched product per tangent of the batch.
example {M : Type} {nM : ℕ} [NumLean.IndexType M nM] :
    letI := rclikeOfOps R
    ∃ f', HasVecFwdFDeriv R M (XI := Tensor R ((Fin b × Fin n × Fin m) × M))
      (fun A : R^[b, n, m] => Tensor.batchMatMul A B) f' := ⟨_, by data_synth⟩

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`).
/--
info: fun w =>
  let y₁ := w.1;
  let y₁_1 := w.2;
  let y₁_2 := y₁.batchMatMul y₁_1;
  (y₁_2, fun dy =>
    let dB := (⊞ sji => y₁[(sji.1, sji.2.2, sji.2.1)]).batchMatMul dy;
    let dA := dy.batchMatMul ⊞ slj => y₁_1[(slj.1, slj.2.2, slj.2.1)];
    (dA, dB))
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun w : R^[b, n, m] × R^[b, m, k] => Tensor.batchMatMul w.1 w.2) f' :=
  ⟨_, by data_synth_trace⟩
