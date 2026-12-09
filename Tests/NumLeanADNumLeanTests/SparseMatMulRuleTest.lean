/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The rules of a sparse matrix times a dense one through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R` the engine applies
`SparseMatrix.matMul.arg_B.HasFwdFDeriv_rule` to `B ↦ A *ᵥ B` and through a nonlinear argument,
and `…HasVecFwdFDeriv_rule` in vectorized forward mode; the outputs are pinned through the simproc
forms (`Rules/NumLean/SparseMatMul.lean`).
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal CsrMatrix)
open NumLeanAD NumLeanADNumLeanTests
open scoped NumLean

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n m l : ℕ}
  (A : CsrMatrix R (Fin n) (Fin m))

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun B : R^[m, l] => A *ᵥ B) f' := ⟨_, by data_synth⟩

/-- The forward output for `B ↦ A *ᵥ B`: the tangent `A *ᵥ dB`. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun B : R^[m, l] => A *ᵥ B)) =
    (letI := rclikeOfOps R; fun B dB => (A *ᵥ B, A *ᵥ dB)) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc]

/-- Through an entrywise square: `A *ᵥ (B ⊙ B)` has the tangent `A *ᵥ (B ⊙ dB + B ⊙ dB)`. -/
example : (letI := rclikeOfOps R;
      fwdFDeriv R (fun B : R^[m, l] => A *ᵥ (Tensor.ofFn fun jk => B[jk] * B[jk] : R^[m, l]))) =
    (letI := rclikeOfOps R; fun B dB =>
      (A *ᵥ (Tensor.ofFn fun jk => B[jk] * B[jk] : R^[m, l]),
        A *ᵥ (Tensor.ofFn fun jk => B[jk] * dB[jk] + B[jk] * dB[jk] : R^[m, l]))) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc]

/-- Vectorized forward mode at a batch over `M`: `A *ᵥ` each tangent, assembled by `ofCols`. -/
example {M : Type} {nM : ℕ} [NumLean.IndexType M nM] : letI := rclikeOfOps R
    ∃ f', HasVecFwdFDeriv R M (XI := Tensor R ((Fin m × Fin l) × M)) (fun B : R^[m, l] => A *ᵥ B) f' :=
  ⟨_, by data_synth⟩
