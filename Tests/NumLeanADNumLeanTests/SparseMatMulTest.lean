/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# A sparse matrix times a dense one, end to end at `Float64`

The engine's forward derivative of `B ↦ A *ᵥ (B ⊙ B)` (a sparse `A`, `CsrMatrix`), synthesized under
the lawful assumptions and freed of them, run at `Float64` against the exact tangent
`A *ᵥ (2 B ⊙ dB)` and against central finite differences.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64 CsrMatrix SparseMatrix)
open NumLeanAD NumLeanADNumLeanTests
open scoped NumLean

set_option linter.unusedVariables false in
/-- The tangent of `B ↦ A *ᵥ (B ⊙ B)` at `B` in the direction `dB`. -/
def tangentSparseSq {R Rs : Type} [RealModelOps R Rs] {n m l : ℕ} (A : CsrMatrix R (Fin n) (Fin m))
    (B dB : R^[m, l]) : R^[n, l] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (fwdFDeriv R (fun B : R^[m, l] => A *ᵥ (Tensor.ofFn fun jk => B[jk] * B[jk] : R^[m, l])) B dB).2
  rewrite_by simp only [fwdFDeriv_simproc]

/-- The extracted program. -/
example {R Rs : Type} [RealModelOps R Rs] {n m l : ℕ} (A : CsrMatrix R (Fin n) (Fin m))
    (B dB : R^[m, l]) :
    tangentSparseSq A B dB = A *ᵥ (Tensor.ofFn fun jk => B[jk] * dB[jk] + B[jk] * dB[jk] : R^[m, l]) :=
  rfl

/-! ## At `Float64` -/

/-- A `3 × 4` matrix with five stored entries. -/
def A34 : CsrMatrix Float64 (Fin 3) (Fin 4) :=
  SparseMatrix.ofDense (⊞[1.0, 0.0, -2.0, 0.0, 0.0, 0.5, 0.0, 0.0, 3.0, 0.0, 0.0, -1.0].reshape h(3, 4))

def B42 : Float64^[4, 2] := ⊞[0.5, -1.0, 2.0, 1.5, -0.5, 1.0, 0.25, -2.0].reshape h(4, 2)
def dB42 : Float64^[4, 2] := ⊞[1.0, 0.0, -1.0, 2.0, 0.5, 0.5, -0.25, 1.0].reshape h(4, 2)

/-- `A *ᵥ (B ⊙ B)`. -/
def sparseSq (B : Float64^[4, 2]) : Float64^[3, 2] := A34 *ᵥ (Tensor.ofFn fun jk => B[jk] * B[jk] : Float64^[4, 2])

/-- The central difference of `sq` at `B` in the direction `dB`. -/
def fdTangent (B dB : Float64^[4, 2]) (h : Float64) : Float64^[3, 2] :=
  let d := sparseSq (Tensor.ofFn fun jk => B[jk] + h * dB[jk]) - sparseSq (Tensor.ofFn fun jk => B[jk] - h * dB[jk])
  Tensor.ofFn fun il => d[il] / (2 * h)

/-- The exact tangent `A *ᵥ (2 B ⊙ dB)`. -/
def exactTangent (B dB : Float64^[4, 2]) : Float64^[3, 2] :=
  A34 *ᵥ (Tensor.ofFn fun jk => 2 * B[jk] * dB[jk] : Float64^[4, 2])

/-- info: 5 -/
#guard_msgs in
#eval A34.nnz

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (tangentSparseSq A34 B42 dB42) (exactTangent B42 dB42) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (tangentSparseSq A34 B42 dB42) (fdTangent B42 dB42 1e-6) ≤ 1e-6
