/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `batchMatMul` end to end at `Float64`

The engine's pullbacks of `B ↦ ⟪batchMatMul A B, Y⟫` and `A ↦ ⟪batchMatMul A B, Y⟫`, synthesized
under the lawful assumptions and freed of them, run at `Float64` against central finite
differences.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64)
open scoped NumLean
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of `B ↦ ⟪batchMatMul A B, Y⟫` at `B`, applied to `dr`. -/
def pullbackBatchMatMulRight {R Rs : Type} [RealModelOps R Rs] {b n m k : ℕ} (A : R^[b, n, m])
    (Y : R^[b, n, k]) (B : R^[b, m, k]) (dr : R) : R^[b, m, k] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun B => (Tensor.batchMatMul A B).dot Y) B).2 dr
  rewrite_by simp only [revFDeriv_simproc]

set_option linter.unusedVariables false in
/-- The pullback of `A ↦ ⟪batchMatMul A B, Y⟫` at `A`, applied to `dr`. -/
def pullbackBatchMatMulLeft {R Rs : Type} [RealModelOps R Rs] {b n m k : ℕ} (B : R^[b, m, k])
    (Y : R^[b, n, k]) (A : R^[b, n, m]) (dr : R) : R^[b, n, m] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun A => (Tensor.batchMatMul A B).dot Y) A).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: `Aᵀ` per slice times `dr • Y`. -/
example {R Rs : Type} [RealModelOps R Rs] {b n m k : ℕ} (A : R^[b, n, m]) (Y : R^[b, n, k])
    (B : R^[b, m, k]) (dr : R) :
    pullbackBatchMatMulRight A Y B dr =
      Tensor.batchMatMul (Tensor.ofFn fun sji : Fin b × Fin m × Fin n => A[sji.1, sji.2.2, sji.2.1])
        (dr • Y) :=
  rfl

/-! ## At `Float64` -/

def A223 : Float64^[2, 2, 3] :=
  ⊞ (sij : Fin 2 × Fin 2 × Fin 3) => (sij.1.val * 6 + sij.2.1.val * 3 + sij.2.2.val + 1 : Float64) / 4
def B232 : Float64^[2, 3, 2] :=
  ⊞ (sij : Fin 2 × Fin 3 × Fin 2) => (sij.1.val * 6 + sij.2.1.val * 2 + sij.2.2.val : Float64) / 3 - 1.5
def Y222 : Float64^[2, 2, 2] := ⊞ (sij : Fin 2 × Fin 2 × Fin 2) =>
  (if (sij.1.val + sij.2.1.val + sij.2.2.val) % 2 = 0 then 1.0 else -0.5 : Float64)

/-- `⟪batchMatMul A B, Y⟫`. -/
def objective (A : Float64^[2, 2, 3]) (B : Float64^[2, 3, 2]) : Float64 :=
  (Tensor.batchMatMul A B).dot Y222

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackBatchMatMulRight A223 Y222 B232 1)
  (fdGrad (fun B => objective A223 B) B232 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackBatchMatMulLeft B232 Y222 A223 1)
  (fdGrad (fun A => objective A B232) A223 1e-6) ≤ 1e-6
