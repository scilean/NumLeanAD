/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `matMul` end to end at `Float64`

The engine's pullbacks of `B ↦ ⟪(A *ᵥ B) *ᵥ v, y⟫` and `A ↦ ⟪(A *ᵥ B) *ᵥ v, y⟫` (`matMul`, then
`matVecMul`, then `dot`), synthesized under the lawful assumptions and freed of them, run at
`Float64` against central finite differences.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64)
open scoped NumLean
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of `B ↦ ⟪(A *ᵥ B) *ᵥ v, y⟫` at `B`, applied to `dr`. -/
def pullbackMatMulRight {R Rs : Type} [RealModelOps R Rs] {n m k : ℕ} (A : R^[n, m]) (v : R^[k])
    (y : R^[n]) (B : R^[m, k]) (dr : R) : R^[m, k] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun B => ((A *ᵥ B) *ᵥ v).dot y) B).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: `Aᵀ *ᵥ ((dr • y) ⊗ v)`. -/
example {R Rs : Type} [RealModelOps R Rs] {n m k : ℕ} (A : R^[n, m]) (v : R^[k]) (y : R^[n])
    (B : R^[m, k]) (dr : R) :
    pullbackMatMulRight A v y B dr =
      (Tensor.ofFn fun ji : Fin m × Fin n => A[ji.2, ji.1]) *ᵥ
        (Tensor.ofFn fun ik : Fin n × Fin k => (dr • y)[ik.1] * v[ik.2]) :=
  rfl

set_option linter.unusedVariables false in
/-- The pullback of `A ↦ ⟪(A *ᵥ B) *ᵥ v, y⟫` at `A`, applied to `dr`. -/
def pullbackMatMulLeft {R Rs : Type} [RealModelOps R Rs] {n m k : ℕ} (B : R^[m, k]) (v : R^[k])
    (y : R^[n]) (A : R^[n, m]) (dr : R) : R^[n, m] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun A => ((A *ᵥ B) *ᵥ v).dot y) A).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: `((dr • y) ⊗ v) *ᵥ Bᵀ`. -/
example {R Rs : Type} [RealModelOps R Rs] {n m k : ℕ} (B : R^[m, k]) (v : R^[k]) (y : R^[n])
    (A : R^[n, m]) (dr : R) :
    pullbackMatMulLeft B v y A dr =
      (Tensor.ofFn fun ik : Fin n × Fin k => (dr • y)[ik.1] * v[ik.2]) *ᵥ
        (Tensor.ofFn fun lj : Fin k × Fin m => B[lj.2, lj.1]) :=
  rfl

theorem pullbackMatMulRight_spec {R Rs : Type} [RealModelOps R Rs] [ToReal R]
    [LawfulRealModelOps R] {n m k : ℕ} (A : R^[n, m]) (v : R^[k]) (y : R^[n]) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun B : R^[m, k] => ((A *ᵥ B) *ᵥ v).dot y)
      (fun B => (((A *ᵥ B) *ᵥ v).dot y, fun dr => pullbackMatMulRight A v y B dr)) := by
  data_synth

theorem pullbackMatMulLeft_spec {R Rs : Type} [RealModelOps R Rs] [ToReal R]
    [LawfulRealModelOps R] {n m k : ℕ} (B : R^[m, k]) (v : R^[k]) (y : R^[n]) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun A : R^[n, m] => ((A *ᵥ B) *ᵥ v).dot y)
      (fun A => (((A *ᵥ B) *ᵥ v).dot y, fun dr => pullbackMatMulLeft B v y A dr)) := by
  data_synth

/-! ## At `Float64` -/

def A23 : Float64^[2, 3] := ⊞ (ij : Fin 2 × Fin 3) => (ij.1.val * 3 + ij.2.val + 1 : Float64) / 2
def B32 : Float64^[3, 2] := ⊞ (ij : Fin 3 × Fin 2) => (ij.1.val * 2 + ij.2.val : Float64) - 2.5
def v2 : Float64^[2] := ⊞[1.0, -0.5]
def y2 : Float64^[2] := ⊞[0.5, 2.0]

/-- `⟪(A *ᵥ B) *ᵥ v, y⟫`. -/
def objective (A : Float64^[2, 3]) (B : Float64^[3, 2]) (v y : Float64^[2]) : Float64 :=
  ((A *ᵥ B) *ᵥ v).dot y

/-- info: [4.250000,-2.125000]
[5.500000,-2.750000]
[6.750000,-3.375000] -/
#guard_msgs in
#eval pullbackMatMulRight A23 v2 y2 B32 1

/-- info: [-0.875000,-0.375000,0.125000]
[-3.500000,-1.500000,0.500000] -/
#guard_msgs in
#eval pullbackMatMulLeft B32 v2 y2 A23 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackMatMulRight A23 v2 y2 B32 1)
  (fdGrad (fun B => objective A23 B v2 y2) B32 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackMatMulLeft B32 v2 y2 A23 1)
  (fdGrad (fun A => objective A B32 v2 y2) A23 1e-6) ≤ 1e-6
