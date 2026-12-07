/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `vecMatMul` end to end at `Float64`

The engine's pullbacks of `x ↦ ⟪x *ᵥ A, y⟫` and `A ↦ ⟪x *ᵥ A, y⟫`, synthesized under the lawful
assumptions and freed of them, run at `Float64` against the exact values `A *ᵥ y` and `x ⊗ y` and
against central finite differences.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64)
open scoped NumLean
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of `x ↦ ⟪x *ᵥ A, y⟫` at `x`, applied to `dr`. -/
def pullbackVecMatMul {R Rs : Type} [RealModelOps R Rs] {n m : ℕ} (A : R^[n, m]) (y : R^[m])
    (x : R^[n]) (dr : R) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => (x *ᵥ A).dot y) x).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: `A *ᵥ (dr • y)`. -/
example {R Rs : Type} [RealModelOps R Rs] {n m : ℕ} (A : R^[n, m]) (y : R^[m]) (x : R^[n])
    (dr : R) : pullbackVecMatMul A y x dr = A *ᵥ (dr • y) := rfl

set_option linter.unusedVariables false in
/-- The pullback of `A ↦ ⟪x *ᵥ A, y⟫` at `A`, applied to `dr`. -/
def pullbackVecMatMulMat {R Rs : Type} [RealModelOps R Rs] {n m : ℕ} (x : R^[n]) (y : R^[m])
    (A : R^[n, m]) (dr : R) : R^[n, m] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun A => (x *ᵥ A).dot y) A).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: the outer product `x ⊗ (dr • y)`. -/
example {R Rs : Type} [RealModelOps R Rs] {n m : ℕ} (x : R^[n]) (y : R^[m]) (A : R^[n, m])
    (dr : R) :
    pullbackVecMatMulMat x y A dr =
      Tensor.ofFn fun ij : Fin n × Fin m => x[ij.1] * (dr • y)[ij.2] :=
  rfl

theorem pullbackVecMatMul_spec {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]
    {n m : ℕ} (A : R^[n, m]) (y : R^[m]) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R^[n] => (x *ᵥ A).dot y)
      (fun x => ((x *ᵥ A).dot y, fun dr => pullbackVecMatMul A y x dr)) := by
  data_synth

theorem pullbackVecMatMulMat_spec {R Rs : Type} [RealModelOps R Rs] [ToReal R]
    [LawfulRealModelOps R] {n m : ℕ} (x : R^[n]) (y : R^[m]) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun A : R^[n, m] => (x *ᵥ A).dot y)
      (fun A => ((x *ᵥ A).dot y, fun dr => pullbackVecMatMulMat x y A dr)) := by
  data_synth

/-! ## At `Float64` -/

def A23 : Float64^[2, 3] := ⊞ (ij : Fin 2 × Fin 3) => (ij.1.val * 3 + ij.2.val + 1 : Float64) / 2
def x2 : Float64^[2] := ⊞[0.5, -1.0]
def y3 : Float64^[3] := ⊞[1.0, -2.0, 0.5]

/-- `⟪x *ᵥ A, y⟫`. -/
def objective (x : Float64^[2]) (A : Float64^[2, 3]) (y : Float64^[3]) : Float64 := (x *ᵥ A).dot y

/-- info: [-0.750000,-1.500000] -/
#guard_msgs in
#eval pullbackVecMatMul A23 y3 x2 1

/-- info: [0.500000,-1.000000,0.250000]
[-1.000000,2.000000,-0.500000] -/
#guard_msgs in
#eval pullbackVecMatMulMat x2 y3 A23 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackVecMatMul A23 y3 x2 1) (A23 *ᵥ y3) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackVecMatMul A23 y3 x2 1)
  (fdGrad (fun x => objective x A23 y3) x2 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackVecMatMulMat x2 y3 A23 1)
  (fdGrad (fun A => objective x2 A y3) A23 1e-6) ≤ 1e-6
