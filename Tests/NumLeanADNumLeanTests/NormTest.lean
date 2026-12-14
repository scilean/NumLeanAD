/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `‖x‖₂²` and `‖x‖₂` end to end at `Float64`

The engine's derivatives of `x ↦ ‖A *ᵥ x - b‖₂²` and `x ↦ ‖A *ᵥ x - b‖₂`, synthesized under the lawful
assumptions and freed of them by `assuming`, run at `Float64` against central finite differences. The
derivative of the norm is stated under `A *ᵥ x ≠ b` for every `x`, the side condition of its rule.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64)
open NumLeanAD NumLeanADNumLeanTests
open scoped NumLean

section
variable {R Rs : Type} [RealModelOps R Rs] {m n : ℕ}

/-- The gradient of `x ↦ ‖A *ᵥ x - b‖₂²`. -/
def gradSq (A : R^[m, n]) (b : R^[m]) (x : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => ‖A *ᵥ x - b‖₂²) x).2 1
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The gradient of `x ↦ ‖A *ᵥ x - b‖₂`. -/
def gradNorm (A : R^[m, n]) (b : R^[m]) (x : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R)
      (h : ∀ x : R^[n], A *ᵥ x - b ≠ 0) in
    (revFDeriv R (fun x => ‖A *ᵥ x - b‖₂) x).2 1
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The directional derivative of `x ↦ ‖A *ᵥ x - b‖₂²`. -/
def tanSq (A : R^[m, n]) (b : R^[m]) (x dx : R^[n]) : R × R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    fwdFDeriv R (fun x => ‖A *ᵥ x - b‖₂²) x dx
  rewrite_by simp only [fwdFDeriv_simproc, ops_simp]

/-- The directional derivative of `x ↦ ‖A *ᵥ x - b‖₂`. -/
def tanNorm (A : R^[m, n]) (b : R^[m]) (x dx : R^[n]) : R × R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R)
      (h : ∀ x : R^[n], A *ᵥ x - b ≠ 0) in
    fwdFDeriv R (fun x => ‖A *ᵥ x - b‖₂) x dx
  rewrite_by simp only [fwdFDeriv_simproc, ops_simp]

/-- The gradient of `(x, t) ↦ ‖(x, t)‖₂² + ‖t - c‖₂`: the norm of a product, and the norm of the scalar. -/
def gradPair (c : R) (p : R^[n] × R) : R^[n] × R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) (h : ∀ p : R^[n] × R, p.2 - c ≠ 0) in
    (revFDeriv R (fun p : R^[n] × R => ‖p‖₂² + ‖p.2 - c‖₂) p).2 1
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The derivatives of `x ↦ ‖x - b‖₂²` in the directions of the columns of `dX`. -/
def batchSq {k : ℕ} (b x : R^[n]) (dX : R^[n, k]) : R × R^[k] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    vecFwdFDeriv R (Fin k) (fun x => ‖x - b‖₂²) x dX
  rewrite_by simp -zeta only [vecFwdFDeriv_simproc]

/-- The derivatives of `x ↦ ‖x - b‖₂` in the directions of the columns of `dX`. -/
def batchNorm {k : ℕ} (b x : R^[n]) (dX : R^[n, k]) : R × R^[k] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R)
      (h : ∀ x : R^[n], x - b ≠ 0) in
    vecFwdFDeriv R (Fin k) (fun x => ‖x - b‖₂) x dX
  rewrite_by simp -zeta only [vecFwdFDeriv_simproc]

end

/-! ## At `Float64` -/

def A : Float64^[3, 2] := Tensor.ofFn fun ij =>
  (⊞[1.0, 2.0, -0.5, 3.0, 0.25, -1.0] : Float64^[6])[(⟨2 * ij.1.val + ij.2.val, by omega⟩ : Fin 6)]
def b : Float64^[3] := ⊞[1.0, -2.0, 0.5]
def x : Float64^[2] := ⊞[0.5, -1.5]
def dx : Float64^[2] := ⊞[-0.75, 2.0]

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradSq A b x) (fdGrad (fun x => ‖A *ᵥ x - b‖₂²) x 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradNorm A b x) (fdGrad (fun x => ‖A *ᵥ x - b‖₂) x 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval NumLean.ROps.abs ((tanSq A b x dx).2 - (gradSq A b x).dot dx) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval NumLean.ROps.abs ((tanNorm A b x dx).2 - (gradNorm A b x).dot dx) ≤ 1e-12

def c : Float64^[2] := ⊞[2.0, 0.25]

/-- The identity batch: column `m` the basis vector `m`. -/
def eye2 : Float64^[2, 2] := Tensor.ofFn fun ij => if ij.1 = ij.2 then 1 else 0

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (batchSq c x eye2).2 (fdGrad (fun x => ‖x - c‖₂²) x 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (batchNorm c x eye2).2 (fdGrad (fun x => ‖x - c‖₂) x 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradPair 0.75 (x, 2.0)).1 (fdGrad (fun x => ‖(x, (2.0 : Float64))‖₂²) x 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval NumLean.ROps.abs ((gradPair 0.75 (x, 2.0)).2
  - fdDeriv (fun t => ‖(x, t)‖₂² + ‖t - 0.75‖₂) 2.0 1e-6) ≤ 1e-6
