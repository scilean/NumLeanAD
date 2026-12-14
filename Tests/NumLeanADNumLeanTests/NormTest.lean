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
derivative of the norm is stated under `A *ᵥ x ≠ b` for every `x`, the side condition of its rule. The other norms are of
functions that are nowhere `0` too: `exp`, entrywise or of a scalar, and a line `t • a + b` of small vectors.
-/

open NumLean (Tensor SmallTensor ROps RealModelOps LawfulRealModelOps ToReal Float64)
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

/-- The gradient of `(x, t) ↦ ‖(x, t)‖₂² + ‖exp t‖₂`: the norm of a product, and the norm of the scalar. -/
def gradPair (p : R^[n] × R) : R^[n] × R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R)
      (h : ∀ p : R^[n] × R, ROps.exp p.2 ≠ 0) in
    (revFDeriv R (fun p : R^[n] × R => ‖p‖₂² + ‖ROps.exp p.2‖₂) p).2 1
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The derivatives of `x ↦ ‖x - b‖₂²` in the directions of the columns of `dX`. -/
def batchSq {k : ℕ} (b x : R^[n]) (dX : R^[n, k]) : R × R^[k] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    vecFwdFDeriv R (Fin k) (fun x => ‖x - b‖₂²) x dX
  rewrite_by simp -zeta only [vecFwdFDeriv_simproc]

/-- The derivatives of `x ↦ ‖⊞ i => exp x[i]‖₂` in the directions of the columns of `dX`. -/
def batchNorm {k : ℕ} (x : R^[n]) (dX : R^[n, k]) : R × R^[k] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R)
      (h : ∀ x : R^[n], (Tensor.ofFn fun i : Fin n => ROps.exp x[i] : R^[n]) ≠ 0) in
    vecFwdFDeriv R (Fin k) (fun x => ‖(Tensor.ofFn fun i : Fin n => ROps.exp x[i] : R^[n])‖₂) x dX
  rewrite_by simp -zeta only [vecFwdFDeriv_simproc]

/-! The scalar, and `SmallTensor` vectors along a line `t ↦ t • a + b` that misses the origin. -/

/-- The value and the derivative of `t ↦ ‖exp t‖₂ * ‖t‖₂²`, forward mode. -/
def tanScalar (t dt : R) : R × R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) (h : ∀ t : R, ROps.exp t ≠ 0) in
    fwdFDeriv R (fun t => ‖ROps.exp t‖₂ * ‖t‖₂²) t dt
  rewrite_by simp only [fwdFDeriv_simproc, ops_simp]

/-- The value and the derivatives of `t ↦ ‖exp t‖₂ * ‖t‖₂²` in the directions `dT`, vectorized. -/
def batchScalar {k : ℕ} (t : R) (dT : R^[k]) : R × R^[k] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) (h : ∀ t : R, ROps.exp t ≠ 0) in
    vecFwdFDeriv R (Fin k) (fun t => ‖ROps.exp t‖₂ * ‖t‖₂²) t dT
  rewrite_by simp -zeta only [vecFwdFDeriv_simproc]

/-- The value and the derivative of `t ↦ ‖t • a + b‖₂ + ‖t • b‖₂²` on small vectors, forward mode. -/
def tanSmall (a b : SmallTensor R h(3)) (t dt : R) : R × R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) (h : ∀ t : R, t • a + b ≠ 0) in
    fwdFDeriv R (fun t => ‖t • a + b‖₂ + ‖t • b‖₂²) t dt
  rewrite_by simp only [fwdFDeriv_simproc, ops_simp]

/-- The same derivative, reverse mode. -/
def gradSmall (a b : SmallTensor R h(3)) (t : R) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) (h : ∀ t : R, t • a + b ≠ 0) in
    (revFDeriv R (fun t => ‖t • a + b‖₂ + ‖t • b‖₂²) t).2 1
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-! The norm of the whole space, smoothed at `0`, through `autodiff`: the side condition `∀ x, ‖x‖₂² + 1 ≠ 0` is proved by
its default discharger, with no hypothesis. Its context has the separate lawful classes, not `LawfulRealModelOps R`. -/

set_default_scalar R

/-- `√(‖x‖₂² + 1)`. -/
def smoothNorm (x : R^[n]) : R := ROps.sqrt (‖x‖₂² + 1)

autodiff smoothNorm in x

/-- `1 / (‖A‖₂² + 1)`, of a matrix. -/
def invSq (A : R^[m, n]) : R := 1 / (‖A‖₂² + 1)

autodiff invSq in A

/-- `1 / √(‖x‖₂² + 0.001)`: a decimal, and the smoothed norm as a divisor. -/
def invSmoothNorm (x : R^[n]) : R := 1 / ROps.sqrt (‖x‖₂² + 0.001)

autodiff invSmoothNorm in x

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
#eval maxAbsDiff (batchNorm x eye2).2
  (fdGrad (fun x => ‖(Tensor.ofFn fun i : Fin 2 => ROps.exp x[i] : Float64^[2])‖₂) x 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradPair (x, 2.0)).1 (fdGrad (fun x => ‖(x, (2.0 : Float64))‖₂²) x 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval NumLean.ROps.abs ((gradPair (x, 2.0)).2
  - fdDeriv (fun t => ‖(x, t)‖₂² + ‖ROps.exp t‖₂) 2.0 1e-6) ≤ 1e-6

/-- `t ↦ ‖exp t‖₂ * ‖t‖₂²`, at a negative `t`. -/
def fScalar (t : Float64) : Float64 := ‖ROps.exp t‖₂ * ‖t‖₂²

/-- info: true -/
#guard_msgs in
#eval ROps.abs ((tanScalar (-1.2 : Float64) 1).2 - fdDeriv fScalar (-1.2) 1e-6) ≤ 1e-8

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (batchScalar (-1.2 : Float64) (⊞[1.0, -2.0] : Float64^[2])).2
  (fdDeriv fScalar (-1.2) 1e-6 • (⊞[1.0, -2.0] : Float64^[2])) ≤ 1e-8

def u : SmallTensor Float64 h(3) := SmallTensor.ofFn1 fun i => i.val.toFloat + 0.5
def v : SmallTensor Float64 h(3) := SmallTensor.ofFn1 fun i => 0.3 - 2 * i.val.toFloat
def fSmall (t : Float64) : Float64 := ‖t • u + v‖₂ + ‖t • v‖₂²

/-- info: true -/
#guard_msgs in
#eval ROps.abs ((tanSmall u v 0.7 1).2 - fdDeriv fSmall 0.7 1e-6) ≤ 1e-7

/-- info: true -/
#guard_msgs in
#eval ROps.abs (gradSmall u v 0.7 - fdDeriv fSmall 0.7 1e-6) ≤ 1e-7

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff ((smoothNorm.revDeriv x).2 1) (fdGrad smoothNorm x 1e-6) ≤ 1e-8

/-- info: true -/
#guard_msgs in
#eval ROps.abs ((smoothNorm.fwdDeriv x dx).2 - (fdGrad smoothNorm x 1e-6).dot dx) ≤ 1e-8

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff ((invSq.revDeriv A).2 1) (fdGrad invSq A 1e-6) ≤ 1e-8

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff ((invSmoothNorm.revDeriv x).2 1) (fdGrad invSmoothNorm x 1e-6) ≤ 1e-8
