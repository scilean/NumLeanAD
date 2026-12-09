/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Site.Lift

/-!
# Kernel sites end to end

Functions written once, generic in the scalar, with `Tensor.ofFnK`: `autodiff` differentiates them as they are.
The derivative of a site is a launch of the derivative of its kernel (`NumLeanADKernel/Site/Lift.lean`); a site
that the kernel rules do not cover is differentiated as its specification `Tensor.ofFn`.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD

namespace NumLeanADKernel.Site.Example

variable {R Rs : Type} [RealModelOps R Rs]

/-! ### Two tensors read at the own index -/

/-- `a x² + y`, entry by entry, by one launch. -/
def quad {n : Nat} (a : R) (x y : R^[n]) : R^[n] := Tensor.ofFnK fun i => a * x[i] * x[i] + y[i]

autodiff quad in x y

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.quad.fwdDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R → R^[n] → R^[n] → R^[n] × R^[n] → R^[n] × R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} a x y p' =>
  have y₂ := p'.1;
  have y₂_1 := p'.2;
  have y₁ := x;
  have y₁_1 := y;
  have y := quad.jitOfFn_1.launch.arg_b0b1.fwdDeriv a y₁ y₁_1 y₂ y₂_1;
  y
-/
#guard_msgs in
#print quad.fwdDeriv

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.quad.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R → R^[n] → R^[n] → R^[n] × (R^[n] → R^[n] × R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} a x y =>
  have y₁ := x;
  have y₁_1 := y;
  have x := quad.jitOfFn_1.launch.arg_b0b1.revDeriv a y₁ y₁_1;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have x := dF dy;
    have db0 := x.1;
    have db1 := x.2;
    (db0, db1))
-/
#guard_msgs in
#print quad.revDeriv

-- value and tangent at `a = 1`, `x = (1, 2, 3)`, `y = 100`, `dx = 2`, `dy = 0`: `x² + 100` and `2 x dx`
/-- info: ([101.000000,104.000000,109.000000], [4.000000,8.000000,12.000000]) -/
#guard_msgs in
#eval quad.fwdDeriv (1 : Float64) (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3])
  (⊞ _ => (100 : Float) : Float64^[3]) ((⊞ _ => (2 : Float) : Float64^[3]), 0)

-- the pullback at the cotangent `w = (10, 20, 30)`: `2 a x w` and `w`
/-- info: ([20.000000,80.000000,180.000000], [10.000000,20.000000,30.000000]) -/
#guard_msgs in
#eval (quad.revDeriv (1 : Float64) (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3])
  (⊞ _ => (100 : Float) : Float64^[3])).2 (⊞ i => (10 * (i.val.toFloat + 1) : Float))

/-! ### A scalar that the kernel takes as a parameter -/

/-- `a x`, entry by entry. -/
def scale {n : Nat} (a : R) (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => a * x[i]

autodiff scale in a x

-- the pullback at `a = 2`, `x = (1, 2, 3)`, `w = 1`: `∑ xᵢ wᵢ = 6` and `a w`
/-- info: (6.000000, [2.000000,2.000000,2.000000]) -/
#guard_msgs in
#eval (scale.revDeriv (2 : Float64) (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3])).2 (⊞ _ => (1 : Float))

/-! ### A site inside a function -/

/-- `∑ᵢ xᵢ³ yᵢ`: a launch, then a dot product. -/
def cubic {n : Nat} (x y : R^[n]) : R := (Tensor.ofFnK fun i => x[i] * x[i] * y[i] : R^[n]).dot x

autodiff cubic in x

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.cubic.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] → R × (R → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} x y =>
  let x_1 := cubic.jitOfFn_1.launch.arg_b0.revDeriv x y;
  let w := x_1.1;
  let dF := x_1.2;
  let y₁ := w.dot x;
  (y₁, fun dy =>
    let dz := dy • w;
    let dy := dy • x;
    let db0 := dF dy;
    let dv := dz + db0;
    dv)
-/
#guard_msgs in
#print cubic.revDeriv

-- value and gradient at `x = (1, 2, 3)`, `y = 1`: `36` and `3 x²`
/-- info: (36.000000, [3.000000,12.000000,27.000000]) -/
#guard_msgs in
#eval
  let r := cubic.revDeriv (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3]) (⊞ _ => (1 : Float))
  (r.1, r.2 1)

/-! ### A site that the reverse rules do not cover -/

/-- `x²` over a matrix: the kernel reads `x` at the row-major position of the pair, which is the index of the work
item but is not written as it, so the reverse rules of the own index refuse it. Forward mode is the launch of
the derivative kernel; reverse mode is the derivative of the specification. -/
def sq2 {n m : Nat} (x : R^[n, m]) : R^[n, m] := Tensor.ofFnK fun ij => x[ij] * x[ij]

autodiff sq2 in x

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.sq2.fwdDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n m : ℕ} → R^[n, m] → R^[n, m] → R^[n, m] × R^[n, m] :=
fun {R Rs} [RealModelOps R Rs] {n m} x p' =>
  have y₁ := x.reindex ⋯;
  have y₂ := p'.reindex ⋯;
  have y := sq2.jitOfFn_1.launch.arg_b0.fwdDeriv (↑m) y₁ y₂;
  have x := y.1;
  have dx := y.2;
  have y₁ := x.reindex ⋯;
  have y₂ := dx.reindex ⋯;
  (y₁, y₂)
-/
#guard_msgs in
#print sq2.fwdDeriv

/--
info: ([2.000000,4.000000]
[6.000000,8.000000], [2.000000,4.000000]
[6.000000,8.000000])
-/
#guard_msgs in
#eval
  let x : Float64^[2, 2] := ⊞ ij => (ij.1.val.toFloat * 2 + ij.2.val.toFloat + 1 : Float)
  ((sq2.fwdDeriv x (⊞ _ => (1 : Float))).2, (sq2.revDeriv x).2 (⊞ _ => (1 : Float)))

end NumLeanADKernel.Site.Example
