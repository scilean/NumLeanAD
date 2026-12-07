/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Fwd.CommandExample
import NumLeanADKernel.Rev.Shift

/-!
# `kernel_rev` end to end: the own-index access pattern

`kernel_rev foo in x` for a launch whose program reads `x` at the work item's own index: the reverse derivative
`foo.revDeriv` (the value and the pullback), its rules, and NumLeanAD's engine and `autodiff` on functions that
call the launch. The derivative of such a launch is diagonal, so it is its own adjoint: the pullback at `w` is
**one launch of the derivative program with `w` in the place of the tangent input**.

* `axpyV`: `a x + y` in `x`; the gradient of `⟪a (x + x) + y, x⟫` through `autodiff`, at `Float64`;
* `axpyAll`: the same launch in the scalar `a` and both tensors (the pullback of a scalar is a dot product);
* `rsqrtV`: `x / sqrt(x x + eps)`, under the condition `0 < eps`; the gradient of the sum of squares against
  the exact derivative;
* `stencilLoss`: a nonlinear stencil as shifts (`Rev/Shift.lean`) and an own-index kernel, its gradient;
* `sqV`: the program of a per-element kernel, one work item per group, whose index is `gid`;
* a program that reads `x` at another index is refused.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel

namespace NumLeanADKernel.RevExample

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] {n : Nat}

/-- `a x + y` by a launch of `axpy` in groups of 64. -/
def axpyV (a : R) (x y : R^[n]) : R^[n] :=
  (axpy 64).run (a, (n : Int), ()) (↑x, ↑y, ()) [(n + 63) / 64] 0 (axpy_independent 64 _ _ _ n)

kernel_rev axpyV in x

-- the pullback of `x ↦ 2 x + y` at the cotangent `(10, 20, 30)`
/-- info: [20.000000,40.000000,60.000000] -/
#guard_msgs in
#eval (axpyV.revDeriv (2 : Float64) (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3]) (⊞ _ => (100 : Float))).2
  (⊞ i => (10 * (i.val.toFloat + 1) : Float))

section Engine

variable [ToReal R] [LawfulRealModelOps R]

-- the engine on a function that calls the launch
/--
info: fun x =>
  let y₁ := x + x;
  let x_1 := axpyV.revDeriv a y₁ y;
  let w := x_1.1;
  let dF := x_1.2;
  let y₁ := w.dot x;
  (y₁, fun dy =>
    let dz := dy • w;
    let dy := dy • x;
    let dx := dF dy;
    let dx_1 := dz + dx;
    let dx := dx_1 + dx;
    dx)
-/
#guard_msgs in
example (a : R) (y : R^[n]) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => (axpyV a (x + x) y).dot x) f' := ⟨_, by data_synth_trace⟩

end Engine

/-- `⟪a (x + x) + y, x⟫`. -/
def energyV (a : R) (x y : R^[n]) : R := (axpyV a (x + x) y).dot x

autodiff energyV in x (rules := rev)

-- at `x = (1, 2, 3)`, `a = 2`, `y = 100`: the gradient of `Σ (4 xᵢ + 100) xᵢ` is `8 xᵢ + 100`
/-- info: [108.000000,116.000000,124.000000] -/
#guard_msgs in
#eval (energyV.revDeriv (2 : Float64) (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3]) (⊞ _ => (100 : Float))).2 1

/-! ### Several arguments: a scalar parameter and two tensors -/

/-- `a x + y`, to be differentiated in all three. -/
def axpyAll (a : R) (x y : R^[n]) : R^[n] :=
  (axpy 64).run (a, (n : Int), ()) (↑x, ↑y, ()) [(n + 63) / 64] 0 (axpy_independent 64 _ _ _ n)

kernel_rev axpyAll in a x y

-- the pullback at `w = (10, 20, 30)`, with `a = 2`, `x = (1, 2, 3)`: `(⟪x, w⟫, a w, w)`
/-- info: (140.000000, ([20.000000,40.000000,60.000000], [10.000000,20.000000,30.000000])) -/
#guard_msgs in
#eval (axpyAll.revDeriv (2 : Float64) (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3]) (⊞ _ => (100 : Float))).2
  (⊞ i => (10 * (i.val.toFloat + 1) : Float))

/-- `⟪a x + x, x⟫ = (a + 1) ‖x‖²`: the launch with the same tensor in two arguments. -/
def quad (a : R) (x : R^[n]) : R := (axpyAll a x x).dot x

autodiff quad in a x (rules := rev)

-- at `a = 2`, `x = (1, 2, 3)`: the gradient is `(‖x‖², 2 (a + 1) x) = (14, (6, 12, 18))`
/-- info: (14.000000, [6.000000,12.000000,18.000000]) -/
#guard_msgs in
#eval (quad.revDeriv (2 : Float64) (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3])).2 1

/-! ### Under a condition on the inputs -/

/-- `x / sqrt(x x + eps)`, entry by entry, by one launch. -/
def rsqrtV (eps : R) (x : R^[n]) : R^[n] :=
  (rsqrt 64).run (eps, (n : Int), ()) (↑x, ()) [(n + 63) / 64] 0 (CommandExample.rsqrt_independent 64 _ _ _ n)

kernel_rev rsqrtV in x (assuming := (heps : 0 < eps)) (smooth := rsqrt_smooth 64 eps _ _ _ heps _ _)

-- the pullback at the cotangent of all ones is the derivative itself, `eps / (x x + eps)^(3/2)`
/-- info: [0.707107,0.178885,0.028534,0.008886] -/
#guard_msgs in
#eval (rsqrtV.revDeriv (0.25 : Float64) (⊞ i => (#[0.5, -1.0, 2.0, 3.0].getD i.val 0 : Float) : Float64^[4])).2
  (⊞ _ => (1 : Float))

/-! ### A nonlinear stencil: the access pattern as a launch of its own

`zᵢ = xᵢ² + xᵢ₋₁ xᵢ₊₁` reads `x` at three indices. It is written as two shifts (`shiftT`, a linear launch whose
transpose is the opposite shift) followed by a kernel that reads its three inputs at its own index. The engine
composes: the reverse derivative accumulates the cotangent of `x` from three pullbacks, each a launch with one
writer per entry. No scatter, no race, a fixed order of additions. -/

/-- `z[i] := c[i] c[i] + l[i] r[i]`: three inputs, each read at the work item's own index. -/
def stencilKer (k : Nat) : Kernel := kernel% (n : int) [xl, xc, xr] -> [z] items k =>
  if gid * ↑(k) + lid < n then
    z[gid * ↑(k) + lid] :=
      xc[gid * ↑(k) + lid] * xc[gid * ↑(k) + lid] + xl[gid * ↑(k) + lid] * xr[gid * ↑(k) + lid]

derive_steps stencilKer
map_independent stencilKer

/-- The pointwise part of the stencil, one launch. -/
def stencilV (l c r : R^[n]) : R^[n] :=
  (stencilKer 64).run ((n : Int), ()) (↑l, ↑c, ↑r, ()) [(n + 63) / 64] 0 (stencilKer_independent 64 _ _ _ n)

kernel_rev stencilV in l c r

/-- `zᵢ = xᵢ² + xᵢ₋₁ xᵢ₊₁` (zero beyond the ends), then `⟪z, y⟫`. -/
def stencilLoss (x y : R^[n]) : R := (stencilV (shiftT (-1) x) x (shiftT 1 x)).dot y

autodiff stencilLoss in x (rules := rev)

-- at `x = (1, 2, 3, 4)`, `y = 1`: `z = (1, 7, 17, 16)`, the loss is `41`, and its gradient
-- `2 xⱼ yⱼ + yⱼ₊₁ xⱼ₊₂ + yⱼ₋₁ xⱼ₋₂` is `(5, 8, 7, 10)`
/-- info: (41.000000, [5.000000,8.000000,7.000000,10.000000]) -/
#guard_msgs in
#eval
  let r := stencilLoss.revDeriv (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[4]) (⊞ _ => (1 : Float))
  (r.1, r.2 1)

/-! ### One work item per group: `gid` is the index of the work item -/

/-- `x²`, entry by entry, as a per-element kernel: its program has one work item per group and reads and stores
at `gid`. -/
def sqE : ElemKernel .real := kernel% [x] =>
  return x[gid] * x[gid]

/-- A launch of the program of `sqE`. -/
def sqV (x : R^[n]) : R^[n] :=
  sqE.toKernel.run () (↑x, ()) [n] 0 (ElemKernel.Lemmas.independent_toKernel sqE _ _ _ _)

kernel_rev sqV in x

-- the pullback of `x ↦ x²` at `x = (1, 2, 3)` and the cotangent `(10, 20, 30)`: `2 x w`
/-- info: [20.000000,80.000000,180.000000] -/
#guard_msgs in
#eval (sqV.revDeriv (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3])).2 (⊞ i => (10 * (i.val.toFloat + 1) : Float))

/-! ### What is refused -/

/-- `z[i] := x[i + 1]` at the index `i = gid * l + lid` of the work item: the program reads `x` at another index
than its own. -/
def shiftK (l : Nat) : Kernel := kernel% (n : int) [x] -> [z] items l =>
  if gid * ↑(l) + lid < n then
    z[gid * ↑(l) + lid] := x[gid * ↑(l) + lid + 1]

derive_steps shiftK
map_independent shiftK

/-- A launch of `shiftK`. -/
def shiftV (x : R^[n]) : R^[n] :=
  (shiftK 64).run ((n : Int), ()) (↑x, ()) [(n + 63) / 64] 0 (shiftK_independent 64 _ _ _ n)

/--
error: kernel_rev: the program of shiftV does not read its named tensors at the index of the work item only (`gid * l + lid`; `gid` when a group has one work item), or it does not store at it, or it has shared arrays (`Kernel.localAt` of its derivative program). Reverse mode of a work-group program covers the own-index access pattern; a kernel that reads other entries (a stencil, a gather through a table) is written as an access pattern and a local function (`PatternKernel`), and differentiated by `kernel_rev foo in x (computes := h)`
-/
#guard_msgs in
kernel_rev shiftV in x

end NumLeanADKernel.RevExample
