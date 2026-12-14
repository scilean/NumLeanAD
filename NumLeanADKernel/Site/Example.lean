/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Site.Lift

/-!
# Kernel sites end to end

Functions written once, generic in the scalar, with `Tensor.ofFnK`: `autodiff` differentiates them as they are.
The derivative of a site is a launch of the derivative of its kernel (`NumLeanADKernel/Site/Lift.lean`): of the
derivative program of the own index, or, in reverse mode, of the kernel with its reads as the slots of access
patterns (`NumLeanADKernel/Site/Pattern.lean`). A site that the kernel rules do not cover is differentiated as
its specification `Tensor.ofFn`.

The file sets `autodiff.kernelSites.required`: a site of these examples that is not differentiated as a launch is
an error here, so that a change which sends one of them to its specification is noticed. The last example, which
is about the specification, turns it off.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD

namespace NumLeanADKernel.Site.Example

variable {R Rs : Type} [RealModelOps R Rs]

set_option autodiff.kernelSites.required true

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

/-! ### Reads of the row of the work item: reverse mode through access patterns -/

/-- `a xᵢ₀ yᵢ + xᵢ₁²`: the item `i` reads the row `i` of `x` and the entry `i` of `y`. The launch of the
derivative program of the own index does not cover it (`x` is not read at the index of the work item); the
reads are recognised as access patterns (`Site/Reads.lean`), whose transposes say where the cotangents go. -/
def mix {n : Nat} (a : R) (x : R^[n, 2]) (y : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i => a * x[i, 0] * y[i] + x[i, 1] * x[i, 1]

autodiff mix in x y

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.mix.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R → R^[n, 2] → R^[n] → R^[n] × (R^[n] → R^[n, 2] × R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} a x y =>
  have y₁ := x;
  have y₁ := y₁.reindex ⋯;
  have y₁_1 := y;
  have x := mix.jitOfFn_1.reads_b0b1.revDeriv a y₁ y₁_1;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have x := dF dy;
    have db0 := x.1;
    have db1 := x.2;
    have dx := db0.reindex ⋯;
    (dx, db1))
-/
#guard_msgs in
#print mix.revDeriv

-- the kernel of the site with its reads as slots: the row of `x` (the block pattern), the entry of `y`
/--
info: def NumLeanADKernel.Site.Example.mix.jitOfFn_1.reads_b0b1.kernel : PatternKernel :=
PatternKernel.ofReal [Ty.int, Ty.int, Ty.real] []
  [AccessPattern.block { params := [Ty.int, Ty.int, Ty.real], bufs := [] } 2,
    AccessPattern.identity { params := [Ty.int, Ty.int, Ty.real], bufs := [] }]
  (Body.ret
    (Expr.rbin RBin.add
      (Expr.rbin RBin.mul
        (Expr.rbin RBin.mul (Expr.param Var.here.there.there.there.there) ((Expr.param Var.here).comp (Expr.litInt 0)))
        ((Expr.param Var.here.there).comp (Expr.litInt 0)))
      (Expr.rbin RBin.mul ((Expr.param Var.here).comp (Expr.litInt 1)) ((Expr.param Var.here).comp (Expr.litInt 1)))))
-/
#guard_msgs in
#print mix.jitOfFn_1.reads_b0b1.kernel

-- launch A (one reverse sweep per item, into the slot buffer), then launch B per input
/--
info: def NumLeanADKernel.Site.Example.mix.jitOfFn_1.reads_b0b1.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {n : ℕ} → [inst_1 : KernelOps R] → R → R^[n * 2] → R^[n] → R^[n] × (R^[n] → R^[n * 2] × R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} [KernelOps R] p0 b0 b1 =>
  (mix.jitOfFn_1.reads_b0b1 p0 b0 b1, fun w =>
    let A :=
      mix.jitOfFn_1.reads_b0b1.kernel.slotBufTape mix.jitOfFn_1.reads_b0b1.revTape (↑n, ↑1, p0, ()) ()
        (AnyBuf.ofTensor b0, AnyBuf.ofTensor b1, ()) w (Fin n)
        (mix.jitOfFn_1.reads_b0b1.kernel.tapeK mix.jitOfFn_1.reads_b0b1.revTape).toKernel ⋯;
    (mix.jitOfFn_1.reads_b0b1.kernel.gather (mix.jitOfFn_1.reads_b0b1.kernel.patAt 0)
        (mix.jitOfFn_1.reads_b0b1.kernel.off 0) (↑n, ↑1, p0, ()) () A 0
        (mix.jitOfFn_1.reads_b0b1.kernel.gatherT (mix.jitOfFn_1.reads_b0b1.kernel.patAt 0)
            (mix.jitOfFn_1.reads_b0b1.kernel.off 0)).toKernel
        ⋯,
      mix.jitOfFn_1.reads_b0b1.kernel.gather (mix.jitOfFn_1.reads_b0b1.kernel.patAt 1)
        (mix.jitOfFn_1.reads_b0b1.kernel.off 1) (↑n, ↑1, p0, ()) () A 0
        (mix.jitOfFn_1.reads_b0b1.kernel.gatherT (mix.jitOfFn_1.reads_b0b1.kernel.patAt 1)
            (mix.jitOfFn_1.reads_b0b1.kernel.off 1)).toKernel
        ⋯))
-/
#guard_msgs in
#print mix.jitOfFn_1.reads_b0b1.revDeriv

-- at `a = 2`, `x = ((1, 2), (3, 4), (5, 6))`, `y = (1, 2, 3)`, with the cotangent `(1, 10, 100)`:
-- `∂/∂xᵢ₀ = a yᵢ wᵢ`, `∂/∂xᵢ₁ = 2 xᵢ₁ wᵢ`, `∂/∂yᵢ = a xᵢ₀ wᵢ`
/--
info: ([6.000000,28.000000,66.000000], ([2.000000,4.000000]
[40.000000,80.000000]
[600.000000,1200.000000], [2.000000,60.000000,1000.000000]))
-/
#guard_msgs in
#eval
  let x : Float64^[3, 2] := ⊞ ij => (ij.1.val.toFloat * 2 + ij.2.val.toFloat + 1 : Float)
  let y : Float64^[3] := ⊞ i => (i.val.toFloat + 1 : Float)
  let r := mix.revDeriv (2 : Float) x y
  (r.1, r.2 (⊞ i => (10 : Float) ^ i.val.toFloat))

/-- `yᵢ (xᵢ₀ + xᵢ₁²)`, differentiated in `x` alone: `y` is a buffer of the pattern kernel that is kept. -/
def weighted {n : Nat} (x : R^[n, 2]) (y : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i => y[i] * (x[i, 0] + x[i, 1] * x[i, 1])

autodiff weighted in x (rules := rev)

-- `y` is the first buffer of the kernel of the site (`b0`), `x` the second
/--
info: def NumLeanADKernel.Site.Example.weighted.jitOfFn_1.reads_b1.kernel : PatternKernel :=
PatternKernel.ofReal [Ty.int, Ty.int] [Ty.real]
  [AccessPattern.block { params := [Ty.int, Ty.int], bufs := [Ty.real] } 2]
  (Body.ret
    (Expr.rbin RBin.mul (Expr.load Var.here Expr.gid)
      (Expr.rbin RBin.add ((Expr.param Var.here).comp (Expr.litInt 0))
        (Expr.rbin RBin.mul ((Expr.param Var.here).comp (Expr.litInt 1))
          ((Expr.param Var.here).comp (Expr.litInt 1))))))
-/
#guard_msgs in
#print weighted.jitOfFn_1.reads_b1.kernel

-- `∂/∂xᵢ₀ = yᵢ wᵢ`, `∂/∂xᵢ₁ = 2 yᵢ xᵢ₁ wᵢ`
/--
info: [1.000000,4.000000]
[20.000000,160.000000]
[300.000000,3600.000000]
-/
#guard_msgs in
#eval
  let x : Float64^[3, 2] := ⊞ ij => (ij.1.val.toFloat * 2 + ij.2.val.toFloat + 1 : Float)
  let y : Float64^[3] := ⊞ i => (i.val.toFloat + 1 : Float)
  (weighted.revDeriv x y).2 (⊞ i => (10 : Float) ^ i.val.toFloat)

/-! ### A scalar of the kernel as a differentiated input -/

/-- `a xᵢ₀ + xᵢ₁²`, differentiated in the scalar `a` and in `x`: the scalar is a parameter of the kernel of the
site, and in the pattern kernel an input with one entry that every item reads (`ReadKind.scalar`, the broadcast
pattern). Its cotangent is the sum over the items of the cotangent of its slot. -/
def scaled {n : Nat} (a : R) (x : R^[n, 2]) : R^[n] :=
  Tensor.ofFnK fun i => a * x[i, 0] + x[i, 1] * x[i, 1]

autodiff scaled in a x (rules := rev)

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.scaled.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R → R^[n, 2] → R^[n] × (R^[n] → R × R^[n, 2]) :=
fun {R Rs} [RealModelOps R Rs] {n} a x =>
  have y₁ := a;
  have x₁ := replicate y₁;
  have y₁ := x;
  have y₁ := y₁.reindex ⋯;
  have x := scaled.jitOfFn_1.reads_p0b0.revDeriv x₁ y₁;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have x := dF dy;
    have dp0 := x.1;
    have db0 := x.2;
    have dv₁ := dp0.dot (replicate 1);
    have dy := db0.reindex ⋯;
    (dv₁, dy))
-/
#guard_msgs in
#print scaled.revDeriv

/--
info: def NumLeanADKernel.Site.Example.scaled.jitOfFn_1.reads_p0b0.kernel : PatternKernel :=
PatternKernel.ofReal [Ty.int, Ty.int, Ty.real] []
  [AccessPattern.broadcast { params := [Ty.int, Ty.int, Ty.real], bufs := [] } fun {x} => Expr.param Var.here,
    AccessPattern.block { params := [Ty.int, Ty.int, Ty.real], bufs := [] } 2]
  (Body.ret
    (Expr.rbin RBin.add
      (Expr.rbin RBin.mul ((Expr.param Var.here).comp (Expr.litInt 0))
        ((Expr.param Var.here.there).comp (Expr.litInt 0)))
      (Expr.rbin RBin.mul ((Expr.param Var.here.there).comp (Expr.litInt 1))
        ((Expr.param Var.here.there).comp (Expr.litInt 1)))))
-/
#guard_msgs in
#print scaled.jitOfFn_1.reads_p0b0.kernel

-- at `a = 2`, `x = ((1, 2), (3, 4), (5, 6))`, with the cotangent `(1, 10, 100)`:
-- `∂/∂a = ∑ᵢ xᵢ₀ wᵢ = 531`, `∂/∂xᵢ₀ = a wᵢ`, `∂/∂xᵢ₁ = 2 xᵢ₁ wᵢ`
/--
info: (531.000000, [2.000000,4.000000]
[20.000000,80.000000]
[200.000000,1200.000000])
-/
#guard_msgs in
#eval
  let x : Float64^[3, 2] := ⊞ ij => (ij.1.val.toFloat * 2 + ij.2.val.toFloat + 1 : Float)
  (scaled.revDeriv (2 : Float) x).2 (⊞ i => (10 : Float) ^ i.val.toFloat)

/-! ### A site over a matrix -/

/-- `x²` over a matrix: the kernel reads `x` at the row-major position of the pair, `j + m * i` with `m` a
parameter of the kernel. Forward mode is the launch of the derivative kernel. For reverse mode the read is
recognised as the read at the index of the work item (`Expr.isGid`; that the parameter holds the extent is a
hypothesis of the launch equality, proved at the site), so it is one launch: the reverse sweep of the item,
which writes the cotangent of its own entry. -/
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
info: @[irreducible] def NumLeanADKernel.Site.Example.sq2.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n m : ℕ} → R^[n, m] → R^[n, m] × (R^[n, m] → R^[n, m]) :=
fun {R Rs} [RealModelOps R Rs] {n m} x =>
  have y₁ := x.reindex ⋯;
  have x := sq2.jitOfFn_1.reads_b0.revDeriv y₁;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db0 := dF dy;
    have dx := db0.reindex ⋯;
    dx)
-/
#guard_msgs in
#print sq2.revDeriv

/--
info: def NumLeanADKernel.Site.Example.sq2.jitOfFn_1.reads_b0.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n m : ℕ} → [inst_1 : KernelOps R] → R^[n * m] → R^[n, m] × (R^[n, m] → R^[n * m]) :=
fun {R Rs} [RealModelOps R Rs] {n m} [KernelOps R] b0 =>
  (sq2.jitOfFn_1.reads_b0 b0, fun w =>
    sq2.jitOfFn_1.reads_b0.kernel.pullOne (sq2.jitOfFn_1.reads_b0.kernel.patAt 0) (sq2.jitOfFn_1.reads_b0.kernel.off 0)
      sq2.jitOfFn_1.reads_b0.fwdRules allActive (↑(n * m), ↑m, ↑m, ()) () (AnyBuf.ofTensor b0, ()) w 0 (Fin n × Fin m)
      (sq2.jitOfFn_1.reads_b0.kernel.oneK (sq2.jitOfFn_1.reads_b0.kernel.patAt 0) (sq2.jitOfFn_1.reads_b0.kernel.off 0)
          hp(•, •).size sq2.jitOfFn_1.reads_b0.fwdRules).toKernel
      ⋯)
-/
#guard_msgs in
#print sq2.jitOfFn_1.reads_b0.revDeriv

/--
info: ([2.000000,4.000000]
[6.000000,8.000000], [2.000000,40.000000]
[600.000000,8000.000000])
-/
#guard_msgs in
#eval
  let x : Float64^[2, 2] := ⊞ ij => (ij.1.val.toFloat * 2 + ij.2.val.toFloat + 1 : Float)
  ((sq2.fwdDeriv x (⊞ _ => (1 : Float))).2, (sq2.revDeriv x).2 (⊞ ij => (10 : Float) ^ (ij.1.val.toFloat * 2 + ij.2.val.toFloat)))

/-! ### The channels of an image -/

/-- A function of the channels of every pixel: the item `(i, j)` reads the entries `(i, j, c)`, the row of the
work item in a launch with two axes (`(c + 3 · j) + (3 m) · i`, with `3 m` a parameter of the kernel:
`Expr.blockBase`). The image is the only tensor with slots and the slots of a pixel are its channels in order, so
reverse mode is one launch: the reverse sweep, whose slot buffer is the cotangent of the image
(`PatternKernel.ofSlots`, no gather). -/
def gray {n m : Nat} (x : R^[n, m, 3]) : R^[n, m] :=
  Tensor.ofFnK fun ij => x[ij.1, ij.2, 0] + 2 * x[ij.1, ij.2, 1] * x[ij.1, ij.2, 2]

autodiff gray in x

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.gray.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n m : ℕ} → R^[n, m, 3] → R^[n, m] × (R^[n, m] → R^[n, m, 3]) :=
fun {R Rs} [RealModelOps R Rs] {n m} x =>
  have y₁ := x.reindex ⋯;
  have x := gray.jitOfFn_1.reads_b0.revDeriv (↑2) y₁;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db0 := dF dy;
    have dx := db0.reindex ⋯;
    dx)
-/
#guard_msgs in
#print gray.revDeriv

/--
info: def NumLeanADKernel.Site.Example.gray.jitOfFn_1.reads_b0.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {n m : ℕ} → [inst_1 : KernelOps R] → R → R^[n * (m * 3)] → R^[n, m] × (R^[n, m] → R^[n * (m * 3)]) :=
fun {R Rs} [RealModelOps R Rs] {n m} [KernelOps R] p1 b0 =>
  (gray.jitOfFn_1.reads_b0 p1 b0, fun w =>
    let A :=
      gray.jitOfFn_1.reads_b0.kernel.slotBufTape gray.jitOfFn_1.reads_b0.revTape (↑(n * m), ↑m, ↑(m * 3), p1, ()) ()
        (AnyBuf.ofTensor b0, ()) w (Fin n × Fin m)
        (gray.jitOfFn_1.reads_b0.kernel.tapeK gray.jitOfFn_1.reads_b0.revTape).toKernel ⋯;
    gray.jitOfFn_1.reads_b0.kernel.ofSlots (Fin n × Fin m) A (Fin (n * (m * 3))) ⋯)
-/
#guard_msgs in
#print gray.jitOfFn_1.reads_b0.revDeriv

-- `∂/∂x₀ = w`, `∂/∂x₁ = 2 x₂ w`, `∂/∂x₂ = 2 x₁ w`
/--
info: [1.000000,6.000000,4.000000]
[10.000000,120.000000,100.000000]
-/
#guard_msgs in
#eval
  let x : Float64^[1, 2, 3] := ⊞ ijc => (ijc.2.1.val.toFloat * 3 + ijc.2.2.val.toFloat + 1 : Float)
  (gray.revDeriv x).2 (⊞ ij => (10 : Float) ^ ij.2.val.toFloat)

/-! ### Every kind of read in one kernel -/

/-- A scalar, the channels of an image and a matrix at the index of the item, in one kernel with a body that is
not linear in any of them. -/
def blend {n m : Nat} (a : R) (x : R^[n, m, 3]) (y : R^[n, m]) : R^[n, m] :=
  Tensor.ofFnK fun ij =>
    a * x[ij.1, ij.2, 0] * y[ij] + x[ij.1, ij.2, 2] * x[ij.1, ij.2, 2] * y[ij] - a * a * x[ij.1, ij.2, 1]

autodiff blend in a x y

-- the pullback against the tangent (`⟪w, df⟫ = ⟪fᵀ w, d⟫`) and against central finite differences of the function
-- written with `Tensor.ofFn`
/-- info: (true, true) -/
#guard_msgs in
#eval
  let dotF {I : Type} {nI : Nat} [IndexType I nI] (u v : Tensor Float64 I) : Float64 :=
    (List.finRange nI).foldl (fun s i => s + u[(IndexType.fromFin i : I)] * v[(IndexType.fromFin i : I)]) 0
  let data (seed : Nat) (I : Type) {nI : Nat} [IndexType I nI] : Tensor Float64 I :=
    Tensor.ofFn fun i => (Float.ofNat ((((IndexType.toFin i).val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.0005
  let a : Float64 := 0.7
  let x := data 3 (Fin 5 × Fin 4 × Fin 3)
  let y := data 5 (Fin 5 × Fin 4)
  let da : Float64 := -0.3
  let dx := data 7 (Fin 5 × Fin 4 × Fin 3)
  let dy := data 11 (Fin 5 × Fin 4)
  let w := data 13 (Fin 5 × Fin 4)
  let h : Float64 := 1e-4
  let (ga, gx, gy) := (blend.revDeriv a x y).2 w
  let rhs := da * ga + dotF dx gx + dotF dy gy
  let shifted (t : Float64) : Float64^[5, 4] :=
    let a := a + t * da
    let x : Float64^[5, 4, 3] := Tensor.ofFn fun i => x[i] + t * dx[i]
    let y : Float64^[5, 4] := Tensor.ofFn fun i => y[i] + t * dy[i]
    Tensor.ofFn fun ij =>
      a * x[ij.1, ij.2, 0] * y[ij] + x[ij.1, ij.2, 2] * x[ij.1, ij.2, 2] * y[ij] - a * a * x[ij.1, ij.2, 1]
  let fd := (dotF (shifted h) w - dotF (shifted (-h)) w) / (2 * h)
  (decide (Float.abs (dotF (blend.fwdDeriv a x y (da, dx, dy)).2 w - rhs) < 1e-12), decide (Float.abs (fd - rhs) < 1e-8))

/-! ### Reads along one axis -/

/-- The outer product of two vectors, with a term that is not linear: the item `(i, j)` reads `x[i]` and `y[j]`,
each along one axis of the launch (`gaxis 2 0`, `gaxis 2 1`: `ReadKind.axisFst`, `axisSnd`). The cotangent of
`x[i]` is a sum over the row `i` of items and that of `y[j]` a sum over the column `j`: one reverse sweep, then
for each vector a launch with one work item per entry that adds its row (its column) of slot cotangents. -/
def outer {n m : Nat} (x : R^[n]) (y : R^[m]) : R^[n, m] :=
  Tensor.ofFnK fun ij => x[ij.1] * y[ij.2] + x[ij.1] * y[ij.2] * y[ij.2]

autodiff outer in x y

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.outer.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n m : ℕ} → R^[n] → R^[m] → R^[n, m] × (R^[n, m] → R^[n] × R^[m]) :=
fun {R Rs} [RealModelOps R Rs] {n m} x y =>
  have y₁ := x;
  have y₁_1 := y;
  have x := outer.jitOfFn_1.reads_b0b1.revDeriv y₁ y₁_1;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have x := dF dy;
    have db0 := x.1;
    have db1 := x.2;
    (db0, db1))
-/
#guard_msgs in
#print outer.revDeriv

/--
info: def NumLeanADKernel.Site.Example.outer.jitOfFn_1.reads_b0b1.kernel : PatternKernel :=
PatternKernel.ofReal [Ty.int, Ty.int] []
  [AccessPattern.axisFst { params := [Ty.int, Ty.int], bufs := [] } 1 fun {x} => Expr.param Var.here.there,
    AccessPattern.axisSnd { params := [Ty.int, Ty.int], bufs := [] } 1 (fun {x} => Expr.param Var.here) fun {x} =>
      Expr.param Var.here.there]
  (Body.ret
    (Expr.rbin RBin.add
      (Expr.rbin RBin.mul ((Expr.param Var.here).comp (Expr.litInt 0))
        ((Expr.param Var.here.there).comp (Expr.litInt 0)))
      (Expr.rbin RBin.mul
        (Expr.rbin RBin.mul ((Expr.param Var.here).comp (Expr.litInt 0))
          ((Expr.param Var.here.there).comp (Expr.litInt 0)))
        ((Expr.param Var.here.there).comp (Expr.litInt 0)))))
-/
#guard_msgs in
#print outer.jitOfFn_1.reads_b0b1.kernel

/--
info: def NumLeanADKernel.Site.Example.outer.jitOfFn_1.reads_b0b1.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {n m : ℕ} → [inst_1 : KernelOps R] → R^[n] → R^[m] → R^[n, m] × (R^[n, m] → R^[n] × R^[m]) :=
fun {R Rs} [RealModelOps R Rs] {n m} [KernelOps R] b0 b1 =>
  (outer.jitOfFn_1.reads_b0b1 b0 b1, fun w =>
    let A :=
      outer.jitOfFn_1.reads_b0b1.kernel.slotBufTape outer.jitOfFn_1.reads_b0b1.revTape (↑(n * m), ↑m, ()) ()
        (AnyBuf.ofTensor b0, AnyBuf.ofTensor b1, ()) w (Fin n × Fin m)
        (outer.jitOfFn_1.reads_b0b1.kernel.tapeK outer.jitOfFn_1.reads_b0b1.revTape).toKernel ⋯;
    (outer.jitOfFn_1.reads_b0b1.kernel.gather (outer.jitOfFn_1.reads_b0b1.kernel.patAt 0)
        (outer.jitOfFn_1.reads_b0b1.kernel.off 0) (↑(n * m), ↑m, ()) () A 0
        (outer.jitOfFn_1.reads_b0b1.kernel.gatherT (outer.jitOfFn_1.reads_b0b1.kernel.patAt 0)
            (outer.jitOfFn_1.reads_b0b1.kernel.off 0)).toKernel
        ⋯,
      outer.jitOfFn_1.reads_b0b1.kernel.gather (outer.jitOfFn_1.reads_b0b1.kernel.patAt 1)
        (outer.jitOfFn_1.reads_b0b1.kernel.off 1) (↑(n * m), ↑m, ()) () A 0
        (outer.jitOfFn_1.reads_b0b1.kernel.gatherT (outer.jitOfFn_1.reads_b0b1.kernel.patAt 1)
            (outer.jitOfFn_1.reads_b0b1.kernel.off 1)).toKernel
        ⋯))
-/
#guard_msgs in
#print outer.jitOfFn_1.reads_b0b1.revDeriv

-- `∂/∂x[i] = Σ_j w[i, j] (y[j] + y[j]²)`, `∂/∂y[j] = Σ_i w[i, j] x[i] (1 + 2 y[j])`, at `x = (1, 2)`,
-- `y = (1, 2, 3)` and `w = 1`
/-- info: ([20.000000,20.000000], [9.000000,15.000000,21.000000]) -/
#guard_msgs in
#eval (outer.revDeriv (⊞[1.0, 2.0] : Float64^[2]) (⊞[1.0, 2.0, 3.0] : Float64^[3])).2 (⊞ _ => (1 : Float))

/-- The squared distances of all pairs of a point and a centre in the plane: the item `(i, j)` reads the row `i`
of the points and the row `j` of the centres (`c + 2 * gaxis 2 0`, `c + 2 * gaxis 2 1`). The pullback in the
centres is the sum over the points that a step of a clustering needs. -/
def pdist {n m : Nat} (P : R^[n, 2]) (C : R^[m, 2]) : R^[n, m] :=
  Tensor.ofFnK fun ij =>
    (P[ij.1, 0] - C[ij.2, 0]) * (P[ij.1, 0] - C[ij.2, 0]) + (P[ij.1, 1] - C[ij.2, 1]) * (P[ij.1, 1] - C[ij.2, 1])

autodiff pdist in P C

-- `∂/∂C[j, ·] = −2 Σ_i w[i, j] (P[i, ·] − C[j, ·])`: one point `(1, 2)`, the centres `(0, 0)` and `(3, 1)`,
-- `w = (1, 10)`
/--
info: ([[-38.000000,24.000000]], [-2.000000,-4.000000]
[40.000000,-20.000000])
-/
#guard_msgs in
#eval
  let P : Float64^[1, 2] := ⊞ ic => (ic.2.val.toFloat + 1 : Float)
  let C : Float64^[2, 2] := ⊞ jc => if jc.1.val = 0 then (0 : Float) else (3 - 2 * jc.2.val.toFloat : Float)
  (pdist.revDeriv P C).2 (⊞ ij => (10 : Float) ^ ij.2.val.toFloat)

/-- A matrix with its columns scaled, and a term in the row: the matrix is read at the index of the item, `v`
along the second axis and `u` along the first. -/
def scaleCols {n m : Nat} (A : R^[n, m]) (u : R^[n]) (v : R^[m]) : R^[n, m] :=
  Tensor.ofFnK fun ij => A[ij] * v[ij.2] * v[ij.2] + u[ij.1] * A[ij]

autodiff scaleCols in A u v

-- the pullbacks against the tangents and against central finite differences of the functions written with
-- `Tensor.ofFn`
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let dotF {I : Type} {nI : Nat} [IndexType I nI] (u v : Tensor Float64 I) : Float64 :=
    (List.finRange nI).foldl (fun s i => s + u[(IndexType.fromFin i : I)] * v[(IndexType.fromFin i : I)]) 0
  let data (seed : Nat) (I : Type) {nI : Nat} [IndexType I nI] : Tensor Float64 I :=
    Tensor.ofFn fun i => (Float.ofNat ((((IndexType.toFin i).val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.0005
  let shift {I : Type} {nI : Nat} [IndexType I nI] (x dx : Tensor Float64 I) (t : Float64) : Tensor Float64 I :=
    Tensor.ofFn fun i => x[i] + t * dx[i]
  let h : Float64 := 1e-4
  let w := data 13 (Fin 6 × Fin 4)
  -- all pairs of rows
  let P := data 1 (Fin 6 × Fin 2)
  let C := data 2 (Fin 4 × Fin 2)
  let dP := data 3 (Fin 6 × Fin 2)
  let dC := data 4 (Fin 4 × Fin 2)
  let (gP, gC) := (pdist.revDeriv P C).2 w
  let rhs := dotF dP gP + dotF dC gC
  let pdistS (t : Float64) : Float64^[6, 4] :=
    let P := shift P dP t
    let C := shift C dC t
    Tensor.ofFn fun ij =>
      (P[ij.1, 0] - C[ij.2, 0]) * (P[ij.1, 0] - C[ij.2, 0]) + (P[ij.1, 1] - C[ij.2, 1]) * (P[ij.1, 1] - C[ij.2, 1])
  let fd := (dotF (pdistS h) w - dotF (pdistS (-h)) w) / (2 * h)
  -- a matrix, a vector along each axis
  let A := data 5 (Fin 6 × Fin 4)
  let u := data 6 (Fin 6)
  let v := data 7 (Fin 4)
  let dA := data 8 (Fin 6 × Fin 4)
  let du := data 9 (Fin 6)
  let dv := data 10 (Fin 4)
  let (gA, gu, gv) := (scaleCols.revDeriv A u v).2 w
  let rhs' := dotF dA gA + dotF du gu + dotF dv gv
  let scaleColsS (t : Float64) : Float64^[6, 4] :=
    let A := shift A dA t
    let u := shift u du t
    let v := shift v dv t
    Tensor.ofFn fun ij => A[ij] * v[ij.2] * v[ij.2] + u[ij.1] * A[ij]
  let fd' := (dotF (scaleColsS h) w - dotF (scaleColsS (-h)) w) / (2 * h)
  (decide (Float.abs (dotF (pdist.fwdDeriv P C (dP, dC)).2 w - rhs) < 1e-12), decide (Float.abs (fd - rhs) < 1e-8),
    decide (Float.abs (dotF (scaleCols.fwdDeriv A u v (dA, du, dv)).2 w - rhs') < 1e-12),
    decide (Float.abs (fd' - rhs') < 1e-8))

/-! ### A tensor read in two ways -/

/-- A matrix of all pairs of the entries of one vector: the item `(i, j)` reads `x[i]` and `x[j]`. A tensor is
one input of the launch however it is read: its kinds of reads are side by side in one pattern
(`ReadKind.app`, `AccessPattern.append`, `Rev/PatternAppend.lean`), here a slot along the first axis and a slot
along the second. The cotangent is one launch over the entries of `x`, which adds the sum over the row and the
sum over the column. -/
def gram {n : Nat} (x : R^[n]) : R^[n, n] :=
  Tensor.ofFnK fun ij => x[ij.1] * x[ij.2] + x[ij.1] * x[ij.1] * x[ij.2]

autodiff gram in x

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.gram.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n, n] × (R^[n, n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  have x := gram.jitOfFn_1.reads_b0.revDeriv x;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db0 := dF dy;
    db0)
-/
#guard_msgs in
#print gram.revDeriv

/-- The squared distances of all pairs of the points of one set. -/
def selfDist {n : Nat} (P : R^[n, 2]) : R^[n, n] :=
  Tensor.ofFnK fun ij =>
    (P[ij.1, 0] - P[ij.2, 0]) * (P[ij.1, 0] - P[ij.2, 0]) + (P[ij.1, 1] - P[ij.2, 1]) * (P[ij.1, 1] - P[ij.2, 1])

autodiff selfDist in P

-- `∂/∂x[k] Σ w[i, j] (x[i] x[j] + x[i]² x[j])` at `x = (1, 2)` and `w = [[1, 10], [100, 1000]]`:
-- `k = 0`: `1 · 3 + 10 · 6 + 1 · 2 + 100 · 6 = 665`, `k = 1`: `100 · 5 + 1000 · 10 + 10 · 2 + 1000 · 6 = 16520`
/-- info: [665.000000,16520.000000] -/
#guard_msgs in
#eval (gram.revDeriv (⊞[1.0, 2.0] : Float64^[2])).2 (⊞ ij => (10 : Float) ^ (2 * ij.1.val + ij.2.val).toFloat)

-- the pullbacks against the tangents and against central finite differences of the functions written with
-- `Tensor.ofFn`
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let dotF {I : Type} {nI : Nat} [IndexType I nI] (u v : Tensor Float64 I) : Float64 :=
    (List.finRange nI).foldl (fun s i => s + u[(IndexType.fromFin i : I)] * v[(IndexType.fromFin i : I)]) 0
  let data (seed : Nat) (I : Type) {nI : Nat} [IndexType I nI] : Tensor Float64 I :=
    Tensor.ofFn fun i => (Float.ofNat ((((IndexType.toFin i).val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.0005
  let shift {I : Type} {nI : Nat} [IndexType I nI] (x dx : Tensor Float64 I) (t : Float64) : Tensor Float64 I :=
    Tensor.ofFn fun i => x[i] + t * dx[i]
  let h : Float64 := 1e-4
  let w := data 13 (Fin 5 × Fin 5)
  let x := data 1 (Fin 5)
  let dx := data 2 (Fin 5)
  let rhs := dotF dx ((gram.revDeriv x).2 w)
  let gramS (t : Float64) : Float64^[5, 5] :=
    let x := shift x dx t
    Tensor.ofFn fun ij => x[ij.1] * x[ij.2] + x[ij.1] * x[ij.1] * x[ij.2]
  let fd := (dotF (gramS h) w - dotF (gramS (-h)) w) / (2 * h)
  let P := data 3 (Fin 5 × Fin 2)
  let dP := data 4 (Fin 5 × Fin 2)
  let rhs' := dotF dP ((selfDist.revDeriv P).2 w)
  let selfDistS (t : Float64) : Float64^[5, 5] :=
    let P := shift P dP t
    Tensor.ofFn fun ij =>
      (P[ij.1, 0] - P[ij.2, 0]) * (P[ij.1, 0] - P[ij.2, 0]) + (P[ij.1, 1] - P[ij.2, 1]) * (P[ij.1, 1] - P[ij.2, 1])
  let fd' := (dotF (selfDistS h) w - dotF (selfDistS (-h)) w) / (2 * h)
  (decide (Float.abs (dotF (gram.fwdDeriv x dx).2 w - rhs) < 1e-12), decide (Float.abs (fd - rhs) < 1e-8),
    decide (Float.abs (dotF (selfDist.fwdDeriv P dP).2 w - rhs') < 1e-12), decide (Float.abs (fd' - rhs') < 1e-8))

/-! ### Reads at a fixed distance from the item -/

/-- A difference on a staggered grid: the item `i` of `n` reads the entries `i` and `i + 1` of a vector with
`n + 1` entries (`load x gid`, `load x (gid + 1)`: `ReadKind.offset 0` and `offset 1`, two slots of the one
input). No read is
out of range, so there is no branch for a boundary; the entry `j` gets the cotangent of the item `j - 1`
through its slot at the offset `1` and of the item `j` through the other, each where there is such an item. -/
def diff {n : Nat} (x : R^[n + 1]) : R^[n] :=
  Tensor.ofFnK fun i => x[i.succ] * x[i.succ] - x[i.castSucc]

autodiff diff in x

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.diff.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n + 1] → R^[n] × (R^[n] → R^[n + 1]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  have x := diff.jitOfFn_1.reads_b0.revDeriv x;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db0 := dF dy;
    db0)
-/
#guard_msgs in
#print diff.revDeriv

/--
info: def NumLeanADKernel.Site.Example.diff.jitOfFn_1.reads_b0.kernel : PatternKernel :=
PatternKernel.ofReal [Ty.int, Ty.int] []
  [(AccessPattern.offset { params := [Ty.int, Ty.int], bufs := [] } 1 fun {x} => Expr.param Var.here).append
      (AccessPattern.offset { params := [Ty.int, Ty.int], bufs := [] } 0 fun {x} => Expr.param Var.here)]
  (Body.ret
    (Expr.rbin RBin.sub
      (Expr.rbin RBin.mul ((Expr.param Var.here).comp (Expr.litInt 0)) ((Expr.param Var.here).comp (Expr.litInt 0)))
      ((Expr.param Var.here).comp (Expr.litInt 1))))
-/
#guard_msgs in
#print diff.jitOfFn_1.reads_b0.kernel

-- `∂/∂x[j] = 2 x[j] w[j - 1] − w[j]`, at `x = (1, 2, 3, 4)` and `w = (1, 10, 100)`
/-- info: [-1.000000,-6.000000,-40.000000,800.000000] -/
#guard_msgs in
#eval (diff.revDeriv (⊞[1.0, 2.0, 3.0, 4.0] : Float64^[3 + 1])).2 ⊞[1.0, 10.0, 100.0]

/-- A window of three entries, weighted by a vector at the index of the item: the second difference where the
whole window is inside the data. -/
def window {n : Nat} (y : R^[n]) (x : R^[n + 2]) : R^[n] :=
  Tensor.ofFnK fun i => y[i] * (x[i.castSucc.castSucc] - 2 * x[i.succ.castSucc] * x[i.succ.castSucc] + x[i.succ.succ])

autodiff window in y x

-- one launch with two inputs: `y` at the index of the item, and `x` with three slots, the offsets `0`, `1`, `2`
/--
info: @[irreducible] def NumLeanADKernel.Site.Example.window.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n + 2] → R^[n] × (R^[n] → R^[n] × R^[n + 2]) :=
fun {R Rs} [RealModelOps R Rs] {n} y x =>
  have y₁ := y;
  have y₁_1 := x;
  have x := window.jitOfFn_1.reads_b0b1.revDeriv y₁ y₁_1;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have x := dF dy;
    have db0 := x.1;
    have db1 := x.2;
    (db0, db1))
-/
#guard_msgs in
#print window.revDeriv

/-- info: (true, true) -/
#guard_msgs in
#eval
  let dotF {I : Type} {nI : Nat} [IndexType I nI] (u v : Tensor Float64 I) : Float64 :=
    (List.finRange nI).foldl (fun s i => s + u[(IndexType.fromFin i : I)] * v[(IndexType.fromFin i : I)]) 0
  let data (seed : Nat) (I : Type) {nI : Nat} [IndexType I nI] : Tensor Float64 I :=
    Tensor.ofFn fun i => (Float.ofNat ((((IndexType.toFin i).val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.0005
  let shift {I : Type} {nI : Nat} [IndexType I nI] (x dx : Tensor Float64 I) (t : Float64) : Tensor Float64 I :=
    Tensor.ofFn fun i => x[i] + t * dx[i]
  let h : Float64 := 1e-5
  let w := data 13 (Fin 6)
  let y := data 1 (Fin 6)
  let x := data 2 (Fin (6 + 2))
  let dy := data 3 (Fin 6)
  let dx := data 4 (Fin (6 + 2))
  let (gy, gx) := (window.revDeriv y x).2 w
  let rhs := dotF dy gy + dotF dx gx
  let windowS (t : Float64) : Float64^[6] :=
    let y := shift y dy t
    let x := shift x dx t
    Tensor.ofFn fun i => y[i] * (x[i.castSucc.castSucc] - 2 * x[i.succ.castSucc] * x[i.succ.castSucc] + x[i.succ.succ])
  let fd := (dotF (windowS h) w - dotF (windowS (-h)) w) / (2 * h)
  (decide (Float.abs (dotF (window.fwdDeriv y x (dy, dx)).2 w - rhs) < 1e-12), decide (Float.abs (fd - rhs) < 1e-8))

/-! ### Neighbours with zero outside -/

/-- The second difference of a vector, with zero outside: the neighbours of the item, each under the guard that
says it exists. The kernel is `select (gid + 1 < n) (load x (gid + 1)) 0` and
`select (0 < gid) (load x (max (gid - 1) 0)) 0`. The guard of a read is written at the read (`Expr.guardIdx`,
`Site/FoldInt.lean`): `load x (select (gid + 1 < n) (gid + 1) (-1))`, an index that says by itself where the
read is nothing, since a read out of bounds is zero. Such a read is the kind `ReadKind.shift c`
(`AccessPattern.shift1`, `Rev/PatternOffset.lean`): the entry `j` gets the cotangent of the item `j - c`, when
there is one. The tensor is one input with three slots: the distances `1` and `-1`, and the item itself. -/
def lap {n : Nat} (x : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i =>
    let r := if h : i.val + 1 < n then x[(⟨i.val + 1, h⟩ : Fin n)] else 0
    let l := if h : 0 < i.val then x[(⟨i.val - 1, by omega⟩ : Fin n)] else 0
    r - 2 * x[i] + l

autodiff lap in x

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.lap.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] × (R^[n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  have x := lap.jitOfFn_1.reads_b0.revDeriv x;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db0 := dF dy;
    db0)
-/
#guard_msgs in
#print lap.revDeriv

-- the squares: the second difference is `2` inside, and `0 - 2 · 16 + 9` at the end; the matrix is symmetric, so
-- the cotangent `w` gives the second difference of `w`
/--
info: ([2.000000,2.000000,2.000000,-23.000000], ([8.000000,81.000000,810.000000,-1900.000000], [8.000000,81.000000,810.000000,-1900.000000]))
-/
#guard_msgs in
#eval
  let x : Float64^[4] := ⊞[1.0, 4.0, 9.0, 16.0]
  ((lap.revDeriv x).1, (lap.revDeriv x).2 ⊞[1.0, 10.0, 100.0, 1000.0], (lap.fwdDeriv x ⊞[1.0, 10.0, 100.0, 1000.0]).2)

/-- A step of the heat equation with the coefficient `k`, differentiated in the state and in the coefficient:
the guard covers a neighbour two entries away as well (`1 < i` with `i - 2`). -/
def heat2 {n : Nat} (x : R^[n]) (k : R) : R^[n] :=
  Tensor.ofFnK fun i =>
    let r := if h : i.val + 2 < n then x[(⟨i.val + 2, h⟩ : Fin n)] else 0
    let l := if h : 1 < i.val then x[(⟨i.val - 2, by omega⟩ : Fin n)] else 0
    x[i] + k * (r - 2 * x[i] + l)

autodiff heat2 in x k

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.heat2.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R → R^[n] × (R^[n] → R^[n] × R) :=
fun {R Rs} [RealModelOps R Rs] {n} x k =>
  have y₁ := k;
  have x₁ := replicate y₁;
  have y₁ := x;
  have x := heat2.jitOfFn_1.reads_p1b0.revDeriv x₁ y₁;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have x := dF dy;
    have dp1 := x.1;
    have db0 := x.2;
    have dv₂ := dp1.dot (replicate 1);
    (db0, dv₂))
-/
#guard_msgs in
#print heat2.revDeriv

/--
info: ([15.000000,20.000000,-25.000000,-40.000000], ([197.000000,1970.000000,-298.000000,-2980.000000], -29613.000000))
-/
#guard_msgs in
#eval
  let x : Float64^[4] := ⊞[1.0, 4.0, 9.0, 16.0]
  ((heat2.revDeriv x 2.0).1, (heat2.revDeriv x 2.0).2 ⊞[1.0, 10.0, 100.0, 1000.0])

/-- The central difference inside, zero at both ends: one guard over an expression, a conjunction. Each of its
conditions is written at the read whose index it bounds; the selection stays in the kernel of an item. -/
def cdiff {n : Nat} (x : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i =>
    if h : 0 < i.val ∧ i.val + 1 < n then x[(⟨i.val + 1, h.2⟩ : Fin n)] - x[(⟨i.val - 1, by omega⟩ : Fin n)] else 0

autodiff cdiff in x

-- `x₂ - x₀` and `x₃ - x₁` at the two items inside; the cotangent `(1, 10, 100, 1000)` gives `-10` and `-100` to
-- the entries before them and `10` and `100` to those after
/-- info: ([0.000000,8.000000,12.000000,0.000000], [-10.000000,-100.000000,10.000000,100.000000]) -/
#guard_msgs in
#eval
  let x : Float64^[4] := ⊞[1.0, 4.0, 9.0, 16.0]
  ((cdiff.revDeriv x).1, (cdiff.revDeriv x).2 ⊞[1.0, 10.0, 100.0, 1000.0])

/-- A selection that is not a guard of an index stays what it was: the read at the item, under a condition on
another tensor. -/
def gate {n : Nat} (x y : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i => if 0 < y[i] then x[i] * x[i] else 0

autodiff gate in x

/-- info: ([1.000000,0.000000], [2.000000,0.000000]) -/
#guard_msgs in
#eval
  let r := gate.revDeriv (⊞[1.0, 4.0] : Float64^[2]) ⊞[1.0, -1.0]
  (r.1, r.2 ⊞[1.0, 10.0])

/-! ### Neighbours on a grid -/

/-- A stencil of five points on a grid, with zero outside: the four neighbours, each with its weight, and the
square of the centre. A launch with two axes, in which a neighbour is under the guard on its axis
(`gaxis 2 0 + 1 < ny`, `0 < gaxis 2 1`, …) and its index is row-major (`gaxis 2 1 + nx * (gaxis 2 0 + 1)`).
`Expr.cfold` writes the guard at the read as on a line (`Expr.fstShift?`, `Expr.sndShift?`), and the read is the
kind `ReadKind.shiftFst c` (a neighbour `c` rows away: the read at the distance `c * nx`,
`AccessPattern.shiftFst`) or `ReadKind.shiftSnd c` (a neighbour in the row: the read at the distance `c` that
stays in the row, `AccessPattern.shiftSnd`). The five kinds of reads are the five slots of the one input `u`.
The weights differ and the centre is squared, so the derivative is not its own transpose. -/
def stencil5 {ny nx : Nat} (u : R^[ny, nx]) : R^[ny, nx] :=
  Tensor.ofFnK fun ij =>
    let dn := if h : ij.1.val + 1 < ny then u[((⟨ij.1.val + 1, h⟩ : Fin ny), ij.2)] else 0
    let up := if h : 0 < ij.1.val then u[((⟨ij.1.val - 1, by omega⟩ : Fin ny), ij.2)] else 0
    let rt := if h : ij.2.val + 1 < nx then u[(ij.1, (⟨ij.2.val + 1, h⟩ : Fin nx))] else 0
    let lf := if h : 0 < ij.2.val then u[(ij.1, (⟨ij.2.val - 1, by omega⟩ : Fin nx))] else 0
    dn - up + 2 * rt - 3 * lf - 4 * u[ij] * u[ij]

autodiff stencil5 in u

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.stencil5.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {ny nx : ℕ} → R^[ny, nx] → R^[ny, nx] × (R^[ny, nx] → R^[ny, nx]) :=
fun {R Rs} [RealModelOps R Rs] {ny nx} u =>
  have y₁ := u.reindex ⋯;
  have x := stencil5.jitOfFn_1.reads_b0.revDeriv y₁;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db0 := dF dy;
    have dx := db0.reindex ⋯;
    dx)
-/
#guard_msgs in
#print stencil5.revDeriv

-- the value; the cotangent with `1`, `10`, `100` at `(0, 0)`, `(1, 2)`, `(2, 3)`: the item `(0, 0)` gives `1` to
-- the entry below it, `2` to the entry at its right and `-8 u` to its own, …; and
-- `⟪tangent(du), w⟫ = ⟪du, pullback(w)⟫`
/--
info: ([5.000000,-7.000000,-27.000000,-65.000000]
[-80.000000,-137.000000,-190.000000,-269.000000]
[-309.000000,-411.000000,-497.000000,-617.000000], ([-8.000000,2.000000,-10.000000,0.000000]
[1.000000,-30.000000,-560.000000,-80.000000]
[0.000000,0.000000,-290.000000,-9600.000000], (29314.500000, 29314.500000)))
-/
#guard_msgs in
#eval
  let u : Float64^[3, 4] := ⊞[[1.0, 2.0, 3.0, 4.0], [5.0, 6.0, 7.0, 8.0], [9.0, 10.0, 11.0, 12.0]]
  let w : Float64^[3, 4] := ⊞[[1.0, 0.0, 0.0, 0.0], [0.0, 0.0, 10.0, 0.0], [0.0, 0.0, 0.0, 100.0]]
  let du : Float64^[3, 4] := ⊞[[0.5, -1.0, 2.0, 0.25], [3.0, 1.5, -2.0, 4.0], [-0.5, 1.0, 0.75, -3.0]]
  ((stencil5.revDeriv u).1, (stencil5.revDeriv u).2 w, ((stencil5.fwdDeriv u du).2).dot w,
    du.dot ((stencil5.revDeriv u).2 w))

/-- A stencil of nine points, with zero outside: the neighbours along the axes and the four diagonal ones. A
diagonal neighbour is under two guards, one per axis, as one conjunction or one inside the other; `Expr.cfold`
writes both at the read (`Expr.guardPair?`), and the read is the kind `ReadKind.shiftGrid c₁ p₁ 0 c₂ p₂ 0`: the
neighbour in the row, and from there the point `c₁` rows away (`AccessPattern.shiftGrid`, the composition
`AccessPattern.seq1` of the two patterns, `Rev/PatternSeq.lean`). Nine slots of the one input `u`; two of the
diagonal neighbours are multiplied and one is squared. -/
def stencil9 {ny nx : Nat} (u : R^[ny, nx]) : R^[ny, nx] :=
  Tensor.ofFnK fun ij =>
    let dn := if h : ij.1.val + 1 < ny then u[((⟨ij.1.val + 1, h⟩ : Fin ny), ij.2)] else 0
    let up := if h : 0 < ij.1.val then u[((⟨ij.1.val - 1, by omega⟩ : Fin ny), ij.2)] else 0
    let rt := if h : ij.2.val + 1 < nx then u[(ij.1, (⟨ij.2.val + 1, h⟩ : Fin nx))] else 0
    let lf := if h : 0 < ij.2.val then u[(ij.1, (⟨ij.2.val - 1, by omega⟩ : Fin nx))] else 0
    let dr := if h : ij.1.val + 1 < ny ∧ ij.2.val + 1 < nx then
      u[((⟨ij.1.val + 1, h.1⟩ : Fin ny), (⟨ij.2.val + 1, h.2⟩ : Fin nx))] else 0
    let dl := if h : ij.1.val + 1 < ny ∧ 0 < ij.2.val then
      u[((⟨ij.1.val + 1, h.1⟩ : Fin ny), (⟨ij.2.val - 1, by omega⟩ : Fin nx))] else 0
    let ur := if h : 0 < ij.1.val then
      if h' : ij.2.val + 1 < nx then u[((⟨ij.1.val - 1, by omega⟩ : Fin ny), (⟨ij.2.val + 1, h'⟩ : Fin nx))] else 0
      else 0
    let ul := if h : 0 < ij.1.val ∧ 0 < ij.2.val then
      u[((⟨ij.1.val - 1, by omega⟩ : Fin ny), (⟨ij.2.val - 1, by omega⟩ : Fin nx))] else 0
    dn - up + 2 * rt - 3 * lf + 5 * dr * dr - 6 * dl + 7 * ur * ul - 4 * u[ij]

autodiff stencil9 in u

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.stencil9.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {ny nx : ℕ} → R^[ny, nx] → R^[ny, nx] × (R^[ny, nx] → R^[ny, nx]) :=
fun {R Rs} [RealModelOps R Rs] {ny nx} u =>
  have y₁ := u.reindex ⋯;
  have x := stencil9.jitOfFn_1.reads_b0.revDeriv y₁;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db0 := dF dy;
    have dx := db0.reindex ⋯;
    dx)
-/
#guard_msgs in
#print stencil9.revDeriv

-- the value, the cotangent, and `⟪tangent(du), w⟫ = ⟪du, pullback(w)⟫`; the value and the cotangent are those
-- of the stencil written out entry by entry, the cotangent also by central differences
/--
info: ([185.000000,216.000000,281.000000,-59.000000]
[500.000000,555.000000,694.000000,-111.000000]
[-21.000000,194.000000,279.000000,-89.000000], ([-26.500000,281.000000,-22.000000,132.000000]
[-2.000000,48.500000,-19.250000,-67.500000]
[-6.000000,-55.750000,-401.000000,800.500000], (-3225.000000, -3225.000000)))
-/
#guard_msgs in
#eval
  let u : Float64^[3, 4] := ⊞[[1.0, 2.0, 3.0, 4.0], [5.0, 6.0, 7.0, 8.0], [9.0, 10.0, 11.0, 12.0]]
  let w : Float64^[3, 4] := ⊞[[1.0, 0.5, 0.0, 2.0], [0.0, -1.0, 10.0, 0.0], [3.0, 0.0, 0.25, 100.0]]
  let du : Float64^[3, 4] := ⊞[[0.5, -1.0, 2.0, 0.25], [3.0, 1.5, -2.0, 4.0], [-0.5, 1.0, 0.75, -3.0]]
  ((stencil9.revDeriv u).1, (stencil9.revDeriv u).2 w, ((stencil9.fwdDeriv u du).2).dot w,
    du.dot ((stencil9.revDeriv u).2 w))

/-! ### A convolution as a fold over its window -/

/-- A convolution with zero padding on a line, written as a fold over its window: the entry `i + a - 1` of the
natural numbers, under the guard `1 ≤ i + a ∧ i + a < n + 1` that says it is one. The iterations of the fold are
the loop unrolled, with `a` a literal, and `Expr.cfold` joins the literals of an index and of a comparison
(`Expr.ibinLit`, `Expr.icmpC`), so that the three reads are the neighbours of `lap`: `max (gid - 1) 0` under
`0 < gid`; `gid` (the guard `1 ≤ gid + 1` holds, and `max gid 0` is `gid`); `gid + 1` under `gid + 2 < n + 1`,
the kind `ReadKind.shift 1 p 1`, whose bound is the number of items plus one. The weights are read at literals
(`ReadKind.fixed`). The transformed program is the definition `conv1.jitOfFn_1.folded`: the elaborator computes
it, the kernel of Lean checks that it is the program of the proved transformations
(`conv1.jitOfFn_1.folded.body_eq`), and the reads are looked at in it. -/
def conv1 {n : Nat} (w : R^[3]) (x : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i =>
    Fin.foldl 3 (fun s (a : Fin 3) =>
      s + (if h : 1 ≤ i.val + a.val ∧ i.val + a.val < n + 1 then
        w[a] * x[(⟨i.val + a.val - 1, by omega⟩ : Fin n)] else 0)) 0

autodiff conv1 in w x

/--
info: def NumLeanADKernel.Site.Example.conv1.jitOfFn_1.folded : ElemKernel Ty.real :=
{ sig := { params := [Ty.int], bufs := [Ty.real, Ty.real] },
  body :=
    Body.letMut (Expr.litNat 0)
      (Body.seq
        (((Stmt.skip.seq
                  (Stmt.letMut (Expr.litInt 0)
                    (Stmt.assign Var.here.there
                      (Expr.rbin RBin.add (Expr.var Var.here.there)
                        (((Expr.icmp Cmp.lt (Expr.litInt 0) Expr.gid).and
                              (Expr.icmp Cmp.lt Expr.gid (Expr.param Var.here))).select
                          (Expr.rbin RBin.mul (Expr.load Var.here (Expr.litInt 0))
                            (Expr.load Var.here.there
                              ((Expr.icmp Cmp.lt (Expr.litInt 0) Expr.gid).select
                                (Expr.ibin IBin.max (Expr.ibin IBin.sub Expr.gid (Expr.litInt 1)) (Expr.litInt 0))
                                (Expr.litInt (-1)))))
                          (Expr.litNat 0)))))).seq
              (Stmt.letMut (Expr.litInt 1)
                (Stmt.assign Var.here.there
                  (Expr.rbin RBin.add (Expr.var Var.here.there)
                    ((Expr.icmp Cmp.lt (Expr.ibin IBin.add Expr.gid (Expr.litInt 1)) (Expr.param Var.here)).select
                      (Expr.rbin RBin.mul (Expr.load Var.here (Expr.litInt 1)) (Expr.load Var.here.there Expr.gid))
                      (Expr.litNat 0)))))).seq
          (Stmt.letMut (Expr.litInt 2)
            (Stmt.assign Var.here.there
              (Expr.rbin RBin.add (Expr.var Var.here.there)
                ((Expr.icmp Cmp.lt (Expr.ibin IBin.add Expr.gid (Expr.litInt 2)) (Expr.param Var.here)).select
                  (Expr.rbin RBin.mul (Expr.load Var.here (Expr.litInt 2))
                    (Expr.load Var.here.there
                      ((Expr.icmp Cmp.lt (Expr.ibin IBin.add Expr.gid (Expr.litInt 2)) (Expr.param Var.here)).select
                        (Expr.ibin IBin.add Expr.gid (Expr.litInt 1)) (Expr.litInt (-1)))))
                  (Expr.litNat 0))))))
        (Body.ret (Expr.var Var.here))) }
-/
#guard_msgs in
#print conv1.jitOfFn_1.folded

-- the value, the cotangents, and `⟪tangent(dw, dx), c⟫ = ⟪(dw, dx), pullback(c)⟫`
/-- info: ([4.000000,9.000000,18.000000,36.000000,-24.000000], (([84210.000000,168421.000000,16842.000000], [8.000000,83.000000,830.000000,8300.000000,-17000.000000]), (-65193.500000, -65193.500000))) -/
#guard_msgs in
#eval
  let w : Float64^[3] := ⊞[1.0, -2.0, 3.0]
  let x : Float64^[5] := ⊞[1.0, 2.0, 4.0, 8.0, 16.0]
  let c : Float64^[5] := ⊞[1.0, 10.0, 100.0, 1000.0, 10000.0]
  let dw : Float64^[3] := ⊞[0.5, -1.0, 2.0]
  let dx : Float64^[5] := ⊞[3.0, 1.5, -2.0, 4.0, 0.25]
  ((conv1.revDeriv w x).1, (conv1.revDeriv w x).2 c, ((conv1.fwdDeriv w x (dw, dx)).2).dot c,
    dw.dot ((conv1.revDeriv w x).2 c).1 + dx.dot ((conv1.revDeriv w x).2 c).2)

/-- A convolution of three by three with zero padding on a grid, as two folds over its window. The nine reads of
`u` are the nine points of `stencil9` (the centre, four neighbours along the axes under one guard each, four
diagonal ones under two: `ReadKind.shiftFst`, `ReadKind.shiftSnd`, `ReadKind.shiftGrid`, with bounds that are
the extents plus one), one input with nine slots; the nine weights are read at literals. -/
def conv3 {ny nx : Nat} (w : R^[3, 3]) (u : R^[ny, nx]) : R^[ny, nx] :=
  Tensor.ofFnK fun ij =>
    Fin.foldl 3 (fun s (a : Fin 3) => Fin.foldl 3 (fun s (b : Fin 3) =>
      s + (if h : 1 ≤ ij.1.val + a.val ∧ ij.1.val + a.val < ny + 1 ∧
          1 ≤ ij.2.val + b.val ∧ ij.2.val + b.val < nx + 1 then
        w[(a, b)] * u[((⟨ij.1.val + a.val - 1, by omega⟩ : Fin ny), (⟨ij.2.val + b.val - 1, by omega⟩ : Fin nx))]
        else 0)) s) 0

autodiff conv3 in w u

-- the value, the cotangents, and the dot-product test; the value and the cotangents are those of the
-- convolution written out entry by entry
/--
info: ([-14.750000,-4.000000,-1.250000,33.500000]
[-9.750000,13.000000,17.750000,55.500000]
[34.000000,47.500000,53.000000,44.500000], (([720.500000,844.750000,57.000000]
[1164.000000,1303.750000,109.500000]
[107.500000,124.000000,118.500000], [3.250000,13.000000,-22.500000,38.000000]
[-5.250000,7.375000,143.000000,-208.750000]
[10.000000,16.875000,56.500000,369.750000]), (-971.437500, -971.437500)))
-/
#guard_msgs in
#eval
  let w : Float64^[3, 3] := ⊞[[1.0, -2.0, 3.0], [0.5, 4.0, -1.0], [2.0, 0.25, -3.0]]
  let u : Float64^[3, 4] := ⊞[[1.0, 2.0, 3.0, 4.0], [5.0, 6.0, 7.0, 8.0], [9.0, 10.0, 11.0, 12.0]]
  let c : Float64^[3, 4] := ⊞[[1.0, 0.5, 0.0, 2.0], [0.0, -1.0, 10.0, 0.0], [3.0, 0.0, 0.25, 100.0]]
  let dw : Float64^[3, 3] := ⊞[[0.5, -1.0, 2.0], [1.0, 0.0, -0.5], [0.25, 3.0, 1.0]]
  let du : Float64^[3, 4] := ⊞[[0.5, -1.0, 2.0, 0.25], [3.0, 1.5, -2.0, 4.0], [-0.5, 1.0, 0.75, -3.0]]
  ((conv3.revDeriv w u).1, (conv3.revDeriv w u).2 c, ((conv3.fwdDeriv w u (dw, du)).2).dot c,
    dw.dot ((conv3.revDeriv w u).2 c).1 + du.dot ((conv3.revDeriv w u).2 c).2)

/-! ### A primitive of the kernel library -/

/-- A layer of cells with a weight and a bias per cell: the kernel calls the primitive `tanh` of NumLean's
library at a differentiated value. Its derivative rule (`tanhRule`, `Fwd/Rules.lean`) accepts the primitive by
its library operation, so the launch passes the check of smoothness as the built-in operations do. -/
def cell {n : Nat} (w : R^[n, 2]) (x : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i => ROps.tanh (w[i, 0] * x[i] + w[i, 1])

autodiff cell in w x

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.cell.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n, 2] → R^[n] → R^[n] × (R^[n] → R^[n, 2] × R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} w x =>
  have y₁ := w;
  have y₁ := y₁.reindex ⋯;
  have y₁_1 := x;
  have x := cell.jitOfFn_1.reads_b0b1.revDeriv y₁ y₁_1;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have x := dF dy;
    have db0 := x.1;
    have db1 := x.2;
    have dx := db0.reindex ⋯;
    (dx, db1))
-/
#guard_msgs in
#print cell.revDeriv

-- with `t = tanh (w₀ x + w₁)` and the cotangent `c`: `(c (1 − t²) x, c (1 − t²))` in `w` and `c (1 − t²) w₀` in `x`;
-- and the tangent in the direction `(w, x)` against the pullback
/-- info: (true, true) -/
#guard_msgs in
#eval
  let w : Float64^[2, 2] := ⊞[[0.5, -0.25], [-1.5, 0.75]]
  let x : Float64^[2] := ⊞[2.0, 0.5]
  let ct : Float64^[2] := ⊞[1.0, 10.0]
  let (dw, dx) := (cell.revDeriv w x).2 ct
  let close (a b : Float64) : Bool := decide (Float.abs (a - b) < 1e-12)
  let fw := (cell.fwdDeriv w x (w, x)).2
  let sumF (f : Fin 2 → Float64) : Float64 := f 0 + f 1
  ((List.finRange 2).all fun i =>
      let t := Float.tanh ((w[i, 0]) * x[i] + (w[i, 1]))
      let g := ct[i] * (1 - t * t)
      close (dw[i, 0]) (g * x[i]) && close (dw[i, 1]) g && close (dx[i]) (g * (w[i, 0])),
    close (sumF fun i => fw[i] * ct[i])
      (sumF fun i => (dw[i, 0]) * (w[i, 0]) + (dw[i, 1]) * (w[i, 1]) + dx[i] * x[i]))

/-! ### A division by a value that is not differentiated -/

/-- A quotient by data and by a parameter: `x[i]² / (h y[i])`, differentiated in `x`. A quotient by a value that
is not differentiated is linear in the dividend whatever the value, so the division asks for no condition
(`RBin.asks`, `Fwd/Smooth.lean`) and the launch passes the check of smoothness. Differentiated in `y` its rule
takes the condition of the division as a premise (the next section). -/
def ratio {n : Nat} (h : R) (x y : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i => x[i] * x[i] / (h * y[i])

autodiff ratio in x

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.ratio.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R → R^[n] → R^[n] → R^[n] × (R^[n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} h x y =>
  have x := ratio.jitOfFn_1.launch.arg_b0.revDeriv h x y;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db0 := dF dy;
    db0)
-/
#guard_msgs in
#print ratio.revDeriv

-- `∂/∂x[i] = 2 x[i] / (h y[i])`: `(2 · 3 / (2 · 2)) · 1` and `(2 · (−1) / (2 · 4)) · 10`; then the tangent
/-- info: ([1.500000,-2.500000], [1.500000,-2.500000]) -/
#guard_msgs in
#eval ((ratio.revDeriv 2.0 (⊞[3.0, -1.0] : Float64^[2]) ⊞[2.0, 4.0]).2 ⊞[1.0, 10.0],
  (ratio.fwdDeriv 2.0 (⊞[3.0, -1.0] : Float64^[2]) ⊞[2.0, 4.0] ⊞[1.0, 10.0]).2)

/-! ### Operations that have a derivative under a condition -/

/-- `log (1 + exp x)`: the logarithm has a derivative where its argument is not zero. The kernel does not pass
the check of smoothness, so the site is the launch through access patterns, and the rules of that launch take
the condition of the logarithm as a premise, read off the program at every value of the read
(`Rev/PatternConditions.lean`): `∀ v, 1 + exp v ≠ 0`. The engine discharges it as the side condition of any rule
(here `scalar_ne_zero`, which `autodiff` tries by default). -/
def softplus {n : Nat} (x : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i => ROps.log (1 + ROps.exp x[i])

autodiff softplus in x

/--
info: @softplus.jitOfFn_1.reads_b0.arg_b0.HasRevFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {n : ℕ}
  [inst_1 : KernelOps R] [inst_2 : ToReal R] [inst_3 : LawfulROps R] [inst_4 : LawfulTensorRingOps Rs R],
  (∀ (v : R), 1 + ROps.exp v ≠ 0) →
    ∀ {V : Type} [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace R V] [inst_7 : Inner R V]
      [inst_8 : AdjointSpace R V] (b0f : V → R^[n]) {b0f' : V → R^[n] × (R^[n] → V)},
      HasRevFDeriv R b0f b0f' →
        HasRevFDeriv R (fun v => softplus.jitOfFn_1.reads_b0 (b0f v)) fun v =>
          let x := b0f' v;
          let b0v := x.1;
          let b0pb := x.2;
          let x := softplus.jitOfFn_1.reads_b0.revDeriv b0v;
          let w := x.1;
          let dF := x.2;
          (w, fun dw =>
            let db0 := dF dw;
            let dv := b0pb db0;
            dv)
-/
#guard_msgs in
#check @softplus.jitOfFn_1.reads_b0.arg_b0.HasRevFDeriv_rule

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.softplus.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] × (R^[n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  have x := softplus.jitOfFn_1.reads_b0.revDeriv x;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db0 := dF dy;
    db0)
-/
#guard_msgs in
#print softplus.revDeriv

-- the derivative is the logistic function `1 / (1 + exp (-x))`, at `0`, `1`, `-2`: the pullback and the tangent
/-- info: ([0.500000,0.731059,0.119203], [0.500000,0.731059,0.119203]) -/
#guard_msgs in
#eval ((softplus.revDeriv (⊞[0.0, 1.0, -2.0] : Float64^[3])).2 ⊞[1.0, 1.0, 1.0],
  (softplus.fwdDeriv (⊞[0.0, 1.0, -2.0] : Float64^[3]) ⊞[1.0, 1.0, 1.0]).2)

/-- The first coordinate of a row over its length, with a parameter under the square root: a division by a
value that is differentiated and a square root. Two premises, one per operation, in the two reads of the row
and the parameter `eps` of the launch; the hypothesis of the derivative (`(assuming := …)`) proves them. -/
def unitFst {n : Nat} (eps : R) (x : R^[n, 2]) : R^[n] :=
  Tensor.ofFnK fun i => x[i, 0] / ROps.sqrt (x[i, 0] * x[i, 0] + x[i, 1] * x[i, 1] + eps)

autodiff unitFst in x (assuming := (hpos : ∀ a b : R, 0 < a * a + b * b + eps))
  (disch := intros; first | exact Scalar.ne_zero_of_pos (hpos _ _) | exact Scalar.sqrt_ne_zero_of_pos (hpos _ _))

/--
info: @unitFst.jitOfFn_1.reads_b0.arg_b0.HasRevFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {n : ℕ}
  [inst_1 : KernelOps R] (p0 : R) [inst_2 : ToReal R] [inst_3 : LawfulROps R] [inst_4 : LawfulTensorRingOps Rs R],
  (∀ (v v_1 : R), v * v + v_1 * v_1 + p0 ≠ 0) →
    (∀ (v v_1 : R), ROps.sqrt (v * v + v_1 * v_1 + p0) ≠ 0) →
      ∀ {V : Type} [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace R V] [inst_7 : Inner R V]
        [inst_8 : AdjointSpace R V] (b0f : V → R^[n * 2]) {b0f' : V → R^[n * 2] × (R^[n * 2] → V)},
        HasRevFDeriv R b0f b0f' →
          HasRevFDeriv R (fun v => unitFst.jitOfFn_1.reads_b0 p0 (b0f v)) fun v =>
            let x := b0f' v;
            let b0v := x.1;
            let b0pb := x.2;
            let x := unitFst.jitOfFn_1.reads_b0.revDeriv p0 b0v;
            let w := x.1;
            let dF := x.2;
            (w, fun dw =>
              let db0 := dF dw;
              let dv := b0pb db0;
              dv)
-/
#guard_msgs in
#check @unitFst.jitOfFn_1.reads_b0.arg_b0.HasRevFDeriv_rule

-- with `r² = a² + b² + eps`: `∂/∂a = (b² + eps) / r³`, `∂/∂b = -a b / r³`. At the rows `(1, 2)`, `(3, 4)`,
-- `eps = 0.5`, `w = (1, -3)`: `4.5 / 5.5^1.5`, `-2 / 5.5^1.5`; `-3 · 16.5 / 25.5^1.5`, `3 · 12 / 25.5^1.5`
/--
info: [0.348874,-0.155055]
[-0.384410,0.279571]
-/
#guard_msgs in
#eval
  let x : Float64^[2, 2] := ⊞ ij => (ij.1.val.toFloat * 2 + ij.2.val.toFloat + 1 : Float)
  (unitFst.revDeriv 0.5 x).2 ⊞[1.0, -3.0]

/-- Every row over its entry of `s`, differentiated in both: a division by a read along the first axis. -/
def normalize {n m : Nat} (x : R^[n, m]) (s : R^[n]) : R^[n, m] :=
  Tensor.ofFnK fun ij => x[ij] / s[ij.1]

autodiff normalize in x s (assuming := (hs : ∀ r : R, 0 < r)) (disch := intros; exact Scalar.ne_zero_of_pos (hs _))

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.normalize.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n m : ℕ} → R^[n, m] → R^[n] → R^[n, m] × (R^[n, m] → R^[n, m] × R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n m} x s =>
  have y₁ := x;
  have y₁ := y₁.reindex ⋯;
  have y₁_1 := s;
  have x := normalize.jitOfFn_1.reads_b0b1.revDeriv y₁ y₁_1;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have x := dF dy;
    have db0 := x.1;
    have db1 := x.2;
    have dx := db0.reindex ⋯;
    (dx, db1))
-/
#guard_msgs in
#print normalize.revDeriv

-- `∂/∂x_{ij} = w_{ij} / sᵢ`, `∂/∂sᵢ = -Σⱼ w_{ij} x_{ij} / sᵢ²`
/--
info: ([0.500000,0.500000]
[0.250000,0.250000], [-0.750000,-0.437500])
-/
#guard_msgs in
#eval
  let x : Float64^[2, 2] := ⊞ ij => (ij.1.val.toFloat * 2 + ij.2.val.toFloat + 1 : Float)
  (normalize.revDeriv x ⊞[2.0, 4.0]).2 (⊞ _ => (1 : Float))

/-! ### The row of the work item in a small tensor, and in a fold -/

/-- The squared norm of every row, with the row gathered into a small tensor. `compile_ofFn` makes the staged
indices `0`, `1`, `2` of the gather integer parameters of the kernel, so the reads are `load x (p + 3 * gid)`:
that they are in the row of the work item is a fact about the site. The literals of the site go back into the
program (`Site/Literals.lean`), where the reads are the block pattern; the launch does not take them as
arguments. -/
def rowNorm2 {n : Nat} (x : R^[n, 3]) : R^[n] :=
  Tensor.ofFnK fun i =>
    let v : SmallTensor R h(3) := ⊞ (k : Fin 3) => x[i, k]
    v.dot v

autodiff rowNorm2 in x

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.rowNorm2.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n, 3] → R^[n] × (R^[n] → R^[n, 3]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  have y₁ := x.reindex ⋯;
  have x := rowNorm2.jitOfFn_1.reads_b0.revDeriv y₁;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db0 := dF dy;
    have dx := db0.reindex ⋯;
    dx)
-/
#guard_msgs in
#print rowNorm2.revDeriv

/--
info: @rowNorm2.jitOfFn_1.reads_b0 : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → [inst_1 : KernelOps R] → R^[n * 3] → R^[n]
-/
#guard_msgs in
#check @rowNorm2.jitOfFn_1.reads_b0

-- the rows `(1, 2, 3)` and `(4, 5, 6)`: the norms `14` and `77`, and `∂/∂x_{ik} = 2 x_{ik} wᵢ`
/--
info: ([14.000000,77.000000], [2.000000,4.000000,6.000000]
[80.000000,100.000000,120.000000])
-/
#guard_msgs in
#eval
  let x : Float64^[2, 3] := ⊞ ij => (ij.1.val.toFloat * 3 + ij.2.val.toFloat + 1 : Float)
  ((rowNorm2.revDeriv x).1, (rowNorm2.revDeriv x).2 ⊞[1.0, 10.0])

/-- The distance of the rows of two tensors, over a positive `eps`: the difference of the rows in a small tensor,
and a square root, whose condition is a premise of the rule (the section above). -/
def rowDist {n : Nat} (eps : R) (x y : R^[n, 3]) : R^[n] :=
  Tensor.ofFnK fun i =>
    let d : SmallTensor R h(3) := ⊞ (k : Fin 3) => x[i, k] - y[i, k]
    ROps.sqrt (d.dot d + eps)

autodiff rowDist in x y (assuming := (hpos : ∀ a : R, 0 < a))
  (disch := intros; first | exact Scalar.ne_zero_of_pos (hpos _) | exact Scalar.sqrt_ne_zero_of_pos (hpos _))

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.rowDist.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R → R^[n, 3] → R^[n, 3] → R^[n] × (R^[n] → R^[n, 3] × R^[n, 3]) :=
fun {R Rs} [RealModelOps R Rs] {n} eps x y =>
  have y₁ := x;
  have y₁ := y₁.reindex ⋯;
  have y₁_1 := y;
  have y₁_2 := y₁_1.reindex ⋯;
  have x := rowDist.jitOfFn_1.reads_b0b1.revDeriv eps y₁ y₁_2;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have x := dF dy;
    have db0 := x.1;
    have db1 := x.2;
    have dx := db0.reindex ⋯;
    have dy := db1.reindex ⋯;
    (dx, dy))
-/
#guard_msgs in
#print rowDist.revDeriv

-- the rows `(1, 2, 3)`, `(4, 5, 6)` against `(0, 1, 2)`: the differences `(1, 1, 1)` and `(4, 4, 4)`, the
-- distances `√3` and `4 √3`, and the unit vectors `±(1, 1, 1) / √3`
/--
info: ([1.732051,6.928203], ([0.577350,0.577350,0.577350]
[0.577350,0.577350,0.577350], [-0.577350,-0.577350,-0.577350]
[-0.577350,-0.577350,-0.577350]))
-/
#guard_msgs in
#eval
  let x : Float64^[2, 3] := ⊞ ij => (ij.1.val.toFloat * 3 + ij.2.val.toFloat + 1 : Float)
  let y : Float64^[2, 3] := ⊞ ij => (ij.2.val.toFloat : Float)
  ((rowDist.revDeriv 0.0 x y).1, (rowDist.revDeriv 0.0 x y).2 ⊞[1.0, 1.0])

/-- The luminance of every pixel: a fold over its channels, differentiated in the weights and in the image. The
fold compiles to a loop with the bounds `0` and `3`, whose reads are `load img ((k + 3 · j) + (3 m) · i)` and
`load w k` at the loop variable `k`. A loop with literal bounds is its iterations, each with its index as a
literal (`Site/Unroll.lean`), and there the reads of the image are the block pattern, and those of the weights
are the entries of a tensor that every item reads (`ReadKind.fixed`: the cotangent of a weight is a sum over the
pixels). -/
def lum {n m : Nat} (w : R^[3]) (img : R^[n, m, 3]) : R^[n, m] :=
  Tensor.ofFnK fun ij => Fin.foldl 3 (fun s (k : Fin 3) => s + w[k] * img[ij.1, ij.2, k]) 0

autodiff lum in w img

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.lum.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n m : ℕ} → R^[3] → R^[n, m, 3] → R^[n, m] × (R^[n, m] → R^[3] × R^[n, m, 3]) :=
fun {R Rs} [RealModelOps R Rs] {n m} w img =>
  have y₁ := w;
  have y₁_1 := img;
  have y₁_2 := y₁_1.reindex ⋯;
  have x := lum.jitOfFn_1.reads_b0b1.revDeriv y₁ y₁_2;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have x := dF dy;
    have db0 := x.1;
    have db1 := x.2;
    have dy := db1.reindex ⋯;
    (db0, dy))
-/
#guard_msgs in
#print lum.revDeriv

-- the pixels `(1, 2, 3)` and `(4, 5, 6)` with the weights `(1, 10, 100)`: `321` and `654`; with the cotangent
-- `(1, 10)`: `∂/∂w = 1 · (1, 2, 3) + 10 · (4, 5, 6)` and `∂/∂img = (w, 10 w)`
/--
info: ([[321.000000,654.000000]], ([41.000000,52.000000,63.000000], [1.000000,10.000000,100.000000]
[10.000000,100.000000,1000.000000]))
-/
#guard_msgs in
#eval
  let x : Float64^[1, 2, 3] := ⊞ ijc => (ijc.2.1.val.toFloat * 3 + ijc.2.2.val.toFloat + 1 : Float)
  let r := lum.revDeriv ⊞[1.0, 10.0, 100.0] x
  (r.1, r.2 (⊞ ij => (10 : Float) ^ ij.2.val.toFloat))

/-- The sum of the squared distances of every point to two centres, differentiated in the centres: two folds, the
centres read at the indices of both. Every item reads all four entries of `C`. -/
def spread {n : Nat} (P : R^[n, 2]) (C : R^[2, 2]) : R^[n] :=
  Tensor.ofFnK fun i =>
    Fin.foldl 2 (fun s (j : Fin 2) =>
      Fin.foldl 2 (fun t (l : Fin 2) => t + (P[i, l] - C[j, l]) * (P[i, l] - C[j, l])) s) 0

autodiff spread in C

/--
info: @spread.jitOfFn_1.reads_b1 : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → [inst_1 : KernelOps R] → R^[n * 2] → R^[2 * 2] → R^[n]
-/
#guard_msgs in
#check @spread.jitOfFn_1.reads_b1

-- the points `(1, 2)`, `(3, 4)` and the centres `(0, 0)`, `(1, 1)`: `5 + 1` and `25 + 13`; with the cotangent
-- `(1, 10)`: `∂/∂C_{jl} = −2 Σᵢ wᵢ (P_{il} − C_{jl})`
/--
info: ([6.000000,38.000000], [-62.000000,-84.000000]
[-40.000000,-62.000000])
-/
#guard_msgs in
#eval
  let P : Float64^[2, 2] := ⊞ ij => (ij.1.val.toFloat * 2 + ij.2.val.toFloat + 1 : Float)
  let C : Float64^[2, 2] := ⊞ ij => (ij.1.val.toFloat : Float)
  ((spread.revDeriv P C).1, (spread.revDeriv P C).2 ⊞[1.0, 10.0])

/-- The squared norm of a row of `x` over that of the row of `y`: two folds and a division by the result of the
second. The condition of the division is a premise of the rule, at the value that the fold computes from the
reads: `0 + v * v + v_1 * v_1 ≠ 0`. -/
def normRatio {n : Nat} (x y : R^[n, 2]) : R^[n] :=
  Tensor.ofFnK fun i =>
    let a := Fin.foldl 2 (fun s (k : Fin 2) => s + x[i, k] * x[i, k]) 0
    let b := Fin.foldl 2 (fun s (k : Fin 2) => s + y[i, k] * y[i, k]) 0
    a / b

autodiff normRatio in x y (assuming := (hpos : ∀ a : R, 0 < a))
  (disch := intros; exact Scalar.ne_zero_of_pos (hpos _))

/--
info: @normRatio.jitOfFn_1.reads_b0b1.arg_b0b1.HasRevFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {n : ℕ}
  [inst_1 : KernelOps R] [inst_2 : ToReal R] [inst_3 : LawfulROps R] [inst_4 : LawfulTensorRingOps Rs R],
  (∀ (v v_1 : R), 0 + v * v + v_1 * v_1 ≠ 0) →
    ∀ {V : Type} [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace R V] [inst_7 : Inner R V]
      [inst_8 : AdjointSpace R V] (b0f b1f : V → R^[n * 2]) {b0f' : V → R^[n * 2] × (R^[n * 2] → V)}
      {b1f' : V → R^[n * 2] × (R^[n * 2] → V → V)},
      HasRevFDeriv R b0f b0f' →
        HasRevFDerivUpdate R b1f b1f' →
          HasRevFDeriv R (fun v => normRatio.jitOfFn_1.reads_b0b1 (b0f v) (b1f v)) fun v =>
            let x := b0f' v;
            let b0v := x.1;
            let b0pb := x.2;
            let x := b1f' v;
            let b1v := x.1;
            let b1pb := x.2;
            let x := normRatio.jitOfFn_1.reads_b0b1.revDeriv b0v b1v;
            let w := x.1;
            let dF := x.2;
            (w, fun dw =>
              let x := dF dw;
              let db0 := x.1;
              let db1 := x.2;
              let dv := b0pb db0;
              let dv := b1pb db1 dv;
              dv)
-/
#guard_msgs in
#check @normRatio.jitOfFn_1.reads_b0b1.arg_b0b1.HasRevFDeriv_rule

-- `x = (1, 2)`, `y = (3, 4)`: `5 / 25`, `∂/∂x = 2 x / 25`, `∂/∂y = −5 · 2 y / 25²`
/-- info: ([0.200000], ([[0.080000,0.160000]], [[-0.048000,-0.064000]])) -/
#guard_msgs in
#eval
  let x : Float64^[1, 2] := ⊞[1.0, 2.0].reindex (J := Fin 1 × Fin 2) (by simp)
  let y : Float64^[1, 2] := ⊞[3.0, 4.0].reindex (J := Fin 1 × Fin 2) (by simp)
  ((normRatio.revDeriv x y).1, (normRatio.revDeriv x y).2 ⊞[1.0])

/-- The squared Frobenius norm of the matrix of every item: two folds, one in the other. After the unrolling the
index of a read is `(b + 2 * a) + 4 * gid` with literals for `a` and `b`; the operations on literals are
evaluated (`Site/FoldInt.lean`), and the read is the entry `b + 2 a` of the row of four. -/
def frob {n : Nat} (x : R^[n, 2, 2]) : R^[n] :=
  Tensor.ofFnK fun i =>
    Fin.foldl 2 (fun s (a : Fin 2) => Fin.foldl 2 (fun t (b : Fin 2) => t + x[i, a, b] * x[i, a, b]) s) 0

autodiff frob in x

-- the matrices `((1, 2), (3, 4))` and `((5, 6), (7, 8))`: `30` and `174`, and `∂/∂x = 2 x w`
/--
info: ([30.000000,174.000000], [2.000000,4.000000]
[6.000000,8.000000]
---
[100.000000,120.000000]
[140.000000,160.000000])
-/
#guard_msgs in
#eval
  let x : Float64^[2, 2, 2] :=
    ⊞ iab => (iab.1.val.toFloat * 4 + iab.2.1.val.toFloat * 2 + iab.2.2.val.toFloat + 1 : Float)
  ((frob.revDeriv x).1, (frob.revDeriv x).2 ⊞[1.0, 10.0])

/-- The two rows of the matrix of every item, each in a small tensor, and their product: the staged index of the
gather and the literal row are both literals of the index of a read. -/
def rowsDot {n : Nat} (x : R^[n, 2, 3]) : R^[n] :=
  Tensor.ofFnK fun i =>
    let r₀ : SmallTensor R h(3) := ⊞ (k : Fin 3) => x[i, 0, k]
    let r₁ : SmallTensor R h(3) := ⊞ (k : Fin 3) => x[i, 1, k]
    r₀.dot r₁

autodiff rowsDot in x

-- the rows `(1, 2, 3)` and `(4, 5, 6)`: `32`, and each row gets the other
/--
info: ([32.000000], [4.000000,5.000000,6.000000]
[1.000000,2.000000,3.000000])
-/
#guard_msgs in
#eval
  let x : Float64^[1, 2, 3] := ⊞ iab => (iab.2.1.val.toFloat * 3 + iab.2.2.val.toFloat + 1 : Float)
  ((rowsDot.revDeriv x).1, (rowsDot.revDeriv x).2 ⊞[1.0])

/-! ### Coefficients -/

/-- A polynomial with its coefficients in a small tensor, differentiated in the coefficients and in the points.
`compile_ofFn` makes a read at a constant index a scalar parameter of the kernel, so the coefficients are three
parameters `p0`, `p1`, `p2` of the launch (the kind `scalar`: every item reads them, and their cotangents are
sums over the items); the engine puts them back into the tensor. -/
def poly {n : Nat} (a : R^[3]) (x : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i => a[0] + a[1] * x[i] + a[2] * x[i] * x[i]

autodiff poly in a x

-- at `a = (1, 2, 3)`, `x = (2, −1)` and the cotangent `(1, 10)`: `Σ w = 11`, `Σ w x = −8`, `Σ w x² = 14` in `a`,
-- and `w (a₁ + 2 a₂ x) = (14, −40)` in `x`
/-- info: ([11.000000,-8.000000,14.000000], [14.000000,-40.000000]) -/
#guard_msgs in
#eval (poly.revDeriv (⊞[1.0, 2.0, 3.0] : Float64^[3]) (⊞[2.0, -1.0] : Float64^[2])).2 ⊞[1.0, 10.0]

/-! ### Sites in sequence -/

/-- Three launches, each reading the result of the one before through a `let`. The certificate of a site that
captures the variable of a `let` is about the value of the `let`, so the body of the `let` depends on the value
and `Simp` does not rewrite in it; the preprocessors reach it through `DataSynth.rewriteBelowLets`. The
derivative is the three derivative launches in sequence and their pullbacks in the opposite order. (A site of such
a sequence that does not depend on the variable stays the launch that it is: `scaled` in
`Site/ModuleExample.lean`.) -/
def chain {n : Nat} (x : R^[n]) : R^[n] :=
  let s : R^[n] := Tensor.ofFnK fun i => x[i] * x[i]
  let t : R^[n] := Tensor.ofFnK fun i => s[i] + x[i]
  Tensor.ofFnK fun i => x[i] * t[i]

autodiff chain in x

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.chain.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] × (R^[n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  let x_1 := chain.jitOfFn_1.launch.arg_b0.revDeriv x;
  let w := x_1.1;
  let dF := x_1.2;
  let x_2 := chain.jitOfFn_2.launch.arg_b0b1.revDeriv w x;
  let w := x_2.1;
  let dF_1 := x_2.2;
  let x := chain.jitOfFn_3.launch.arg_b0b1.revDeriv x w;
  let w := x.1;
  let dF_2 := x.2;
  (w, fun dy =>
    let x := dF_2 dy;
    let db0 := x.1;
    let db1 := x.2;
    let x := dF_1 db1;
    let db0_1 := x.1;
    let db1 := x.2;
    let dv₂ := db0 + db1;
    let db0 := dF db0_1;
    let dv := dv₂ + db0;
    dv)
-/
#guard_msgs in
#print chain.revDeriv

-- `x (x² + x)` has the derivative `3 x² + 2 x`: the pullback of ones, and the tangent in the direction of ones
/-- info: ([5.000000,16.000000,21.000000], [5.000000,16.000000,21.000000]) -/
#guard_msgs in
#eval ((chain.revDeriv (⊞[1.0, 2.0, -3.0] : Float64^[3])).2 ⊞[1.0, 1.0, 1.0],
  (chain.fwdDeriv (⊞[1.0, 2.0, -3.0] : Float64^[3]) ⊞[1.0, 1.0, 1.0]).2)

/-- The same program without the kernel library's preprocessor: every site is its specification, which the
preprocessor of the core library reaches below the `let`s in the same way. -/
def chainSpec {n : Nat} (x : R^[n]) : R^[n] :=
  let s : R^[n] := Tensor.ofFnK fun i => x[i] * x[i]
  let t : R^[n] := Tensor.ofFnK fun i => s[i] + x[i]
  Tensor.ofFnK fun i => x[i] * t[i]

set_option autodiff.kernelSites false in
autodiff chainSpec in x

/-- info: [5.000000,16.000000,21.000000] -/
#guard_msgs in
#eval (chainSpec.revDeriv (⊞[1.0, 2.0, -3.0] : Float64^[3])).2 ⊞[1.0, 1.0, 1.0]

/-! ### Maps -/

/-- `Tensor.map` is a site: its tree is a kernel of the IR (`MapExpr.elemKernel`, `Site/Map.lean`), with the
literal `2` of the function as a parameter. Both modes are launches of the derivative of that kernel. -/
def smooth {n : Nat} (x : R^[n]) : R^[n] :=
  x.map fun v => v * v + 2 * ROps.sin v

autodiff smooth in x

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.smooth.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] × (R^[n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  have x := smooth.map_1.launch.arg_b0.revDeriv 2 x;
  have w := x.1;
  have dF := x.2;
  (w, fun dy =>
    have db0 := dF dy;
    db0)
-/
#guard_msgs in
#print smooth.revDeriv

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.smooth.fwdDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] → R^[n] × R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} x p' =>
  have y := smooth.map_1.launch.arg_b0.fwdDeriv 2 x p';
  y
-/
#guard_msgs in
#print smooth.fwdDeriv

-- `∂/∂xᵢ = (2 xᵢ + 2 cos xᵢ) wᵢ`: at `x = (0, 1, 2)`, `w = (1, 10, 100)` it is `(2, 20 + 20 cos 1, 400 + 200 cos 2)`
/-- info: [2.000000,30.806046,316.770633] -/
#guard_msgs in
#eval (smooth.revDeriv (⊞[0.0, 1.0, 2.0] : Float64^[3])).2 ⊞[1.0, 10.0, 100.0]

/-- `Tensor.zipWith` over matrices with a captured scalar that is differentiated: the launch is over the entries
in storage order, and the scalar is a parameter of the kernel. -/
def damp {n m : Nat} (a : R) (x y : R^[n, m]) : R^[n, m] :=
  x.zipWith (fun u v => a * u * ROps.exp v) y

autodiff damp in a x y

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.damp.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n m : ℕ} → R → R^[n, m] → R^[n, m] → R^[n, m] × (R^[n, m] → R × R^[n, m] × R^[n, m]) :=
fun {R Rs} [RealModelOps R Rs] {n m} a x y =>
  have y₁ := a;
  have y₁_1 := (x, y);
  have x₁ := y₁_1.1;
  have x₁_1 := y₁_1.2;
  have y₁_2 := x₁.reindex ⋯;
  have y₁_3 := x₁_1.reindex ⋯;
  have x := damp.map_2.launch.arg_p0b0b1.revDeriv y₁ y₁_2 y₁_3;
  have w := x.1;
  have dF := x.2;
  have y₁ := w.reindex ⋯;
  (y₁, fun dy =>
    have dw := dy.reindex ⋯;
    have x := dF dw;
    have dp0 := x.1;
    have drest1 := x.2;
    have db0 := drest1.1;
    have db1 := drest1.2;
    have dz := db0.reindex ⋯;
    have dz_1 := db1.reindex ⋯;
    (dp0, dz, dz_1))
-/
#guard_msgs in
#print damp.revDeriv

-- the pullback against the tangent, and against central finite differences
/-- info: (true, true) -/
#guard_msgs in
#eval
  let dotF {I : Type} {nI : Nat} [IndexType I nI] (u v : Tensor Float64 I) : Float64 :=
    (List.finRange nI).foldl (fun s i => s + u[(IndexType.fromFin i : I)] * v[(IndexType.fromFin i : I)]) 0
  let data (seed : Nat) (I : Type) {nI : Nat} [IndexType I nI] : Tensor Float64 I :=
    Tensor.ofFn fun i => (Float.ofNat ((((IndexType.toFin i).val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.0005
  let a : Float64 := 0.7
  let x := data 3 (Fin 4 × Fin 3)
  let y := data 5 (Fin 4 × Fin 3)
  let da : Float64 := -0.3
  let dx := data 7 (Fin 4 × Fin 3)
  let dy := data 11 (Fin 4 × Fin 3)
  let w := data 13 (Fin 4 × Fin 3)
  let h : Float64 := 1e-4
  let (ga, gx, gy) := (damp.revDeriv a x y).2 w
  let rhs := da * ga + dotF dx gx + dotF dy gy
  let shifted (t : Float64) := damp (a + t * da) (Tensor.ofFn fun i => x[i] + t * dx[i]) (Tensor.ofFn fun i => y[i] + t * dy[i])
  let fd := (dotF (shifted h) w - dotF (shifted (-h)) w) / (2 * h)
  (decide (Float.abs (dotF (damp.fwdDeriv a x y (da, dx, dy)).2 w - rhs) < 1e-12), decide (Float.abs (fd - rhs) < 1e-8))

/-- A map of a site: the tensor that the map reads is itself a kernel site, and both are launches. -/
def squash {n : Nat} (x : R^[n, 2]) : R^[n] :=
  (Tensor.ofFnK fun i => x[i, 0] * x[i, 1]).map fun v => ROps.exp v

autodiff squash in x (rules := rev)

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.squash.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n, 2] → R^[n] × (R^[n] → R^[n, 2]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  have y₁ := x.reindex ⋯;
  have x := squash.jitOfFn_1.reads_b0.revDeriv y₁;
  have w := x.1;
  have dF := x.2;
  have x := squash.map_3.launch.arg_b0.revDeriv w;
  have w := x.1;
  have dF_1 := x.2;
  (w, fun dy =>
    have db0 := dF_1 dy;
    have db0 := dF db0;
    have dx := db0.reindex ⋯;
    dx)
-/
#guard_msgs in
#print squash.revDeriv

-- `∂/∂x_{i0} = x_{i1} exp(x_{i0} x_{i1}) wᵢ`: at the rows `(0, 3)`, `(1, 0)` and `w = (1, 10)` it is `((3, 0), (0, 10))`
/--
info: [3.000000,0.000000]
[0.000000,10.000000]
-/
#guard_msgs in
#eval
  let x : Float64^[2, 2] := ⊞ ij => if ij.2.val = 0 then ij.1.val.toFloat else 3 - 3 * ij.1.val.toFloat
  (squash.revDeriv x).2 ⊞[1.0, 10.0]

/-! ### A site that the reverse rules do not cover -/

/-- The product of a matrix with its transpose, entry by entry: the item `(i, j)` reads `x` at `(j, i)`, which is
not one of the recognised reads (`ReadKind`), so reverse mode is the derivative of the specification
`Tensor.ofFn`; forward mode is the launch of the derivative kernel. -/
def symm {n : Nat} (x : R^[n, n]) : R^[n, n] :=
  Tensor.ofFnK fun ij => x[ij] * x[ij.2, ij.1]

set_option autodiff.kernelSites.required false in
autodiff symm in x

/--
info: @[irreducible] def NumLeanADKernel.Site.Example.symm.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n, n] → R^[n, n] × (R^[n, n] → R^[n, n]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  let y₁ :=
    ⊞ i =>
      let y₁ := x[i];
      let y₁_1 := x[(i.2, i.1)];
      let y₁ := y₁ * y₁_1;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl (n * n)
        (fun dx j =>
          let i := fromFin j;
          let y₁ := x[i];
          let y₁_1 := x[(i.2, i.1)];
          let dyi := dy[i];
          let dy₁ := y₁ * dyi;
          let dy₂ := y₁_1 * dyi;
          have dx := dx.set (i.2, i.1) (dx[(i.2, i.1)] + dy₁);
          have dx := dx.set i (dx[i] + dy₂);
          dx)
        0;
    dx)
-/
#guard_msgs in
#print symm.revDeriv

-- `∂/∂x_{ij} = (w_{ij} + w_{ji}) x_{ji}`
/--
info: [2.000000,330.000000]
[220.000000,8000.000000]
-/
#guard_msgs in
#eval
  let x : Float64^[2, 2] := ⊞ ij => (ij.1.val.toFloat * 2 + ij.2.val.toFloat + 1 : Float)
  (symm.revDeriv x).2 (⊞ ij => (10 : Float) ^ (ij.1.val.toFloat * 2 + ij.2.val.toFloat))

end NumLeanADKernel.Site.Example
