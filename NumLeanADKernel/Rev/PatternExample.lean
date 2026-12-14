/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Rev.PatternCommand
import NumLeanADKernel.Rev.Example

/-!
# Forward and reverse mode through access patterns, end to end

Kernels that read other entries than their own, written as access patterns and a local function
(`PatternKernel`), with `kernel_fwd foo in x …` and `kernel_rev foo in x … (computes := h, …)`: the tangent is
one launch of the tangent program; the adjoint is launch A (the cotangents of the slots) and one launch B per
named input (the transposed gather, into the cotangent). Each example has the generated program, the theorem
(the rules, and the engine on a caller where it is used) and a check at `Float64` by the interpreter: against
central finite differences, and the dot-product test `⟪tangent(v), w⟫ = ⟪v, pullback(w)⟫` of reverse mode
against forward mode.

* `quad1`: **a stencil on a line**, `zᵢ = xᵢ² + xᵢ₋₁ xᵢ₊₁`: the gradient of `⟪z, y⟫` through `autodiff`, equal
  to the gradient of the same function written as shifts and an own-index kernel (`Rev/Example.lean`);
* `lap1`: the Laplace operator on a line, `⟪A v, w⟫ = ⟪v, Aᵀ w⟫`, and the pullback in place;
* `slope1`: a local function with a square root and a division, under `0 < eps`: `(assuming := …)` and
  `(smooth := …)`;
* `lap2`, `flux2`: **the five-point stencil on a matrix `R^[ny, nx]`** (the Laplace operator, and the nonlinear
  `(1 + u²) Δu`), and `lap3`: **the seven-point stencil on `R^[nz, ny, nx]`** (the pattern with any number of
  axes, moved to the index type by `Computes.onIndex`);
* `p1Energy`: **a mesh gather through a table**: the energy of every triangle of a mesh from the values at its
  three nodes (the connectivity and its transpose are buffers); its pullback is the assembly of the nodal
  residual;
* `ellMul`: **a sparse matrix in ELL form times a vector, differentiated in the vector and in the values at
  once**: two inputs with two patterns (a table: the columns; the block pattern: the values of a row), launch A
  once and launch B for each; `kernel_rev ellMul in x val`, `in x` and `in val`;
* `react`: **an input read through a stencil next to an input read at the own index** (the identity pattern);
* `grad1`: **several outputs**: the first and the second difference on a line, a tensor `R^[n, 2]`;
* `kernel_fwd`: forward mode of these launches;
* what is refused.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel

namespace NumLeanADKernel.PatternExample

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] {n : Nat}

/-- A deterministic tensor of test data. -/
def data (seed : Nat) (I : Type) {nI : Nat} [IndexType I nI] : Tensor Float64 I :=
  Tensor.ofFn fun i => (Float.ofNat ((((IndexType.toFin i).val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.0005

/-- `∑ aᵢ bᵢ`. -/
def dotF {I : Type} {nI : Nat} [IndexType I nI] (a b : Tensor Float64 I) : Float64 := Id.run do
  let mut s : Float64 := 0
  for i in List.finRange nI do
    s := s + a[(IndexType.fromFin i : I)] * b[(IndexType.fromFin i : I)]
  return s

/-- `max |aᵢ - bᵢ|`. -/
def maxDiff {I : Type} {nI : Nat} [IndexType I nI] (a b : Tensor Float64 I) : Float64 := Id.run do
  let mut s : Float64 := 0
  for i in List.finRange nI do
    let d := Float.abs (a[(IndexType.fromFin i : I)] - b[(IndexType.fromFin i : I)])
    if d > s then s := d
  return s

/-- The directional derivative of `f` at `x` in the direction `v`, by central differences with the step `h`. -/
def fdDir {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ] (f : Tensor Float64 I → Tensor Float64 J)
    (x v : Tensor Float64 I) (h : Float64) : Tensor Float64 J :=
  let a := f (Tensor.ofFn fun i => x[i] + h * v[i])
  let b := f (Tensor.ofFn fun i => x[i] - h * v[i])
  Tensor.ofFn fun i => (a[i] - b[i]) / (2 * h)

/-! ### A stencil on a line -/

/-- The three slots of the point `i` of a line of `n` points (the first parameter) read `i - 1`, `i`, `i + 1`
(nothing beyond the ends). -/
def line3 (ps : List Ty) : AccessPattern { params := .int :: ps, bufs := [] } :=
  AccessPattern.shiftN (d := 1) (fun _ {_} => .param .here) (fun _ {_} => .param .here) 3
    (fun q _ {_} => .litInt ((q.val : Int) - 1))

/-- The pattern `line3` computes the stencil on a line. -/
theorem line3_computes {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (ps : List Ty)
    (n : Nat) (c : Ctx R { params := .int :: ps, bufs := [] }) (hn : c.params.1 = (n : Int)) :
    (line3 ps).Computes (Rel.shift1D n n 3 fun k => (k : Int) - 1) (fun i : Fin n => (IndexType.toFin i).val)
      (fun j : Fin n => (IndexType.toFin j).val) c :=
  AccessPattern.Lemmas.shift1D_computes _ _ 3 _ n n (fun k => (k : Int) - 1) _ (fun _ => hn) (fun _ => hn)
    (fun _ _ _ => rfl)

/-- The local function of the stencil: `v₁² + v₀ v₂` of the three slot values. -/
def quadFn : ElemKernel .real := kernel% (v : real[3]) (n : int) [] =>
  return v[1] * v[1] + v[0] * v[2]

/-- `zᵢ = xᵢ² + xᵢ₋₁ xᵢ₊₁`. -/
def quadK : PatternKernel := .ofReal [.int] [] [line3 []] quadFn.body

/-- The forward launch: one launch that reads `x` at the three points. -/
def quad1 (x : R^[n]) : R^[n] := quadK.run ((n : Int), ()) () (↑x, ()) (Fin n) (Fin n)

kernel_rev quad1 in x (computes := fun _ _ => line3_computes [] n _ rfl)

/--
info: def NumLeanADKernel.PatternExample.quad1.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] → [KernelOps R] → {n : ℕ} → R^[n] → R^[n] × (R^[n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n} x =>
  (quad1 x, fun w =>
    let A :=
      quadK.slotBufTape quad1.revTape (↑n, ()) () (AnyBuf.ofTensor x, ()) w (Fin n) (quadK.tapeK quad1.revTape).toKernel
        ⋯;
    quadK.gather (quadK.patAt 0) (quadK.off 0) (↑n, ()) () A 0 (quadK.gatherT (quadK.patAt 0) (quadK.off 0)).toKernel ⋯)
-/
#guard_msgs in
#print quad1.revDeriv

/--
info: def NumLeanADKernel.PatternExample.quad1.fwdDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] → [KernelOps R] → {n : ℕ} → R^[n] → R^[n] → R^[n] × R^[n] :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n} x dx =>
  (quad1 x,
    quadK.tanRun quad1.fwdRules allActive (↑n, ()) () (AnyBuf.ofTensor x, ()) (AnyBuf.ofTensor dx, ()) (Fin n) (Fin n) ⋯
      (quadK.tanK quad1.fwdRules).toKernel ⋯)
-/
#guard_msgs in
#print quad1.fwdDeriv

/--
info: NumLeanADKernel.PatternExample.quad1.arg_x.HasFwdFDeriv_rule {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n : ℕ} [inst : ToReal R]
  [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R] {V : Type} [NormedAddCommGroup V] [NormedSpace R V]
  (xf : V → R^[n]) {xf' : V → V → R^[n] × R^[n]} (xh : HasFwdFDeriv R xf xf') :
  HasFwdFDeriv R (fun v => quad1 (xf v)) fun v dv =>
    let x := xf' v dv;
    let xv := x.1;
    let dx := x.2;
    quad1.fwdDeriv xv dx
-/
#guard_msgs in
#check quad1.arg_x.HasFwdFDeriv_rule

/--
info: NumLeanADKernel.PatternExample.quad1.arg_x.HasRevFDeriv_uncurried {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n : ℕ} [inst : ToReal R]
  [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R] :
  HasRevFDeriv R (fun p => quad1 p) fun p => quad1.revDeriv p
-/
#guard_msgs in
#check quad1.arg_x.HasRevFDeriv_uncurried

/--
info: NumLeanADKernel.PatternExample.quad1.arg_x.HasRevFDerivUpdate_inPlace {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n : ℕ} [inst : ToReal R]
  [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R] :
  HasRevFDerivUpdate R (fun p => quad1 p) fun p => (quad1 p, fun w dp => quad1.pullbackInto p w dp)
-/
#guard_msgs in
#check quad1.arg_x.HasRevFDerivUpdate_inPlace

/--
info: 'NumLeanADKernel.PatternExample.quad1.arg_x.HasRevFDerivUpdate_inPlace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quad1.arg_x.HasRevFDerivUpdate_inPlace

-- the value and the pullback at the cotangent of all ones, at `x = (1, 2, 3, 4)`:
-- `z = (1, 7, 17, 16)` and `2 xⱼ + xⱼ₊₂ + xⱼ₋₂ = (5, 8, 7, 10)`
/-- info: ([1.000000,7.000000,17.000000,16.000000], [5.000000,8.000000,7.000000,10.000000]) -/
#guard_msgs in
#eval
  let r := quad1.revDeriv (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[4])
  (r.1, r.2 (⊞ _ => (1 : Float)))

-- the tangent in the direction of all ones at the same point: `2 xᵢ + xᵢ₋₁ + xᵢ₊₁` inside, `2 xᵢ` at the two
-- ends (a product with a slot that reads nothing has no tangent)
/-- info: ([1.000000,7.000000,17.000000,16.000000], [2.000000,8.000000,12.000000,8.000000]) -/
#guard_msgs in
#eval quad1.fwdDeriv (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[4]) (⊞ _ => (1 : Float))

-- the slot buffer of launch A at the same point: the item `i` stores `(xᵢ₊₁, 2 xᵢ, xᵢ₋₁) wᵢ`
/--
info: [2.000000,2.000000,0.000000,3.000000,4.000000,1.000000,4.000000,6.000000,2.000000,0.000000,8.000000,3.000000]
-/
#guard_msgs in
#eval quadK.slotBuf [] allActive ((4 : Int), ()) () (↑(⊞ i => (i.val.toFloat + 1 : Float) : Float64^[4]), ())
  (⊞ _ => (1 : Float) : Float64^[4]) (Fin 4)

/-- `⟪z, y⟫` for the stencil. -/
def quadLoss (x y : R^[n]) : R := (quad1 x).dot y

autodiff quadLoss in x (rules := rev)

-- the gradient through the engine, and the same function written as shifts and an own-index kernel
-- (`RevExample.stencilLoss`): `(41, (5, 8, 7, 10))` both
/--
info: ((41.000000, [5.000000,8.000000,7.000000,10.000000]), (41.000000, [5.000000,8.000000,7.000000,10.000000]))
-/
#guard_msgs in
#eval
  let x : Float64^[4] := ⊞ i => (i.val.toFloat + 1 : Float)
  let y : Float64^[4] := ⊞ _ => (1 : Float)
  let r := quadLoss.revDeriv x y
  let s := RevExample.stencilLoss.revDeriv x y
  ((r.1, r.2 1), (s.1, s.2 1))

-- against central finite differences, on 37 points; and the dot-product test of the pullback against the tangent
/-- info: (true, true) -/
#guard_msgs in
#eval
  let x := data 3 (Fin 37)
  let v := data 5 (Fin 37)
  let w := data 7 (Fin 37)
  let rhs := dotF v ((quad1.revDeriv x).2 w)
  (decide (Float.abs (dotF (fdDir (fun x => quad1 x) x v 1e-4) w - rhs) < 1e-9),
    decide (Float.abs (dotF (quad1.fwdDeriv x v).2 w - rhs) < 1e-12))

/-! ### The Laplace operator on a line -/

/-- `v₀ - 2 v₁ + v₂`. -/
def lap1Fn : ElemKernel .real := kernel% (v : real[3]) (n : int) [] =>
  return v[0] - 2.0 * v[1] + v[2]

/-- The three-point Laplace operator on a line of `n` points (zero beyond the ends). -/
def lap1K : PatternKernel := .ofReal [.int] [] [line3 []] lap1Fn.body

/-- `A x` for the Laplace operator on a line. -/
def lap1 (x : R^[n]) : R^[n] := lap1K.run ((n : Int), ()) () (↑x, ()) (Fin n) (Fin n)

kernel_rev lap1 in x (computes := fun _ _ => line3_computes [] n _ rfl)

-- the operator is symmetric: its pullback at `w` is `A w`
/-- info: ([0.000000,0.000000,0.000000,0.000000,-6.000000], [0.000000,0.000000,0.000000,0.000000,-6.000000]) -/
#guard_msgs in
#eval
  let w : Float64^[5] := ⊞ i => (i.val.toFloat + 1 : Float)
  ((lap1.revDeriv (0 : Float64^[5])).2 w, lap1 w)

-- `⟪A v, w⟫ = ⟪v, Aᵀ w⟫`, and the pullback accumulated into a cotangent in place: `dx + Aᵀ w`
/-- info: (true, true) -/
#guard_msgs in
#eval
  let x := data 1 (Fin 50)
  let v := data 2 (Fin 50)
  let w := data 3 (Fin 50)
  let dx := data 4 (Fin 50)
  let g := (lap1.revDeriv x).2 w
  let lhs := dotF (lap1 v) w
  let rhs := dotF v g
  (decide (Float.abs (lhs - rhs) < 1e-12),
    decide (maxDiff (lap1.pullbackInto x w dx) (Tensor.ofFn fun i => dx[i] + g[i]) < 1e-15))

/-! ### Under a condition on the inputs -/

/-- `(v₂ - v₀) / sqrt(v₁² + eps)`: a square root and a division at slot values. -/
def slopeFn : ElemKernel .real := kernel% (v : real[3]) (n : int) (eps : real) [] =>
  return (v[2] - v[0]) / sqrt(v[1] * v[1] + eps)

/-- `(xᵢ₊₁ - xᵢ₋₁) / sqrt(xᵢ² + eps)` on a line of `n` points. -/
def slopeK : PatternKernel := .ofReal [.int, .real] [] [line3 [.real]] slopeFn.body

/-- The local function of `slopeK` is smooth at all slot values when `eps` is positive: the argument of the
square root and the divisor are not zero. -/
theorem slopeK_smooth {R : Type} [ROps R] [ToReal R] [LawfulROps R] {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] (rules : List PrimRule) (c : Ctx R slopeK.base) (heps : 0 < c.params.2.1)
    (V : SmallTensor R h(slopeK.slots)) : slopeK.SmoothAt rules allActive c V := by
  intro k d o
  show Stmt.Smooth (slopeK.tanSMap rules) allActive c slopeK.tanMap
    (slopeFn.body.vec1.toAssign slopeK.localSubst (.there .here)) _
  simp only [slopeFn, Body.vec1, Body.mapRet, Body.toAssign, Stmt.Smooth, Expr.subst, Expr.substWith, Subst.under,
    Expr.rename, Subst.id, Expr.Smooth, RUn.SmoothAt,
    RBin.SmoothAt, and_true, implies_true, Expr.eval]
  have key : ∀ y : R, 0 < toReal (y * y + c.params.2.1) := fun y => by
    rw [LawfulRCOps.toReal_add (K := R), LawfulROps.toReal_mul]
    have he : 0 < toReal c.params.2.1 := by
      have := (Lemmas.lt_iff_toReal 0 c.params.2.1).mp heps
      rwa [Lemmas.toReal_zero] at this
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) he
  refine fun _ => ⟨⟨?_, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩,
      fun _ => NumLeanAD.Scalar.ne_zero_of_toReal_pos (key _)⟩,
    fun _ => NumLeanAD.Scalar.ne_zero_of_toReal_pos (by
      show 0 < toReal (ROps.sqrt _)
      rw [LawfulROps.toReal_sqrt]
      exact Real.sqrt_pos.mpr (key _))⟩
  -- the slot array (a slice of the slot values) and the parameter `eps` are smooth
  all_goals first | exact trivial | exact fun _ => ⟨trivial, trivial⟩

/-- The forward launch. -/
def slope1 (eps : R) (x : R^[n]) : R^[n] := slopeK.run ((n : Int), eps, ()) () (↑x, ()) (Fin n) (Fin n)

kernel_rev slope1 in x (computes := fun _ _ => line3_computes [.real] n _ rfl)
  (assuming := (heps : 0 < eps)) (smooth := fun _ => slopeK_smooth _ _ heps _)

/--
info: NumLeanADKernel.PatternExample.slope1.arg_x.HasRevFDeriv_uncurried {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n : ℕ} (eps : R) [inst : ToReal R]
  [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R] (heps : 0 < eps) :
  HasRevFDeriv R (fun p => slope1 eps p) fun p => slope1.revDeriv eps p
-/
#guard_msgs in
#check slope1.arg_x.HasRevFDeriv_uncurried

-- against central finite differences, and the dot-product test against the tangent
/-- info: (true, true) -/
#guard_msgs in
#eval
  let x := data 43 (Fin 29)
  let v := data 47 (Fin 29)
  let w := data 53 (Fin 29)
  let rhs := dotF v ((slope1.revDeriv 0.25 x).2 w)
  (decide (Float.abs (dotF (fdDir (fun x => slope1 0.25 x) x v 1e-5) w - rhs) < 1e-8),
    decide (Float.abs (dotF (slope1.fwdDeriv 0.25 x v).2 w - rhs) < 1e-12))

/-! ### The Laplace operator on a matrix, and on a tensor with three axes -/

/-- The offsets of the five points: the point, the rows above and below, the columns left and right. -/
def star5 (k : Nat) : Int × Int :=
  match k with
  | 0 => (0, 0)
  | 1 => (-1, 0)
  | 2 => (1, 0)
  | 3 => (0, -1)
  | _ => (0, 1)

/-- The five-point pattern on the grid `ny x nx` (the two parameters). -/
def star5Pat : AccessPattern { params := [.int, .int], bufs := [] } :=
  AccessPattern.shift2 (fun {_} => .param .here) (fun {_} => .param (.there .here)) (fun {_} => .param .here)
    (fun {_} => .param (.there .here)) 5 (fun q {_} => .litInt (star5 q.val).1) (fun q {_} => .litInt (star5 q.val).2)

/-- The five-point pattern computes the stencil of the five points between the indices of two matrices
`R^[ny, nx]`. -/
theorem star5_computes {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (ny nx : Nat)
    (i : Nat) (od : List Nat) :
    star5Pat.Computes (R := R) (Rel.shift2 ny nx ny nx 5 star5)
      (fun i : Fin ny × Fin nx => (IndexType.toFin i).val) (fun j : Fin ny × Fin nx => (IndexType.toFin j).val)
      { params := ((ny : Int), (nx : Int), ()), bufs := (), gid := i, odims := od } :=
  AccessPattern.Lemmas.shift2_computes_toFin _ _ _ _ 5 _ _ ny nx ny nx star5 _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- `v₁ + v₂ + v₃ + v₄ - 4 v₀`. -/
def lap2Fn : ElemKernel .real := kernel% (v : real[5]) (ny nx : int) [] =>
  return v[1] + v[2] + v[3] + v[4] - 4.0 * v[0]

/-- The five-point Laplace operator on the grid (zero beyond the boundary). -/
def lap2K : PatternKernel := .ofReal [.int, .int] [] [star5Pat] lap2Fn.body

/-- `A u` for the Laplace operator on a matrix `R^[ny, nx]`: the launch is over the two axes of the matrix. -/
def lap2 (ny nx : Nat) (u : R^[ny, nx]) : R^[ny, nx] :=
  lap2K.run ((ny : Int), (nx : Int), ()) () (↑u, ()) (Fin ny × Fin nx) (Fin ny × Fin nx)

kernel_rev lap2 in u (computes := fun i od => star5_computes ny nx i od)

/--
info: def NumLeanADKernel.PatternExample.lap2.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] →
        [KernelOps R] → (ny nx : ℕ) → R^[ny, nx] → R^[ny, nx] × (R^[ny, nx] → R^[ny, nx]) :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] ny nx u =>
  (lap2 ny nx u, fun w =>
    let A :=
      lap2K.slotBufTape lap2.revTape (↑ny, ↑nx, ()) () (AnyBuf.ofTensor u, ()) w (Fin ny × Fin nx)
        (lap2K.tapeK lap2.revTape).toKernel ⋯;
    lap2K.gather (lap2K.patAt 0) (lap2K.off 0) (↑ny, ↑nx, ()) () A 0
      (lap2K.gatherT (lap2K.patAt 0) (lap2K.off 0)).toKernel ⋯)
-/
#guard_msgs in
#print lap2.revDeriv

-- the pullback of the unit cotangent at the node `(1, 1)` of a grid `3 x 4`: the five points of the node
/--
info: [0.000000,1.000000,0.000000,0.000000]
[1.000000,-4.000000,1.000000,0.000000]
[0.000000,1.000000,0.000000,0.000000]
-/
#guard_msgs in
#eval (lap2.revDeriv 3 4 (0 : Float64^[3, 4])).2
  (⊞ (i : Fin 3) (j : Fin 4) => if i.val = 1 ∧ j.val = 1 then (1 : Float) else 0)

-- `⟪A v, w⟫ = ⟪v, Aᵀ w⟫` on a grid `7 x 9`, the symmetry `Aᵀ w = A w`, and the tangent `A v` (the operator is
-- linear)
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let v := data 2 (Fin 7 × Fin 9)
  let w := data 3 (Fin 7 × Fin 9)
  let g := (lap2.revDeriv 7 9 (0 : Float64^[7, 9])).2 w
  (decide (Float.abs (dotF (lap2 7 9 v) w - dotF v g) < 1e-12), decide (maxDiff g (lap2 7 9 w) < 1e-12),
    decide (maxDiff (lap2.fwdDeriv 7 9 (0 : Float64^[7, 9]) v).2 (lap2 7 9 v) < 1e-15))

/-- `(1 + v₀²) (v₁ + v₂ + v₃ + v₄ - 4 v₀)`. -/
def flux2Fn : ElemKernel .real := kernel% (v : real[5]) (ny nx : int) [] =>
  let lap := v[1] + v[2] + v[3] + v[4] - 4.0 * v[0]
  return (1.0 + v[0] * v[0]) * lap

/-- A nonlinear stencil on the grid: `(1 + u²) Δu`. -/
def flux2K : PatternKernel := .ofReal [.int, .int] [] [star5Pat] flux2Fn.body

/-- `(1 + u²) Δu` on a matrix `R^[ny, nx]`. -/
def flux2 (ny nx : Nat) (u : R^[ny, nx]) : R^[ny, nx] :=
  flux2K.run ((ny : Int), (nx : Int), ()) () (↑u, ()) (Fin ny × Fin nx) (Fin ny × Fin nx)

kernel_rev flux2 in u (computes := fun i od => star5_computes ny nx i od)

/-- `‖(1 + u²) Δu‖²`. -/
def flux2Loss (ny nx : Nat) (u : R^[ny, nx]) : R := (flux2 ny nx u).dot (flux2 ny nx u)

autodiff flux2Loss in u (rules := rev)

-- the pullback against central finite differences of the launch, the dot-product test against the tangent, and
-- the gradient of the loss through the engine against the pullback at `2 z`
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let u := data 11 (Fin 6 × Fin 5)
  let v := data 13 (Fin 6 × Fin 5)
  let w := data 17 (Fin 6 × Fin 5)
  let r := flux2.revDeriv 6 5 u
  let rhs := dotF v (r.2 w)
  let g := (flux2Loss.revDeriv 6 5 u).2 1
  (decide (Float.abs (dotF (fdDir (fun u => flux2 6 5 u) u v 1e-5) w - rhs) < 1e-8),
    decide (Float.abs (dotF (flux2.fwdDeriv 6 5 u v).2 w - rhs) < 1e-12),
    decide (maxDiff g (r.2 (Tensor.ofFn fun i => 2 * r.1[i])) < 1e-12))

/-- Three values as a family over the three axes. -/
def tri {α : Sort u} (z y x : α) : Fin 3 → α
  | ⟨0, _⟩ => z
  | ⟨1, _⟩ => y
  | ⟨_ + 2, _⟩ => x

/-- The offsets of the seven points: the point and its two neighbours along every axis. -/
def star7 (k : Nat) : Fin 3 → Int :=
  match k with
  | 0 => tri 0 0 0
  | 1 => tri (-1) 0 0
  | 2 => tri 1 0 0
  | 3 => tri 0 (-1) 0
  | 4 => tri 0 1 0
  | 5 => tri 0 0 (-1)
  | _ => tri 0 0 1

/-- The seven-point pattern on the grid `nz x ny x nx` (the three parameters): the grid shift with three
axes. -/
def star7Pat : AccessPattern { params := [.int, .int, .int], bufs := [] } :=
  AccessPattern.shiftN (d := 3)
    (tri (α := IntExpr _) (fun {_} => .param .here) (fun {_} => .param (.there .here))
      (fun {_} => .param (.there (.there .here))))
    (tri (α := IntExpr _) (fun {_} => .param .here) (fun {_} => .param (.there .here))
      (fun {_} => .param (.there (.there .here))))
    7 (fun q a {_} => .litInt (star7 q.val a))

/-- The seven-point pattern computes the stencil of the seven points between the indices of two tensors
`R^[nz, ny, nx]`: the pattern on row-major positions (`shiftNFlat_computes`), moved to the index type
(`Computes.onIndex`). -/
theorem star7_computes {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (nz ny nx : Nat) (i : Nat) (od : List Nat) :
    star7Pat.Computes (R := R)
      ((Rel.shiftNFlat (tri nz ny nx) (tri nz ny nx) 7 star7).onIndex (Fin nz × Fin ny × Fin nx)
        (Fin nz × Fin ny × Fin nx) (by simp [Rel.sizeN, tri, Fin.last]; ring) (by simp [Rel.sizeN, tri, Fin.last]; ring))
      (fun i : Fin nz × Fin ny × Fin nx => (IndexType.toFin i).val)
      (fun j : Fin nz × Fin ny × Fin nx => (IndexType.toFin j).val)
      { params := ((nz : Int), (ny : Int), (nx : Int), ()), bufs := (), gid := i, odims := od } :=
  AccessPattern.Lemmas.Computes.onIndex
    (AccessPattern.Lemmas.shiftNFlat_computes _ _ 7 _ (tri nz ny nx) (tri nz ny nx) star7 _
      (fun a _ _ => by rcases a with ⟨_ | _ | _ | a, ha⟩ <;> rfl)
      (fun a _ _ => by rcases a with ⟨_ | _ | _ | a, ha⟩ <;> rfl)
      (fun _ _ _ _ => rfl)) _ _ _ _

/-- `v₁ + … + v₆ - 6 v₀`. -/
def lap3Fn : ElemKernel .real := kernel% (v : real[7]) (nz ny nx : int) [] =>
  return v[1] + v[2] + v[3] + v[4] + v[5] + v[6] - 6.0 * v[0]

/-- The seven-point Laplace operator. -/
def lap3K : PatternKernel := .ofReal [.int, .int, .int] [] [star7Pat] lap3Fn.body

/-- `A u` for the Laplace operator on a tensor `R^[nz, ny, nx]`: the launch is over its three axes. -/
def lap3 (nz ny nx : Nat) (u : R^[nz, ny, nx]) : R^[nz, ny, nx] :=
  lap3K.run ((nz : Int), (ny : Int), (nx : Int), ()) () (↑u, ()) (Fin nz × Fin ny × Fin nx)
    (Fin nz × Fin ny × Fin nx)

kernel_rev lap3 in u (computes := fun i od => star7_computes nz ny nx i od)

-- the value at the unit tensor of the node `(1, 2, 1)` of a grid `3 x 4 x 2` is `-6` at the node and `1` at its
-- five neighbours (the sixth is outside): the sum is `-1`; `⟪A v, w⟫ = ⟪v, Aᵀ w⟫`; and the symmetry `Aᵀ w = A w`
/-- info: (-1.000000, true, true) -/
#guard_msgs in
#eval
  let e : Float64^[3, 4, 2] := ⊞ (i : Fin 3) (j : Fin 4) (k : Fin 2) =>
    if i.val = 1 ∧ j.val = 2 ∧ k.val = 1 then (1 : Float) else 0
  let ones : Float64^[3, 4, 2] := ⊞ (_ : Fin 3) (_ : Fin 4) (_ : Fin 2) => (1 : Float)
  let v := data 2 (Fin 3 × Fin 4 × Fin 2)
  let w := data 3 (Fin 3 × Fin 4 × Fin 2)
  let g := (lap3.revDeriv 3 4 2 (0 : Float64^[3, 4, 2])).2 w
  (dotF (lap3 3 4 2 e) ones, decide (Float.abs (dotF (lap3 3 4 2 v) w - dotF v g) < 1e-12),
    decide (maxDiff g (lap3 3 4 2 w) < 1e-12))

/-! ### A mesh gather through a table -/

/-- The energy of a triangle from the values at its three nodes: `½ a ((v₁ - v₀)² + (v₂ - v₀)²)`, with the
coefficient `a` of the triangle. -/
def p1Fn : ElemKernel .real := kernel% (v : real[3]) (m n : int) [a, conn : int, ptr : int, items : int] =>
  let d1 := v[1] - v[0]
  let d2 := v[2] - v[0]
  return 0.5 * a[gid] * (d1 * d1 + d2 * d2)

/-- The table pattern with three slots: the parameters are the numbers of items and of sources; the buffers
`pre` are in front of the connectivity and of its transpose (the pointer and the items). -/
def table3 (pre : List Ty) : AccessPattern { params := [.int, .int], bufs := pre ++ [.int, .int, .int] } :=
  AccessPattern.table 3 (fun {_} => .param .here) (fun {_} => .param (.there .here)) (Var.inr pre .here)
    (Var.inr pre (.there .here)) (Var.inr pre (.there (.there .here)))

/-- The energies of the triangles of a mesh: the triangle `i` reads the values at its nodes `conn[i, k]`. The
buffers are the coefficients, the connectivity, and its transpose. -/
def p1K : PatternKernel := .ofReal [.int, .int] [.real, .int, .int, .int] [table3 [.real]] p1Fn.body

/-- The energies of the triangles of the mesh `t` at the nodal values `u`. -/
def p1Energy (t : Table) (a : R^[t.m]) (connB ptrB itemsB : AnyBuf R .int) (u : R^[t.n]) : R^[t.m] :=
  p1K.run ((t.m : Int), (t.n : Int), ()) (↑a, connB, ptrB, itemsB, ()) (↑u, ()) (Fin t.m) (Fin t.m)

kernel_rev p1Energy in u
  (computes := fun _ _ => AccessPattern.Lemmas.table_computes_of_slots t ht 3 hs hc hp hi _ _ _ _ _ _
    (fun _ => rfl) (fun _ => rfl) rfl rfl rfl)
  (assuming := (ht : t.check = true) (hs : t.s = 3) (hc : t.connBuf? = some connB) (hp : t.ptrBuf? = some ptrB)
    (hi : t.itemsBuf? = some itemsB))

/-- A strip of `2 q` triangles on `2 (q + 1)` nodes, with one slot of every seventh triangle empty (`-1`). -/
def stripMesh (q : Nat) : Table :=
  Table.transpose (2 * q) 3 (2 * (q + 1)) <| Array.ofFn fun p : Fin (2 * q * 3) =>
    let e := p.val / 3
    let k := p.val % 3
    let c := e / 2
    -- the nodes `2 c, 2 c + 1` of the column `c` and `2 c + 2, 2 c + 3` of the next
    let node := if e % 2 == 0 then #[2 * c, 2 * c + 2, 2 * c + 1][k]! else #[2 * c + 1, 2 * c + 2, 2 * c + 3][k]!
    if e % 7 == 6 && k == 2 then -1 else Int32.ofNat node

-- the table passes its check; the pullback (the assembly of the nodal residual from the triangles) against
-- central finite differences; against the forward launch for the energy `∑ eᵢ`, which is quadratic:
-- `⟪∇E(u), u⟫ = 2 E(u)`; and the dot-product test against the tangent
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let t := stripMesh 9
  match t.connBuf? (R := Float64), t.ptrBuf? (R := Float64), t.itemsBuf? (R := Float64) with
  | some c, some p, some it =>
    let a : Float64^[t.m] := Tensor.ofFn fun i => 1.0 + 0.1 * i.val.toFloat
    let u := data 19 (Fin t.n)
    let v := data 23 (Fin t.n)
    let w := data 29 (Fin t.m)
    let r := p1Energy.revDeriv t a c p it u
    let lhs := dotF (fdDir (fun u => p1Energy t a c p it u) u v 1e-4) w
    let rhs := dotF v (r.2 w)
    let ones : Float64^[t.m] := Tensor.ofFn fun _ => 1
    (t.check, decide (Float.abs (lhs - rhs) < 1e-9),
      decide (Float.abs (dotF (r.2 ones) u - 2 * dotF r.1 ones) < 1e-12),
      decide (Float.abs (dotF (p1Energy.fwdDeriv t a c p it u v).2 w - rhs) < 1e-12))
  | _, _, _ => (false, false, false, false)

/-! ### A sparse matrix in ELL form times a vector, in the vector and in the values at once -/

/-- A row of the product, from the entries of the vector at the three columns of the row (the first slot array)
and the three values of the row (the second): `∑ₖ aₖ xₖ`. -/
def ellFn : ElemKernel .real :=
  kernel% (xv : real[3]) (av : real[3]) (m n : int) [col : int, ptr : int, items : int] =>
    return av[0] * xv[0] + av[1] * xv[1] + av[2] * xv[2]

/-- `A x` for a matrix in ELL form with three entries per row, **with the vector and the values of the matrix
both differentiated inputs**: the row `i` reads `x` at its columns `col[i, k]` (a table; `-1` for an entry that
is not there) and its three values `val[i * 3 + k]` (the block pattern). -/
def ellK : PatternKernel := .ofReal [.int, .int] [.int, .int, .int] [table3 [], AccessPattern.block _ 3] ellFn.body

/-- `A x`: `t` is the table of the columns with its transpose. -/
def ellMul (t : Table) (colB ptrB itemsB : AnyBuf R .int) (x : R^[t.n]) (val : R^[t.m * 3]) : R^[t.m] :=
  ellK.run ((t.m : Int), (t.n : Int), ()) (colB, ptrB, itemsB, ()) (↑x, ↑val, ()) (Fin t.m) (Fin t.m)

kernel_rev ellMul in x val
  (computes := fun _ _ => AccessPattern.Lemmas.table_computes_of_slots t ht 3 hs hc hp hi _ _ _ _ _ _
    (fun _ => rfl) (fun _ => rfl) rfl rfl rfl, fun _ _ => AccessPattern.Lemmas.block_computes t.m 3 _)
  (assuming := (ht : t.check = true) (hs : t.s = 3) (hc : t.connBuf? = some colB) (hp : t.ptrBuf? = some ptrB)
    (hi : t.itemsBuf? = some itemsB))

-- launch A once, then launch B over the entries of `x` and launch B over the entries of `val`
/--
info: def NumLeanADKernel.PatternExample.ellMul.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] →
        [KernelOps R] →
          (t : Table) →
            AnyBuf R Ty.int →
              AnyBuf R Ty.int → AnyBuf R Ty.int → R^[t.n] → R^[t.m * 3] → R^[t.m] × (R^[t.m] → R^[t.n] × R^[t.m * 3]) :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] t colB ptrB itemsB x val =>
  (ellMul t colB ptrB itemsB x val, fun w =>
    let A :=
      ellK.slotBufTape ellMul.revTape (↑t.m, ↑t.n, ()) (colB, ptrB, itemsB, ())
        (AnyBuf.ofTensor x, AnyBuf.ofTensor val, ()) w (Fin t.m) (ellK.tapeK ellMul.revTape).toKernel ⋯;
    (ellK.gather (ellK.patAt 0) (ellK.off 0) (↑t.m, ↑t.n, ()) (colB, ptrB, itemsB, ()) A 0
        (ellK.gatherT (ellK.patAt 0) (ellK.off 0)).toKernel ⋯,
      ellK.gather (ellK.patAt 1) (ellK.off 1) (↑t.m, ↑t.n, ()) (colB, ptrB, itemsB, ()) A 0
        (ellK.gatherT (ellK.patAt 1) (ellK.off 1)).toKernel ⋯))
-/
#guard_msgs in
#print ellMul.revDeriv

/--
info: def NumLeanADKernel.PatternExample.ellMul.fwdDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] →
        [KernelOps R] →
          (t : Table) →
            AnyBuf R Ty.int →
              AnyBuf R Ty.int → AnyBuf R Ty.int → R^[t.n] → R^[t.m * 3] → R^[t.n] → R^[t.m * 3] → R^[t.m] × R^[t.m] :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] t colB ptrB itemsB x val dx dval =>
  (ellMul t colB ptrB itemsB x val,
    ellK.tanRun ellMul.fwdRules allActive (↑t.m, ↑t.n, ()) (colB, ptrB, itemsB, ())
      (AnyBuf.ofTensor x, AnyBuf.ofTensor val, ()) (AnyBuf.ofTensor dx, AnyBuf.ofTensor dval, ()) (Fin t.m) (Fin t.m) ⋯
      (ellK.tanK ellMul.fwdRules).toKernel ⋯)
-/
#guard_msgs in
#print ellMul.fwdDeriv

/--
info: NumLeanADKernel.PatternExample.ellMul.arg_xval.HasRevFDeriv_uncurried {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] (t : Table)
  (colB ptrB itemsB : AnyBuf R Ty.int) [inst : ToReal R] [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R]
  (ht : t.check = true) (hs : t.s = 3) (hc : t.connBuf? = some colB) (hp : t.ptrBuf? = some ptrB)
  (hi : t.itemsBuf? = some itemsB) :
  HasRevFDeriv R (fun p => ellMul t colB ptrB itemsB p.1 p.2) fun p => ellMul.revDeriv t colB ptrB itemsB p.1 p.2
-/
#guard_msgs in
#check ellMul.arg_xval.HasRevFDeriv_uncurried

/--
info: NumLeanADKernel.PatternExample.ellMul.arg_xval.HasRevFDerivUpdate_inPlace {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] (t : Table)
  (colB ptrB itemsB : AnyBuf R Ty.int) [inst : ToReal R] [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R]
  (ht : t.check = true) (hs : t.s = 3) (hc : t.connBuf? = some colB) (hp : t.ptrBuf? = some ptrB)
  (hi : t.itemsBuf? = some itemsB) :
  HasRevFDerivUpdate R (fun p => ellMul t colB ptrB itemsB p.1 p.2) fun p =>
    (ellMul t colB ptrB itemsB p.1 p.2, fun w dp => ellMul.pullbackInto t colB ptrB itemsB p.1 p.2 w dp.1 dp.2)
-/
#guard_msgs in
#check ellMul.arg_xval.HasRevFDerivUpdate_inPlace

/--
info: NumLeanADKernel.PatternExample.ellMul.arg_xval.HasRevFDeriv_rule {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] (t : Table)
  (colB ptrB itemsB : AnyBuf R Ty.int) [inst : ToReal R] [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R]
  (ht : t.check = true) (hs : t.s = 3) (hc : t.connBuf? = some colB) (hp : t.ptrBuf? = some ptrB)
  (hi : t.itemsBuf? = some itemsB) {V : Type} [NormedAddCommGroup V] [NormedSpace R V] [Inner R V] [AdjointSpace R V]
  (xf : V → R^[t.n]) (valf : V → R^[t.m * 3]) {xf' : V → R^[t.n] × (R^[t.n] → V)}
  {valf' : V → R^[t.m * 3] × (R^[t.m * 3] → V → V)} (xh : HasRevFDeriv R xf xf')
  (valh : HasRevFDerivUpdate R valf valf') :
  HasRevFDeriv R (fun v => ellMul t colB ptrB itemsB (xf v) (valf v)) fun v =>
    let x := xf' v;
    let xv := x.1;
    let xpb := x.2;
    let x := valf' v;
    let valv := x.1;
    let valpb := x.2;
    let x := ellMul.revDeriv t colB ptrB itemsB xv valv;
    let w := x.1;
    let dF := x.2;
    (w, fun dw =>
      let x := dF dw;
      let dx := x.1;
      let dval := x.2;
      let dv := xpb dx;
      let dv := valpb dval dv;
      dv)
-/
#guard_msgs in
#check ellMul.arg_xval.HasRevFDeriv_rule

/--
info: 'NumLeanADKernel.PatternExample.ellMul.arg_xval.HasRevFDeriv_uncurried' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ellMul.arg_xval.HasRevFDeriv_uncurried

/-- A matrix with three entries per row on `q` rows and columns: the columns of the row `i`, with every fifth
entry absent (`-1`). -/
def ellCols (q : Nat) : Table :=
  Table.transpose q 3 q <| Array.ofFn fun p : Fin (q * 3) =>
    if p.val % 5 == 4 then -1 else Int32.ofNat ((p.val * 7 + p.val / 3) % q)

/-- `⟪A x, w⟫` for the matrix with the values `val`. -/
def ellLoss (t : Table) (colB ptrB itemsB : AnyBuf R .int) (w : R^[t.m]) (x : R^[t.n]) (val : R^[t.m * 3]) : R :=
  (ellMul t colB ptrB itemsB x val).dot w

-- the product is bilinear in `(x, val)`. In `x`: `⟪A x, w⟫ = ⟪x, Aᵀ w⟫`; in the values: the pullback is
-- `wᵢ x[col(i, k)]` (zero where the entry is absent), so `⟪A x, w⟫ = ⟪val, pullback w⟫`. Against central finite
-- differences in both at once; the dot-product test against the tangent in both at once; and the pullback
-- accumulated into two cotangents in place
/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval
  let t := ellCols 23
  match t.connBuf? (R := Float64), t.ptrBuf? (R := Float64), t.itemsBuf? (R := Float64) with
  | some c, some p, some it =>
    let val := data 31 (Fin (t.m * 3))
    let x := data 37 (Fin t.n)
    let w := data 41 (Fin t.m)
    let dx := data 43 (Fin t.n)
    let dval := data 47 (Fin (t.m * 3))
    let y := ellMul t c p it x val
    let (gx, gv) := (ellMul.revDeriv t c p it x val).2 w
    let h : Float64 := 1e-4
    let fd := (dotF (ellMul t c p it (Tensor.ofFn fun i => x[i] + h * dx[i]) (Tensor.ofFn fun i => val[i] + h * dval[i])) w
      - dotF (ellMul t c p it (Tensor.ofFn fun i => x[i] - h * dx[i]) (Tensor.ofFn fun i => val[i] - h * dval[i])) w)
        / (2 * h)
    let rhs := dotF dx gx + dotF dval gv
    let (ix, iv) := ellMul.pullbackInto t c p it x val w dx dval
    (t.check, decide (Float.abs (dotF y w - dotF x gx) < 1e-12), decide (Float.abs (dotF y w - dotF val gv) < 1e-12),
      decide (Float.abs (fd - rhs) < 1e-9),
      decide (Float.abs (dotF (ellMul.fwdDeriv t c p it x val dx dval).2 w - rhs) < 1e-12),
      decide (maxDiff ix (Tensor.ofFn fun i => dx[i] + gx[i]) < 1e-15 ∧
        maxDiff iv (Tensor.ofFn fun i => dval[i] + gv[i]) < 1e-15))
  | _, _, _ => (false, false, false, false, false, false)

/-! ### An input through a stencil next to an input at the own index -/

/-- `a₀ (u₀ - 2 u₁ + u₂) + u₁²`: the three slot values of `u` and the one slot value of `a`. -/
def reactFn : ElemKernel .real := kernel% (u : real[3]) (a : real[1]) (n : int) [] =>
  return a[0] * (u[0] - 2.0 * u[1] + u[2]) + u[1] * u[1]

/-- `aᵢ (uᵢ₋₁ - 2 uᵢ + uᵢ₊₁) + uᵢ²`: `u` is read through the stencil on a line, `a` at the index of the item
(the identity pattern). -/
def reactK : PatternKernel := .ofReal [.int] [] [line3 [], AccessPattern.identity _] reactFn.body

/-- The forward launch. -/
def react (u a : R^[n]) : R^[n] := reactK.run ((n : Int), ()) () (↑u, ↑a, ()) (Fin n) (Fin n)

kernel_rev react in u a
  (computes := fun _ _ => line3_computes [] n _ rfl,
    fun _ _ => AccessPattern.Lemmas.identity_computes (fun i : Fin n => (IndexType.toFin i).val) _)

/-- `⟪react u a, react u a⟫`. -/
def reactLoss (u a : R^[n]) : R := (react u a).dot (react u a)

autodiff reactLoss in u a (rules := rev)

-- against central finite differences in both inputs at once; the dot-product test against the tangent; and the
-- gradient of the loss through the engine against the pullback at `2 z`
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let u := data 3 (Fin 31)
  let a := data 5 (Fin 31)
  let du := data 7 (Fin 31)
  let da := data 11 (Fin 31)
  let w := data 13 (Fin 31)
  let h : Float64 := 1e-4
  let r := react.revDeriv u a
  let (gu, ga) := r.2 w
  let fd := (dotF (react (Tensor.ofFn fun i => u[i] + h * du[i]) (Tensor.ofFn fun i => a[i] + h * da[i])) w
    - dotF (react (Tensor.ofFn fun i => u[i] - h * du[i]) (Tensor.ofFn fun i => a[i] - h * da[i])) w) / (2 * h)
  let rhs := dotF du gu + dotF da ga
  let (lu, la) := (reactLoss.revDeriv u a).2 1
  let (zu, za) := r.2 (Tensor.ofFn fun i => 2 * r.1[i])
  (decide (Float.abs (fd - rhs) < 1e-9), decide (Float.abs (dotF (react.fwdDeriv u a du da).2 w - rhs) < 1e-12),
    decide (maxDiff lu zu < 1e-12 ∧ maxDiff la za < 1e-12))

/-! ### Several outputs -/

/-- The first and the second difference: `(v₂ - v₀, v₀ - 2 v₁ + v₂ + v₁²)`. -/
def gradFn : ElemKernel (.vec 2) := kernel% (v : real[3]) (n : int) [] : real[2] =>
  return vec(v[2] - v[0], v[0] - 2.0 * v[1] + v[2] + v[1] * v[1])

/-- Two outputs per point of a line. -/
def gradK : PatternKernel where
  params := [.int]
  bufs := []
  pats := [line3 []]
  outs := 2
  fn := gradFn.body

/-- The two outputs of the `n` points: a tensor `R^[n, 2]`. -/
def grad1 (x : R^[n]) : R^[n, 2] := gradK.run ((n : Int), ()) () (↑x, ()) (Fin n) (Fin n × Fin 2)

kernel_rev grad1 in x (computes := fun _ _ => line3_computes [] n _ rfl)

/--
info: NumLeanADKernel.PatternExample.grad1.arg_x.HasRevFDeriv_uncurried {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n : ℕ} [inst : ToReal R]
  [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R] :
  HasRevFDeriv R (fun p => grad1 p) fun p => grad1.revDeriv p
-/
#guard_msgs in
#check grad1.arg_x.HasRevFDeriv_uncurried

-- at `x = (0, 1, 4, 9)`: the rows `(xᵢ₊₁ - xᵢ₋₁, xᵢ₋₁ - 2 xᵢ + xᵢ₊₁ + xᵢ²)`
/--
info: [1.000000,1.000000]
[4.000000,3.000000]
[8.000000,18.000000]
[-4.000000,67.000000]
-/
#guard_msgs in
#eval grad1 (⊞ i => (i.val.toFloat * i.val.toFloat : Float) : Float64^[4])

-- against central finite differences, and the dot-product test against the tangent
/-- info: (true, true) -/
#guard_msgs in
#eval
  let x := data 3 (Fin 29)
  let v := data 5 (Fin 29)
  let w := data 7 (Fin 29 × Fin 2)
  let rhs := dotF v ((grad1.revDeriv x).2 w)
  (decide (Float.abs (dotF (fdDir (fun x => grad1 x) x v 1e-4) w - rhs) < 1e-9),
    decide (Float.abs (dotF (grad1.fwdDeriv x v).2 w - rhs) < 1e-12))

/-! ### Forward mode alone, and one input of several -/

/-- The same product as `ellMul`, as its own function: to be differentiated in the values only. -/
def ellMulV (t : Table) (colB ptrB itemsB : AnyBuf R .int) (x : R^[t.n]) (val : R^[t.m * 3]) : R^[t.m] :=
  ellK.run ((t.m : Int), (t.n : Int), ()) (colB, ptrB, itemsB, ()) (↑x, ↑val, ()) (Fin t.m) (Fin t.m)

-- in the values alone: no table is needed, the pattern of the values is the block pattern
kernel_rev ellMulV in val (computes := fun _ _ => AccessPattern.Lemmas.block_computes t.m 3 _)

/--
info: def NumLeanADKernel.PatternExample.ellMulV.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] →
        [KernelOps R] →
          (t : Table) →
            AnyBuf R Ty.int →
              AnyBuf R Ty.int → AnyBuf R Ty.int → R^[t.n] → R^[t.m * 3] → R^[t.m] × (R^[t.m] → R^[t.m * 3]) :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] t colB ptrB itemsB x val =>
  (ellMulV t colB ptrB itemsB x val, fun w =>
    let A :=
      ellK.slotBufTape ellMulV.revTape (↑t.m, ↑t.n, ()) (colB, ptrB, itemsB, ())
        (AnyBuf.ofTensor x, AnyBuf.ofTensor val, ()) w (Fin t.m) (ellK.tapeK ellMulV.revTape).toKernel ⋯;
    ellK.gather (ellK.patAt 1) (ellK.off 1) (↑t.m, ↑t.n, ()) (colB, ptrB, itemsB, ()) A 0
      (ellK.gatherT (ellK.patAt 1) (ellK.off 1)).toKernel ⋯)
-/
#guard_msgs in
#print ellMulV.revDeriv

/-- The stencil `quad1` as its own function, for forward mode alone. -/
def quad1F (x : R^[n]) : R^[n] := quadK.run ((n : Int), ()) () (↑x, ()) (Fin n) (Fin n)

kernel_fwd quad1F in x

/-- `⟪quad1F x, y⟫`. -/
def quadLossF (x y : R^[n]) : R := (quad1F x).dot y

autodiff quadLossF in x (rules := fwd)

-- forward mode through the engine: the directional derivative of the loss in the direction of all ones is the
-- sum of the gradient `(5, 8, 7, 10)`
/-- info: (41.000000, 30.000000) -/
#guard_msgs in
#eval quadLossF.fwdDeriv (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[4]) (⊞ _ => (1 : Float)) (⊞ _ => (1 : Float))

/-! ### The theorems of the launches above -/

section Theorems

variable [ToReal R] [LawfulRealModelOps R]

/-- The Laplace operator on a matrix: its reverse derivative is launch A and launch B. -/
example (ny nx : Nat) : letI := rclikeOfOps R
    HasRevFDeriv R (fun u : R^[ny, nx] => lap2 ny nx u) (fun u => lap2.revDeriv ny nx u) :=
  lap2.arg_u.HasRevFDeriv_uncurried ny nx

/-- The same with the pullback accumulated into a cotangent in place. -/
example (ny nx : Nat) : letI := rclikeOfOps R
    HasRevFDerivUpdate R (fun u : R^[ny, nx] => lap2 ny nx u)
      (fun u => (lap2 ny nx u, fun w du => lap2.pullbackInto ny nx u w du)) :=
  lap2.arg_u.HasRevFDerivUpdate_inPlace ny nx

/-- The Laplace operator on a tensor with three axes. -/
example (nz ny nx : Nat) : letI := rclikeOfOps R
    HasRevFDeriv R (fun u : R^[nz, ny, nx] => lap3 nz ny nx u) (fun u => lap3.revDeriv nz ny nx u) :=
  lap3.arg_u.HasRevFDeriv_uncurried nz ny nx

/-- The product of a matrix in ELL form with a vector, in the vector and in the values at once: for a table
that passes its check. -/
example (t : Table) (colB ptrB itemsB : AnyBuf R .int) (ht : t.check = true) (hs : t.s = 3)
    (hc : t.connBuf? = some colB) (hp : t.ptrBuf? = some ptrB) (hi : t.itemsBuf? = some itemsB) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun p : R^[t.n] × R^[t.m * 3] => ellMul t colB ptrB itemsB p.1 p.2)
      (fun p => ellMul.revDeriv t colB ptrB itemsB p.1 p.2) :=
  ellMul.arg_xval.HasRevFDeriv_uncurried t colB ptrB itemsB ht hs hc hp hi

/-- Several outputs: the reverse derivative of the launch with the outputs `R^[n, 2]`. -/
example : letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R^[n] => grad1 x) (fun x => grad1.revDeriv x) :=
  grad1.arg_x.HasRevFDeriv_uncurried

-- the engine on a function that calls a launch with two differentiated inputs: reverse mode, then forward mode
/--
info: fun p =>
  let y₁ := p.1;
  let y₁_1 := p.2;
  let x := ellMul.revDeriv t colB ptrB itemsB y₁ y₁_1;
  let w_1 := x.1;
  let dF := x.2;
  let y₁ := w_1.dot w;
  (y₁, fun dy =>
    let dy := dy • w;
    let x := dF dy;
    let dx := x.1;
    let dval := x.2;
    (dx, dval))
-/
#guard_msgs in
example (t : Table) (colB ptrB itemsB : AnyBuf R .int) (w : R^[t.m]) (ht : t.check = true) (hs : t.s = 3)
    (hc : t.connBuf? = some colB) (hp : t.ptrBuf? = some ptrB) (hi : t.itemsBuf? = some itemsB) :
    letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun p : R^[t.n] × R^[t.m * 3] => (ellMul t colB ptrB itemsB p.1 p.2).dot w) f' :=
  ⟨_, by data_synth_trace⟩

/--
info: fun p p' =>
  let y₁ := p.1;
  let y₂ := p'.1;
  let y₁_1 := p.2;
  let y₂_1 := p'.2;
  let y := ellMul.fwdDeriv t colB ptrB itemsB y₁ y₁_1 y₂ y₂_1;
  let y_1 := y.1;
  let dy := y.2;
  let y₁ := y_1.dot w;
  let y₂ := dy.dot w;
  (y₁, y₂)
-/
#guard_msgs in
example (t : Table) (colB ptrB itemsB : AnyBuf R .int) (w : R^[t.m]) (ht : t.check = true) (hs : t.s = 3)
    (hc : t.connBuf? = some colB) (hp : t.ptrBuf? = some ptrB) (hi : t.itemsBuf? = some itemsB) :
    letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun p : R^[t.n] × R^[t.m * 3] => (ellMul t colB ptrB itemsB p.1 p.2).dot w) f' :=
  ⟨_, by data_synth_trace⟩

end Theorems

/-! ### The identity pattern: the own-index case as a pattern kernel -/

/-- `v₀³`. -/
def cubeFn : ElemKernel .real := kernel% (v : real[1]) [] =>
  return v[0] * v[0] * v[0]

/-- `xᵢ³`: one slot, which reads the entry of the item. -/
def cubeK : PatternKernel := .ofReal [] [] [AccessPattern.identity _] cubeFn.body

/-- `x³`, entry by entry. -/
def cube (x : R^[n]) : R^[n] := cubeK.run () () (↑x, ()) (Fin n) (Fin n)

kernel_rev cube in x
  (computes := fun _ _ => AccessPattern.Lemmas.identity_computes (fun i : Fin n => (IndexType.toFin i).val) _)

-- the pullback at the cotangent of all ones: `3 x²`
/-- info: [3.000000,12.000000,27.000000] -/
#guard_msgs in
#eval (cube.revDeriv (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3])).2 (⊞ _ => (1 : Float))

/-! ### What is refused -/

/--
error: kernel_rev: quad1F is the launch of a kernel given as access patterns and a local function (`PatternKernel.run`). Its reverse mode needs, for every named argument, the proof that its pattern computes a relation with its transpose: `kernel_rev NumLeanADKernel.PatternExample.quad1F in [x] (computes := h, …)` (`Rev/PatternCommand.lean`)
-/
#guard_msgs in
kernel_rev quad1F in x

/--
error: kernel_rev: 2 proofs with `(computes := …)` for 1 named arguments; one per named argument, in the order of the named arguments [x]
-/
#guard_msgs in
kernel_rev quad1F in x (computes := fun _ _ => line3_computes [] n _ rfl, fun _ _ => line3_computes [] n _ rfl)

/--
error: kernel_fwd: react is differentiated already (`NumLeanADKernel.PatternExample.react.fwdRules` exists); `kernel_rev` does what `kernel_fwd` does, and one launch is differentiated in one choice of its inputs (define the launch again for another choice)
-/
#guard_msgs in
kernel_fwd react in u

/-! ### The conditions of the local function as premises -/

/-- `v₀ / v₁`: a division by a slot value. -/
def ratioFn : ElemKernel .real := kernel% (v : real[3]) (n : int) [] =>
  return v[0] / v[1]

/-- `xᵢ₋₁ / xᵢ`. -/
def ratioK : PatternKernel := .ofReal [.int] [] [line3 []] ratioFn.body

/-- The forward launch. The local function does not pass the check (a division by a value that is
differentiated), and no proof of smoothness is given: the command reads the condition of the division off the
program (`Rev/PatternConditions.lean`), at every value of the reads, and the rules take it as a premise, which
the engine leaves to its discharger. -/
def ratio1 (x : R^[n]) : R^[n] := ratioK.run ((n : Int), ()) () (↑x, ()) (Fin n) (Fin n)

kernel_fwd ratio1 in x

/--
info: @ratio1.arg_x.HasFwdFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type}
  [inst_1 : SmallTensorOps R fun {r} => Rt] [inst_2 : KernelOps R] {n : ℕ} [inst_3 : ToReal R] [inst_4 : LawfulROps R]
  [inst_5 : LawfulTensorRingOps Rs R],
  (∀ (v : R), v ≠ 0) →
    ∀ {V : Type} [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace R V] (xf : V → R^[n])
      {xf' : V → V → R^[n] × R^[n]},
      HasFwdFDeriv R xf xf' →
        HasFwdFDeriv R (fun v => ratio1 (xf v)) fun v dv =>
          let x := xf' v dv;
          let xv := x.1;
          let dx := x.2;
          ratio1.fwdDeriv xv dx
-/
#guard_msgs in
#check @ratio1.arg_x.HasFwdFDeriv_rule

/--
info: @ratio1.fwdKernel_smooth : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type}
  [inst_1 : SmallTensorOps R fun {r} => Rt] [KernelOps R] {n : ℕ},
  (∀ (v : R), v ≠ 0) →
    ∀ (i : ℕ) (od : List ℕ) (V : R^⟦ratioK.slots⟧),
      ratioK.SmoothAt ratio1.fwdRules allActive (ratioK.bctx (↑n, ()) (Ins.views ratioK.bufs ()) i od) V
-/
#guard_msgs in
#check @ratio1.fwdKernel_smooth

end NumLeanADKernel.PatternExample
