import NumLeanADKernel.Rev.PatternCommand
import NumLeanADKernel.Rev.Example

/-!
# Reverse mode through an access pattern, end to end

Kernels that read other entries than their own, written as an access pattern and a local function
(`PatternKernel`), with `kernel_rev foo in x (computes := h)`: the adjoint is launch A (the cotangents of the
slots) and launch B (the transposed gather, into the cotangent). Each example has the generated program, the
theorem (the rules, and the engine on a caller where it is used) and a check at `Float64` by the interpreter.

* `quad1`: **a stencil on a line**, `zᵢ = xᵢ² + xᵢ₋₁ xᵢ₊₁`: the gradient of `⟪z, y⟫` through `autodiff`, equal
  to the gradient of the same function written as shifts and an own-index kernel (`Rev/Example.lean`);
* `lap1`: the Laplace operator on a line, `⟪A v, w⟫ = ⟪v, Aᵀ w⟫`, and the pullback in place;
* `slope1`: a local function with a square root and a division, under `0 < eps`: `(assuming := …)` and
  `(smooth := …)`;
* `lap2`: **the Laplace operator on a grid with two axes** (five points), the same test, and its symmetry;
* `flux2`: a nonlinear stencil on the grid, `(1 + u²) Δu`, against central finite differences;
* `p1Energy`: **a mesh gather through a table**: the energy of every triangle of a mesh from the values at its
  three nodes (the connectivity and its transpose are buffers); its pullback is the assembly of the nodal
  residual, against finite differences;
* `ellMulX`, `ellMulVal`: **a sparse matrix in ELL form times a vector**, in the vector (a table: the columns)
  and in the values (the block pattern, a pattern written by the user): `⟪A x, w⟫ = ⟪x, Aᵀ w⟫`, and the pullback
  in the values `wᵢ x[col(i, k)]`;
* the identity pattern (own index) as a pattern kernel;
* what is refused.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel

namespace NumLeanADKernel.PatternExample

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] {n : Nat}

/-- A deterministic tensor of test data. -/
def data (seed : Nat) (m : Nat) : Float64^[m] :=
  Tensor.ofFn fun i => (Float.ofNat (((i.val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.0005

/-- `∑ aᵢ bᵢ`. -/
def dotF {m : Nat} (a b : Float64^[m]) : Float64 := Id.run do
  let mut s : Float64 := 0
  for i in List.finRange m do
    s := s + a[i] * b[i]
  return s

/-- `max |aᵢ - bᵢ|`. -/
def maxDiff {m : Nat} (a b : Float64^[m]) : Float64 := Id.run do
  let mut s : Float64 := 0
  for i in List.finRange m do
    let d := Float.abs (a[i] - b[i])
    if d > s then s := d
  return s

/-- The directional derivative of `f` at `x` in the direction `v`, by central differences with the step `h`. -/
def fdDir {m k : Nat} (f : Float64^[m] → Float64^[k]) (x v : Float64^[m]) (h : Float64) : Float64^[k] :=
  let a := f (Tensor.ofFn fun i => x[i] + h * v[i])
  let b := f (Tensor.ofFn fun i => x[i] - h * v[i])
  Tensor.ofFn fun i => (a[i] - b[i]) / (2 * h)

/-! ### A stencil on a line -/

/-- The local function of the stencil: `v₁² + v₀ v₂` of the three slot values. -/
def quadFn : ElemKernel .real := kernel% (v : real[3]) (n : int) [] =>
  return v[1] * v[1] + v[0] * v[2]

/-- `zᵢ = xᵢ² + xᵢ₋₁ xᵢ₊₁`: the three slots of the point `i` of a line of `n` points read `i - 1`, `i`, `i + 1`
(nothing beyond the ends). -/
def quadK : PatternKernel where
  params := [.int]
  bufs := []
  pat := AccessPattern.shiftN (d := 1) (fun _ {_} => .param .here) (fun _ {_} => .param .here) 3
    (fun q _ {_} => .litInt ((q.val : Int) - 1))
  fn := quadFn.body

/-- The forward launch: one launch that reads `x` at the three points. -/
def quad1 (x : R^[n]) : R^[n] := quadK.run ((n : Int), ()) () x n

kernel_rev quad1 in x
  (computes := fun _ _ => AccessPattern.Lemmas.shift1D_computes _ _ 3 _ n n (fun k => (k : Int) - 1) _
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))

/--
info: def NumLeanADKernel.PatternExample.quad1.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] → [KernelOps R] → {n : ℕ} → R^[n] → R^[n] × (R^[n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n} x =>
  (quad1 x, fun w => quadK.pullback quad1.revRules allActive (↑n, ()) () x w 0)
-/
#guard_msgs in
#print quad1.revDeriv

/--
info: NumLeanADKernel.PatternExample.quad1.arg_x.HasRevFDeriv_uncurried {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n : ℕ} [inst : ToReal R]
  [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R] :
  HasRevFDeriv R (fun x => quad1 x) fun x => quad1.revDeriv x
-/
#guard_msgs in
#check quad1.arg_x.HasRevFDeriv_uncurried

/--
info: NumLeanADKernel.PatternExample.quad1.arg_x.HasRevFDerivUpdate_inPlace {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n : ℕ} [inst : ToReal R]
  [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R] :
  HasRevFDerivUpdate R (fun x => quad1 x) fun x => (quad1 x, fun w dx => quad1.pullbackInto x w dx)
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

-- the slot buffer of launch A at the same point: the item `i` stores `(xᵢ₊₁, 2 xᵢ, xᵢ₋₁) wᵢ`
/--
info: [2.000000,2.000000,0.000000,3.000000,4.000000,1.000000,4.000000,6.000000,2.000000,0.000000,8.000000,3.000000]
-/
#guard_msgs in
#eval quadK.slotBuf [] allActive ((4 : Int), ()) () (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[4])
  (⊞ _ => (1 : Float) : Float64^[4])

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

-- against central finite differences, on 37 points
/-- info: true -/
#guard_msgs in
#eval
  let x := data 3 37
  let v := data 5 37
  let w := data 7 37
  let lhs := dotF (fdDir (fun x => quad1 x) x v 1e-4) w
  let rhs := dotF v ((quad1.revDeriv x).2 w)
  decide (Float.abs (lhs - rhs) < 1e-9)

/-! ### The Laplace operator on a line -/

/-- `v₀ - 2 v₁ + v₂`. -/
def lap1Fn : ElemKernel .real := kernel% (v : real[3]) (n : int) [] =>
  return v[0] - 2.0 * v[1] + v[2]

/-- The three-point Laplace operator on a line of `n` points (zero beyond the ends). -/
def lap1K : PatternKernel where
  params := [.int]
  bufs := []
  pat := AccessPattern.shiftN (d := 1) (fun _ {_} => .param .here) (fun _ {_} => .param .here) 3
    (fun q _ {_} => .litInt ((q.val : Int) - 1))
  fn := lap1Fn.body

/-- `A x` for the Laplace operator on a line. -/
def lap1 (x : R^[n]) : R^[n] := lap1K.run ((n : Int), ()) () x n

kernel_rev lap1 in x
  (computes := fun _ _ => AccessPattern.Lemmas.shift1D_computes _ _ 3 _ n n (fun k => (k : Int) - 1) _
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))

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
  let x := data 1 50
  let v := data 2 50
  let w := data 3 50
  let dx := data 4 50
  let g := (lap1.revDeriv x).2 w
  let lhs := dotF (lap1 v) w
  let rhs := dotF v g
  (decide (Float.abs (lhs - rhs) < 1e-12),
    decide (maxDiff (lap1.pullbackInto x w dx) (Tensor.ofFn fun i => dx[i] + g[i]) < 1e-15))

/-! ### Under a condition on the inputs -/

/-- `(v₂ - v₀) / sqrt(v₁² + eps)`: a square root and a division at slot values. -/
def slopeFn : ElemKernel .real := kernel% (v : real[3]) (eps : real) (n : int) [] =>
  return (v[2] - v[0]) / sqrt(v[1] * v[1] + eps)

/-- `(xᵢ₊₁ - xᵢ₋₁) / sqrt(xᵢ² + eps)` on a line of `n` points. -/
def slopeK : PatternKernel where
  params := [.real, .int]
  bufs := []
  pat := AccessPattern.shiftN (d := 1) (fun _ {_} => .param (.there .here)) (fun _ {_} => .param (.there .here)) 3
    (fun q _ {_} => .litInt ((q.val : Int) - 1))
  fn := slopeFn.body

/-- The local function of `slopeK` is smooth at all slot values when `eps` is positive: the argument of the
square root and the divisor are not zero. -/
theorem slopeK_smooth {R : Type} [ROps R] [ToReal R] [LawfulROps R] {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] (rules : List PrimRule) (c : Ctx R slopeK.base) (heps : 0 < c.params.1)
    (V : SmallTensor R h(3)) : slopeK.SmoothAt rules allActive c V := by
  intro k d o
  show Stmt.Smooth (slopeK.tanSMap rules) allActive c slopeK.tanMap
    (slopeFn.body.toAssign slopeK.localSubst (.there .here)) _
  simp only [slopeFn, Body.toAssign, Stmt.Smooth, Expr.subst, Expr.Smooth, RUn.SmoothAt, RBin.SmoothAt]
  have h : 0 < toReal (vcomp V 1 * vcomp V 1 + c.params.1) := by
    rw [LawfulRCOps.toReal_add (K := R), LawfulROps.toReal_mul]
    have he : 0 < toReal c.params.1 := by
      have := (Lemmas.lt_iff_toReal 0 c.params.1).mp heps
      rwa [Lemmas.toReal_zero] at this
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) he
  refine ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fun _ => trivial⟩,
    ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fun _ => trivial⟩, trivial, fun _ => trivial⟩,
      fun _ => NumLeanAD.Scalar.ne_zero_of_toReal_pos h⟩,
    fun _ => NumLeanAD.Scalar.ne_zero_of_toReal_pos (by
      show 0 < toReal (ROps.sqrt (vcomp V 1 * vcomp V 1 + c.params.1))
      rw [LawfulROps.toReal_sqrt]
      exact Real.sqrt_pos.mpr h)⟩

/-- The forward launch. -/
def slope1 (eps : R) (x : R^[n]) : R^[n] := slopeK.run (eps, (n : Int), ()) () x n

kernel_rev slope1 in x
  (computes := fun _ _ => AccessPattern.Lemmas.shift1D_computes _ _ 3 _ n n (fun k => (k : Int) - 1) _
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  (assuming := (heps : 0 < eps)) (smooth := fun _ => slopeK_smooth _ _ heps _)

/--
info: NumLeanADKernel.PatternExample.slope1.arg_x.HasRevFDeriv_uncurried {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n : ℕ} (eps : R) [inst : ToReal R]
  [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R] (heps : 0 < eps) :
  HasRevFDeriv R (fun x => slope1 eps x) fun x => slope1.revDeriv eps x
-/
#guard_msgs in
#check slope1.arg_x.HasRevFDeriv_uncurried

-- against central finite differences
/-- info: true -/
#guard_msgs in
#eval
  let x := data 43 29
  let v := data 47 29
  let w := data 53 29
  let lhs := dotF (fdDir (fun x => slope1 0.25 x) x v 1e-5) w
  let rhs := dotF v ((slope1.revDeriv 0.25 x).2 w)
  decide (Float.abs (lhs - rhs) < 1e-8)

/-! ### The Laplace operator on a grid with two axes -/

/-- The offsets of the five points: the point, the rows above and below, the columns left and right. -/
def star5 (k : Nat) : Int × Int :=
  match k with
  | 0 => (0, 0)
  | 1 => (-1, 0)
  | 2 => (1, 0)
  | 3 => (0, -1)
  | _ => (0, 1)

/-- The five-point pattern on the grid `ny x nx` (the two parameters), on row-major positions. -/
def star5Pat : AccessPattern { params := [.int, .int], bufs := [] } :=
  AccessPattern.shift2 (fun {_} => .param .here) (fun {_} => .param (.there .here)) (fun {_} => .param .here)
    (fun {_} => .param (.there .here)) 5 (fun q {_} => .litInt (star5 q.val).1) (fun q {_} => .litInt (star5 q.val).2)

/-- The five-point pattern computes the stencil of the five points on row-major positions. -/
theorem star5_computes {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (ny nx : Nat)
    (i : Nat) (od : List Nat) :
    star5Pat.Computes (R := R) (Rel.shift2Flat ny nx ny nx 5 star5) Fin.val Fin.val
      { params := ((ny : Int), (nx : Int), ()), bufs := (), gid := i, odims := od } :=
  AccessPattern.Lemmas.shift2Flat_computes _ _ _ _ 5 _ _ ny nx ny nx star5 _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- `v₁ + v₂ + v₃ + v₄ - 4 v₀`. -/
def lap2Fn : ElemKernel .real := kernel% (v : real[5]) (ny nx : int) [] =>
  return v[1] + v[2] + v[3] + v[4] - 4.0 * v[0]

/-- The five-point Laplace operator on the grid (zero beyond the boundary). -/
def lap2K : PatternKernel where
  params := [.int, .int]
  bufs := []
  pat := star5Pat
  fn := lap2Fn.body

/-- `A u` for the Laplace operator on the grid `ny x nx`, on row-major positions. -/
def lap2 (ny nx : Nat) (u : R^[ny * nx]) : R^[ny * nx] :=
  lap2K.run ((ny : Int), (nx : Int), ()) () u (ny * nx)

kernel_rev lap2 in u (computes := fun i od => star5_computes ny nx i od)

-- the pullback of the unit cotangent at the node `(1, 1)` of a grid `3 x 4`: the five points of the node
/--
info: [0.000000,1.000000,0.000000,0.000000,1.000000,-4.000000,1.000000,0.000000,0.000000,1.000000,0.000000,0.000000]
-/
#guard_msgs in
#eval (lap2.revDeriv 3 4 (0 : Float64^[3 * 4])).2 (⊞ i => if i.val = 5 then (1 : Float) else 0)

-- `⟪A v, w⟫ = ⟪v, Aᵀ w⟫` on a grid `7 x 9`, and the symmetry `Aᵀ w = A w`
/-- info: (true, true) -/
#guard_msgs in
#eval
  let v := data 2 (7 * 9)
  let w := data 3 (7 * 9)
  let g := (lap2.revDeriv 7 9 (0 : Float64^[7 * 9])).2 w
  (decide (Float.abs (dotF (lap2 7 9 v) w - dotF v g) < 1e-12), decide (maxDiff g (lap2 7 9 w) < 1e-12))

/-- `(1 + v₀²) (v₁ + v₂ + v₃ + v₄ - 4 v₀)`. -/
def flux2Fn : ElemKernel .real := kernel% (v : real[5]) (ny nx : int) [] =>
  let lap := v[1] + v[2] + v[3] + v[4] - 4.0 * v[0]
  return (1.0 + v[0] * v[0]) * lap

/-- A nonlinear stencil on the grid: `(1 + u²) Δu`. -/
def flux2K : PatternKernel where
  params := [.int, .int]
  bufs := []
  pat := star5Pat
  fn := flux2Fn.body

/-- `(1 + u²) Δu` on the grid `ny x nx`. -/
def flux2 (ny nx : Nat) (u : R^[ny * nx]) : R^[ny * nx] :=
  flux2K.run ((ny : Int), (nx : Int), ()) () u (ny * nx)

kernel_rev flux2 in u (computes := fun i od => star5_computes ny nx i od)

/-- `‖(1 + u²) Δu‖²`. -/
def flux2Loss (ny nx : Nat) (u : R^[ny * nx]) : R := (flux2 ny nx u).dot (flux2 ny nx u)

autodiff flux2Loss in u (rules := rev)

-- the pullback against central finite differences of the launch, and the gradient of the loss through the
-- engine against the pullback at `2 z`
/-- info: (true, true) -/
#guard_msgs in
#eval
  let u := data 11 (6 * 5)
  let v := data 13 (6 * 5)
  let w := data 17 (6 * 5)
  let r := flux2.revDeriv 6 5 u
  let lhs := dotF (fdDir (fun u => flux2 6 5 u) u v 1e-5) w
  let rhs := dotF v (r.2 w)
  let g := (flux2Loss.revDeriv 6 5 u).2 1
  (decide (Float.abs (lhs - rhs) < 1e-8),
    decide (maxDiff g (r.2 (Tensor.ofFn fun i => 2 * r.1[i])) < 1e-12))

/-! ### A mesh gather through a table -/

/-- The energy of a triangle from the values at its three nodes: `½ a ((v₁ - v₀)² + (v₂ - v₀)²)`, with the
coefficient `a` of the triangle. -/
def p1Fn : ElemKernel .real := kernel% (v : real[3]) (m n : int) [a, conn : int, ptr : int, items : int] =>
  let d1 := v[1] - v[0]
  let d2 := v[2] - v[0]
  return 0.5 * a[gid] * (d1 * d1 + d2 * d2)

/-- The energies of the triangles of a mesh: the triangle `i` reads the values at its nodes `conn[i, k]`. The
parameters are the numbers of triangles and of nodes; the buffers are the coefficients, the connectivity, and
its transpose (the pointer and the items). -/
def p1K : PatternKernel where
  params := [.int, .int]
  bufs := [.real, .int, .int, .int]
  pat := AccessPattern.table 3 (fun {_} => .param .here) (fun {_} => .param (.there .here)) (.there .here)
    (.there (.there .here)) (.there (.there (.there .here)))
  fn := p1Fn.body

/-- The energies of the triangles of the mesh `t` at the nodal values `u`. -/
def p1Energy (t : Table) (a : R^[t.m]) (connB ptrB itemsB : AnyBuf R .int) (u : R^[t.n]) : R^[t.m] :=
  p1K.run ((t.m : Int), (t.n : Int), ()) (↑a, connB, ptrB, itemsB, ()) u t.m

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
-- central finite differences; and against the forward launch for the energy `∑ eᵢ`, which is quadratic:
-- `⟪∇E(u), u⟫ = 2 E(u)`
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let t := stripMesh 9
  match t.connBuf? (R := Float64), t.ptrBuf? (R := Float64), t.itemsBuf? (R := Float64) with
  | some c, some p, some it =>
    let a : Float64^[t.m] := Tensor.ofFn fun i => 1.0 + 0.1 * i.val.toFloat
    let u := data 19 t.n
    let v := data 23 t.n
    let w := data 29 t.m
    let r := p1Energy.revDeriv t a c p it u
    let lhs := dotF (fdDir (fun u => p1Energy t a c p it u) u v 1e-4) w
    let rhs := dotF v (r.2 w)
    let ones : Float64^[t.m] := Tensor.ofFn fun _ => 1
    (t.check, decide (Float.abs (lhs - rhs) < 1e-9),
      decide (Float.abs (dotF (r.2 ones) u - 2 * dotF r.1 ones) < 1e-12))
  | _, _, _ => (false, false, false)

/-! ### A sparse matrix in ELL form times a vector -/

/-- A row of the product: `∑ₖ val[i, k] vₖ` over the three slots of the row, with the slot values
`vₖ = x[col(i, k)]`. -/
def ellXFn : ElemKernel .real := kernel% (v : real[3]) (m n : int) [val, col : int, ptr : int, items : int] =>
  return val[gid * 3] * v[0] + val[gid * 3 + 1] * v[1] + val[gid * 3 + 2] * v[2]

/-- `A x` for a matrix in ELL form with three entries per row, **in the vector**: the row `i` reads `x` at its
columns `col[i, k]` (a table; `-1` for an entry that is not there), and the values are a buffer that the local
function reads. -/
def ellXK : PatternKernel where
  params := [.int, .int]
  bufs := [.real, .int, .int, .int]
  pat := AccessPattern.table 3 (fun {_} => .param .here) (fun {_} => .param (.there .here)) (.there .here)
    (.there (.there .here)) (.there (.there (.there .here)))
  fn := ellXFn.body

/-- `A x`, to be differentiated in `x`: `t` is the table of the columns with its transpose. -/
def ellMulX (t : Table) (val : R^[t.m * 3]) (colB ptrB itemsB : AnyBuf R .int) (x : R^[t.n]) : R^[t.m] :=
  ellXK.run ((t.m : Int), (t.n : Int), ()) (↑val, colB, ptrB, itemsB, ()) x t.m

kernel_rev ellMulX in x
  (computes := fun _ _ => AccessPattern.Lemmas.table_computes_of_slots t ht 3 hs hc hp hi _ _ _ _ _ _
    (fun _ => rfl) (fun _ => rfl) rfl rfl rfl)
  (assuming := (ht : t.check = true) (hs : t.s = 3) (hc : t.connBuf? = some colB) (hp : t.ptrBuf? = some ptrB)
    (hi : t.itemsBuf? = some itemsB))

/-- A row of the product with the slot values the three values of the row: `∑ₖ vₖ x[col(i, k)]`. -/
def ellValFn : ElemKernel .real := kernel% (v : real[3]) (m : int) [x, col : int] =>
  return v[0] * x[col[gid * 3]] + v[1] * x[col[gid * 3 + 1]] + v[2] * x[col[gid * 3 + 2]]

/-- `A x` for the same matrix, **in the values**: the row `i` reads its three values `val[i * 3 + k]` (the block
pattern, written from its four expressions in `Rev/PatternInstances.lean`), and the vector and the columns are
buffers that the local function reads. -/
def ellValK : PatternKernel where
  params := [.int]
  bufs := [.real, .int]
  pat := AccessPattern.block _ 3
  fn := ellValFn.body

/-- `A x`, to be differentiated in the values of `A`. -/
def ellMulVal (m : Nat) (x : R^[n]) (colB : AnyBuf R .int) (val : R^[m * 3]) : R^[m] :=
  ellValK.run ((m : Int), ()) (↑x, colB, ()) val m

kernel_rev ellMulVal in val (computes := fun _ _ => AccessPattern.Lemmas.block_computes m 3 _)

/-- A matrix with three entries per row on `q` rows and columns: the columns of the row `i`, with every fifth
entry absent (`-1`). -/
def ellCols (q : Nat) : Table :=
  Table.transpose q 3 q <| Array.ofFn fun p : Fin (q * 3) =>
    if p.val % 5 == 4 then -1 else Int32.ofNat ((p.val * 7 + p.val / 3) % q)

-- the two launches compute the same product; in the vector: `⟪A x, w⟫ = ⟪x, Aᵀ w⟫`; in the values: the pullback
-- is `wᵢ x[col(i, k)]` (zero where the entry is absent), so `⟪A x, w⟫ = ⟪val, pullback w⟫`
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let t := ellCols 23
  match t.connBuf? (R := Float64), t.ptrBuf? (R := Float64), t.itemsBuf? (R := Float64) with
  | some c, some p, some it =>
    let val := data 31 (t.m * 3)
    let x := data 37 t.n
    let w := data 41 t.m
    let y := ellMulX t val c p it x
    let y' := ellMulVal t.m x c val
    let gx := (ellMulX.revDeriv t val c p it x).2 w
    let gv := (ellMulVal.revDeriv t.m x c val).2 w
    (t.check, decide (maxDiff y y' < 1e-15), decide (Float.abs (dotF y w - dotF x gx) < 1e-12),
      decide (Float.abs (dotF y w - dotF val gv) < 1e-12))
  | _, _, _ => (false, false, false, false)

/-! ### The theorems of the launches above -/

section Theorems

variable [ToReal R] [LawfulRealModelOps R]

/-- The Laplace operator on the grid: its reverse derivative is launch A and launch B. -/
example (ny nx : Nat) : letI := rclikeOfOps R
    HasRevFDeriv R (fun u : R^[ny * nx] => lap2 ny nx u) (fun u => lap2.revDeriv ny nx u) :=
  lap2.arg_u.HasRevFDeriv_uncurried ny nx

/-- The same with the pullback accumulated into a cotangent in place. -/
example (ny nx : Nat) : letI := rclikeOfOps R
    HasRevFDerivUpdate R (fun u : R^[ny * nx] => lap2 ny nx u)
      (fun u => (lap2 ny nx u, fun w du => lap2.pullbackInto ny nx u w du)) :=
  lap2.arg_u.HasRevFDerivUpdate_inPlace ny nx

/-- The product of a matrix in ELL form with a vector, in the vector: for a table that passes its check. -/
example (t : Table) (val : R^[t.m * 3]) (colB ptrB itemsB : AnyBuf R .int) (ht : t.check = true) (hs : t.s = 3)
    (hc : t.connBuf? = some colB) (hp : t.ptrBuf? = some ptrB) (hi : t.itemsBuf? = some itemsB) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R^[t.n] => ellMulX t val colB ptrB itemsB x)
      (fun x => ellMulX.revDeriv t val colB ptrB itemsB x) :=
  ellMulX.arg_x.HasRevFDeriv_uncurried t val colB ptrB itemsB ht hs hc hp hi

/-- The same product in the values of the matrix, through the block pattern. -/
example (m : Nat) (x : R^[n]) (colB : AnyBuf R .int) : letI := rclikeOfOps R
    HasRevFDeriv R (fun val : R^[m * 3] => ellMulVal m x colB val) (fun val => ellMulVal.revDeriv m x colB val) :=
  ellMulVal.arg_val.HasRevFDeriv_uncurried m x colB

-- the engine on a function that calls a launch through a table
/--
info: fun u =>
  let x := p1Energy.revDeriv t a connB ptrB itemsB u;
  let w := x.1;
  let dF := x.2;
  let y₁ := w.dot a;
  (y₁, fun dy =>
    let dy := dy • a;
    let du := dF dy;
    du)
-/
#guard_msgs in
example (t : Table) (a : R^[t.m]) (connB ptrB itemsB : AnyBuf R .int) (ht : t.check = true) (hs : t.s = 3)
    (hc : t.connBuf? = some connB) (hp : t.ptrBuf? = some ptrB) (hi : t.itemsBuf? = some itemsB) :
    letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun u : R^[t.n] => (p1Energy t a connB ptrB itemsB u).dot a) f' := ⟨_, by data_synth_trace⟩

end Theorems

/-! ### The identity pattern: the own-index case as a pattern kernel -/

/-- `v₀³`. -/
def cubeFn : ElemKernel .real := kernel% (v : real[1]) [] =>
  return v[0] * v[0] * v[0]

/-- `xᵢ³`: one slot, which reads the entry of the item. -/
def cubeK : PatternKernel where
  params := []
  bufs := []
  pat := AccessPattern.identity _
  fn := cubeFn.body

/-- `x³`, entry by entry. -/
def cube (x : R^[n]) : R^[n] := cubeK.run () () x n

kernel_rev cube in x (computes := fun _ _ => AccessPattern.Lemmas.identity_computes Fin.val _)

-- the pullback at the cotangent of all ones: `3 x²`
/-- info: [3.000000,12.000000,27.000000] -/
#guard_msgs in
#eval (cube.revDeriv (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3])).2 (⊞ _ => (1 : Float))

/-! ### What is refused -/

/--
error: kernel_rev: quad1 is the launch of a kernel given as an access pattern and a local function (`PatternKernel.run`). Its reverse mode needs the proof that the pattern computes a relation with its transpose: `kernel_rev NumLeanADKernel.PatternExample.quad1 in x (computes := h)` (`Rev/PatternCommand.lean`); forward mode of such a launch is not generated
-/
#guard_msgs in
kernel_rev quad1 in x

/-- `v₀ / v₁`: a division by a slot value. -/
def ratioFn : ElemKernel .real := kernel% (v : real[3]) (n : int) [] =>
  return v[0] / v[1]

/-- `xᵢ₋₁ / xᵢ`. -/
def ratioK : PatternKernel where
  params := [.int]
  bufs := []
  pat := AccessPattern.shiftN (d := 1) (fun _ {_} => .param .here) (fun _ {_} => .param .here) 3
    (fun q _ {_} => .litInt ((q.val : Int) - 1))
  fn := ratioFn.body

/-- The forward launch. -/
def ratio1 (x : R^[n]) : R^[n] := ratioK.run ((n : Int), ()) () x n

/--
error: kernel_rev: the local function of the kernel of ratio1 does not pass `PatternKernel.smoothCheck`: an operation at a differentiated operand may have no derivative (a division, a square root, a comparison). When it has one under a condition on the inputs, state the condition with `(assuming := (h : …))` and give the proof of `∀ i, PatternKernel.SmoothAt …` with `(smooth := …)`
-/
#guard_msgs in
kernel_rev ratio1 in x
  (computes := fun _ _ => AccessPattern.Lemmas.shift1D_computes _ _ 3 _ n n (fun k => (k : Int) - 1) _
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))

end NumLeanADKernel.PatternExample
