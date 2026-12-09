/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Rev.PatternCommand
import NumLeanADKernel.Rev.PatternExample

/-!
# Launch A by one reverse sweep with a tape, and the choice of the adjoint: examples

* the transpose exists (`PatternKernel.tapeStmt`, by `rfl`) for the local functions of `Rev/PatternExample.lean`,
  and it is refused for a `dot` of two slot arrays (`dotK`): `kernel_rev` then generates launch A by forward runs
  per slot, without a refusal;
* at `Float64`, in the interpreter, the slot buffer of the tape is the slot buffer of launch A by forward runs;
  **a `select` whose other branch divides by zero** gives the cotangents of launch A (the transpose of `select`
  is an `if`: the branch that is not taken is not swept; a sweep of both branches with a masked cotangent gives
  `0 * ∞ = NaN` there);
* `kernel_rev … (adjoint := slots | tape | one)` on the five-point stencil: the three pullbacks agree, and agree
  with finite differences and the tangent (the dot-product test);
* `Lemmas.hasAdjoint_tanRun_tape` stated for the stencil on a line: no hypothesis beyond those of launch A by
  forward runs.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel
open NumLeanADKernel.PatternExample

namespace NumLeanADKernel.PatternTapeExample

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] {n : Nat}

/-! ### What has a transpose -/

example : (quadK.tapeStmt []).isSome = true := by rfl
example : (lap2K.tapeStmt []).isSome = true := by rfl
-- a `let`: its value once, its cotangent accumulated
example : (flux2K.tapeStmt []).isSome = true := by rfl
-- two differentiated inputs, a table
example : (ellK.tapeStmt []).isSome = true := by rfl
-- two outputs
example : (gradK.tapeStmt []).isSome = true := by rfl
-- a parameter, a square root and a division
example : (slopeK.tapeStmt []).isSome = true := by rfl

/-- A local function outside the grammar of the transpose: the dot product of two slot arrays. -/
def dotK : PatternKernel :=
  .ofReal [.int] [] [line3 [], line3 []] (.ret (.dot (.param .here) (.param (.there .here))))

example : (dotK.tapeStmt []).isSome = false := by rfl

/-! ### The tape against launch A by forward runs, at `Float64` -/

/-- `1 / v₀` where `v₁ > 1/2`, else `v₁`: the other branch divides by zero at `v₀ = 0`. -/
def recFn : ElemKernel .real := kernel% (v : real[3]) (n : int) [] =>
  return select(v[1] > 0.5, 1.0 / v[0], v[1])

/-- The stencil `recFn` on a line. -/
def recK : PatternKernel := .ofReal [.int] [] [line3 []] recFn.body

-- at `x = (0, 0.1, 0.2, 0.3)` the branch `1 / v₀` is never taken: both launches give the cotangent of `v₁`
/--
info: ([0.000000,1.000000,0.000000,0.000000,1.000000,0.000000,0.000000,1.000000,0.000000,0.000000,1.000000,0.000000], [0.000000,1.000000,0.000000,0.000000,1.000000,0.000000,0.000000,1.000000,0.000000,0.000000,1.000000,0.000000])
-/
#guard_msgs in
#eval
  match recK.tapeStmt [] with
  | some st =>
    let x : Float64^[4] := ⊞ i => (i.val.toFloat * 0.1 : Float)
    let w : Float64^[4] := ⊞ _ => (1 : Float)
    (recK.slotBufTape st ((4 : Int), ()) () (AnyBuf.ofTensor x, ()) w (Fin 4),
      recK.slotBuf [] allActive ((4 : Int), ()) () (AnyBuf.ofTensor x, ()) w (Fin 4))
  | none => (0, 0)

-- a nonlinear local function with a `let`, on a grid `7 x 9`
/-- info: true -/
#guard_msgs in
#eval
  match flux2K.tapeStmt [] with
  | some st =>
    let u := data 5 (Fin 7 × Fin 9)
    let w := data 11 (Fin 7 × Fin 9)
    decide (maxDiff (flux2K.slotBufTape st ((7 : Int), (9 : Int), ()) () (AnyBuf.ofTensor u, ()) w (Fin 7 × Fin 9))
      (flux2K.slotBuf [] allActive ((7 : Int), (9 : Int), ()) () (AnyBuf.ofTensor u, ()) w (Fin 7 × Fin 9)) < 1e-13)
  | none => false

-- two differentiated inputs, the first through a table
/-- info: true -/
#guard_msgs in
#eval
  let t := ellCols 23
  match ellK.tapeStmt [], t.connBuf? (R := Float64), t.ptrBuf? (R := Float64), t.itemsBuf? (R := Float64) with
  | some st, some c, some p, some it =>
    let val := data 31 (Fin (t.m * 3))
    let x := data 37 (Fin t.n)
    let w := data 41 (Fin t.m)
    decide (maxDiff
      (ellK.slotBufTape st ((t.m : Int), (t.n : Int), ()) (c, p, it, ()) (AnyBuf.ofTensor x, AnyBuf.ofTensor val, ())
        w (Fin t.m))
      (ellK.slotBuf [] allActive ((t.m : Int), (t.n : Int), ()) (c, p, it, ())
        (AnyBuf.ofTensor x, AnyBuf.ofTensor val, ()) w (Fin t.m)) < 1e-13)
  | _, _, _, _ => false

-- two outputs: the cotangent of the outputs is a tensor `R^[n, 2]`
/-- info: true -/
#guard_msgs in
#eval
  match gradK.tapeStmt [] with
  | some st =>
    let x := data 3 (Fin 29)
    let w := data 7 (Fin 29 × Fin 2)
    decide (maxDiff (gradK.slotBufTape st ((29 : Int), ()) () (AnyBuf.ofTensor x, ()) w (Fin 29))
      (gradK.slotBuf [] allActive ((29 : Int), ()) () (AnyBuf.ofTensor x, ()) w (Fin 29)) < 1e-13)
  | none => false

/-! ### Assignments, branches and loops -/

/-- An assignment in an `if` on a parameter. -/
def brFn : ElemKernel .real := kernel% (v : real[3]) (n : int) (eps : real) [] =>
  let mut r := v[1]
  if eps > 0.5 then
    r := r * v[0]
  else
    r := r + v[2] * v[2]
  return r * r

/-- The stencil `brFn` on a line. -/
def brK : PatternKernel := .ofReal [.int, .real] [] [line3 [.real]] brFn.body

/-- A staged loop (unrolled when the kernel is built). -/
def stFn : ElemKernel .real := kernel% (v : real[3]) (n : int) [] =>
  let mut acc := 0.0
  for% k in [0:3] do
    acc := acc * acc * 0.5 + v[k]
  return acc

/-- The stencil `stFn` on a line. -/
def stK : PatternKernel := .ofReal [.int] [] [line3 []] stFn.body

/-- A loop with literal bounds (unrolled by the transpose). -/
def lpFn : ElemKernel .real := kernel% (v : real[3]) (n : int) [] =>
  let mut acc := v[1]
  for _i in [0:3] do
    acc := acc * v[0] + v[2] * acc
  return acc

/-- The stencil `lpFn` on a line. -/
def lpK : PatternKernel := .ofReal [.int] [] [line3 []] lpFn.body

/-- Two Newton steps and a branch on differentiated values. -/
def nwFn : ElemKernel .real := kernel% (v : real[3]) (n : int) [] =>
  let mut x := v[1]
  x := x - (x * x - v[0]) / (2.0 * x)
  x := x - (x * x - v[0]) / (2.0 * x)
  if x > v[2] then
    x := x * v[2]
  return x

/-- The stencil `nwFn` on a line. -/
def nwK : PatternKernel := .ofReal [.int] [] [line3 []] nwFn.body

/-- A loop that reads the slots at its counter: the index is not a literal, the transpose refuses it (launch A
by forward runs remains). -/
def ldFn : ElemKernel .real := kernel% (v : real[3]) (n : int) [] =>
  let mut acc := 0.0
  for i in [0:3] do
    acc := acc + v[i] * v[i]
  return acc

/-- The stencil `ldFn` on a line. -/
def ldK : PatternKernel := .ofReal [.int] [] [line3 []] ldFn.body

example : ((brK.tapeStmt []).isSome, (stK.tapeStmt []).isSome, (lpK.tapeStmt []).isSome, (nwK.tapeStmt []).isSome,
    (ldK.tapeStmt []).isSome) = (true, true, true, true, false) := by rfl

-- the tape against launch A by forward runs (the second component: the size of the cotangents)
/-- info: ((0.000000, 23.411578), (0.000000, 46.388368), (0.000000, 8.146868), (0.000000, 77.017125), 0.000000, 0.631113) -/
#guard_msgs in
#eval
  let x : Float64^[7] := ⊞ i => (i.val.toFloat * 0.37 + 1.1 : Float)
  let w : Float64^[7] := ⊞ i => (i.val.toFloat * 0.11 - 0.3 : Float)
  let c1 := match brK.tapeStmt [] with
    | some st => let a := brK.slotBuf [] allActive ((7 : Int), (0.7 : Float), ()) () (↑x, ()) w (Fin 7)
      (maxDiff (brK.slotBufTape st ((7 : Int), (0.7 : Float), ()) () (↑x, ()) w (Fin 7)) a, maxDiff a 0)
    | none => (-1, -1)
  let c2 := match brK.tapeStmt [] with
    | some st => let a := brK.slotBuf [] allActive ((7 : Int), (0.2 : Float), ()) () (↑x, ()) w (Fin 7)
      (maxDiff (brK.slotBufTape st ((7 : Int), (0.2 : Float), ()) () (↑x, ()) w (Fin 7)) a, maxDiff a 0)
    | none => (-1, -1)
  let c3 := match stK.tapeStmt [] with
    | some st => let a := stK.slotBuf [] allActive ((7 : Int), ()) () (↑x, ()) w (Fin 7)
      (maxDiff (stK.slotBufTape st ((7 : Int), ()) () (↑x, ()) w (Fin 7)) a, maxDiff a 0)
    | none => (-1, -1)
  let c4 := match lpK.tapeStmt [] with
    | some st => let a := lpK.slotBuf [] allActive ((7 : Int), ()) () (↑x, ()) w (Fin 7)
      (maxDiff (lpK.slotBufTape st ((7 : Int), ()) () (↑x, ()) w (Fin 7)) a, maxDiff a 0)
    | none => (-1, -1)
  let c5 := match nwK.tapeStmt [] with
    | some st => let a := nwK.slotBuf [] allActive ((7 : Int), ()) () (↑x, ()) w (Fin 7)
      (maxDiff (nwK.slotBufTape st ((7 : Int), ()) () (↑x, ()) w (Fin 7)) a, maxDiff a 0)
    | none => (-1, -1)
  (c1, c2, c3, c4, c5)

/-! ### The choice of the adjoint -/

/-- The five-point stencil, its pullback by launch A by forward runs. -/
def lap2S (ny nx : Nat) (u : R^[ny, nx]) : R^[ny, nx] :=
  flux2K.run ((ny : Int), (nx : Int), ()) () (↑u, ()) (Fin ny × Fin nx) (Fin ny × Fin nx)

/-- The same, its pullback by one launch. -/
def lap2O (ny nx : Nat) (u : R^[ny, nx]) : R^[ny, nx] :=
  flux2K.run ((ny : Int), (nx : Int), ()) () (↑u, ()) (Fin ny × Fin nx) (Fin ny × Fin nx)

/-- The same, its pullback by the tape (the default). -/
def lap2T (ny nx : Nat) (u : R^[ny, nx]) : R^[ny, nx] :=
  flux2K.run ((ny : Int), (nx : Int), ()) () (↑u, ()) (Fin ny × Fin nx) (Fin ny × Fin nx)

kernel_rev lap2S in u (computes := fun i od => star5_computes ny nx i od) (adjoint := slots)
kernel_rev lap2O in u (computes := fun i od => star5_computes ny nx i od) (adjoint := one)
kernel_rev lap2T in u (computes := fun i od => star5_computes ny nx i od)

/--
info: def NumLeanADKernel.PatternTapeExample.lap2O.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] →
        [KernelOps R] → (ny nx : ℕ) → R^[ny, nx] → R^[ny, nx] × (R^[ny, nx] → R^[ny, nx]) :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] ny nx u =>
  (lap2O ny nx u, fun w =>
    flux2K.pullOne (flux2K.patAt 0) (flux2K.off 0) lap2O.fwdRules allActive (↑ny, ↑nx, ()) () (AnyBuf.ofTensor u, ()) w
      0 (Fin ny × Fin nx) (flux2K.oneK (flux2K.patAt 0) (flux2K.off 0) hp(•, •).size lap2O.fwdRules).toKernel ⋯)
-/
#guard_msgs in
#print lap2O.revDeriv

/--
info: def NumLeanADKernel.PatternTapeExample.lap2T.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] →
        [KernelOps R] → (ny nx : ℕ) → R^[ny, nx] → R^[ny, nx] × (R^[ny, nx] → R^[ny, nx]) :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] ny nx u =>
  (lap2T ny nx u, fun w =>
    let A :=
      flux2K.slotBufTape lap2T.revTape (↑ny, ↑nx, ()) () (AnyBuf.ofTensor u, ()) w (Fin ny × Fin nx)
        (flux2K.tapeK lap2T.revTape).toKernel ⋯;
    flux2K.gather (flux2K.patAt 0) (flux2K.off 0) (↑ny, ↑nx, ()) () A 0
      (flux2K.gatherT (flux2K.patAt 0) (flux2K.off 0)).toKernel ⋯)
-/
#guard_msgs in
#print lap2T.revDeriv

-- the three pullbacks agree; the tape agrees with finite differences and with the tangent
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let u := data 5 (Fin 6 × Fin 5)
  let v := data 7 (Fin 6 × Fin 5)
  let w := data 11 (Fin 6 × Fin 5)
  let gS := (lap2S.revDeriv 6 5 u).2 w
  let gO := (lap2O.revDeriv 6 5 u).2 w
  let gT := (lap2T.revDeriv 6 5 u).2 w
  let rhs := dotF v gT
  (decide (maxDiff gS gT < 1e-12), decide (maxDiff gO gT < 1e-12),
    decide (Float.abs (dotF (fdDir (fun u => lap2T 6 5 u) u v 1e-5) w - rhs) < 1e-8),
    decide (Float.abs (dotF (lap2T.fwdDeriv 6 5 u v).2 w - rhs) < 1e-12))

-- the pullbacks accumulate in place
/-- info: (true, true) -/
#guard_msgs in
#eval
  let u := data 5 (Fin 6 × Fin 5)
  let w := data 11 (Fin 6 × Fin 5)
  let du := data 13 (Fin 6 × Fin 5)
  let g := (lap2T.revDeriv 6 5 u).2 w
  let e : Float64^[6, 5] := Tensor.ofFn fun i => du[i] + g[i]
  (decide (maxDiff (lap2T.pullbackInto 6 5 u w du) e < 1e-12),
    decide (maxDiff (lap2O.pullbackInto 6 5 u w du) e < 1e-12))

/-- A launch whose local function has no transpose: `kernel_rev` takes launch A by forward runs. -/
def dot1 (x y : R^[n]) : R^[n] := dotK.run ((n : Int), ()) () (↑x, ↑y, ()) (Fin n) (Fin n)

kernel_rev dot1 in x y (computes := fun _ _ => line3_computes [] n _ rfl, fun _ _ => line3_computes [] n _ rfl)

/--
info: def NumLeanADKernel.PatternTapeExample.dot1.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] →
        [KernelOps R] → {n : ℕ} → R^[n] → R^[n] → R^[n] × (R^[n] → R^[n] × R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n} x y =>
  (dot1 x y, fun w =>
    let A :=
      dotK.slotBuf dot1.fwdRules allActive (↑n, ()) () (AnyBuf.ofTensor x, AnyBuf.ofTensor y, ()) w (Fin n)
        (dotK.slotCot dot1.fwdRules).toKernel ⋯;
    (dotK.gather (dotK.patAt 0) (dotK.off 0) (↑n, ()) () A 0 (dotK.gatherT (dotK.patAt 0) (dotK.off 0)).toKernel ⋯,
      dotK.gather (dotK.patAt 1) (dotK.off 1) (↑n, ()) () A 0 (dotK.gatherT (dotK.patAt 1) (dotK.off 1)).toKernel ⋯))
-/
#guard_msgs in
#print dot1.revDeriv

/-- The same launch. -/
def dot2 (x y : R^[n]) : R^[n] := dotK.run ((n : Int), ()) () (↑x, ↑y, ()) (Fin n) (Fin n)

/-- error: kernel_rev: `(adjoint := tape)`: the local function of the kernel of dot2 has no transpose (`PatternKernel.tapeStmt` is `none`: a statement in its body, a returned value that is not `vec(…)`, a call of a primitive in a `let`, or a vector operation or `dot` at a differentiated operand) -/
#guard_msgs in
kernel_rev dot2 in x y (computes := fun _ _ => line3_computes [] n _ rfl, fun _ _ => line3_computes [] n _ rfl)
  (adjoint := tape)

/-! ### The theorem -/

section Theorems

variable [ToReal R] [LawfulRealModelOps R]

/-- **Reverse mode of the stencil on a line with launch A by the tape**: the hypotheses are those of launch A by
forward runs (`K.closed`, the smoothness of the local function of the kernel). -/
example (x : R^[n]) : letI := rclikeOfOps R
    _root_.HasAdjoint R
      (fun dx : R^[n] => quadK.tanRun [] allActive ((n : Int), ()) () (AnyBuf.ofTensor x, ())
        (AnyBuf.ofTensor dx, ()) (Fin n) (Fin n) (Nat.mul_one n))
      (fun w : R^[n] => quadK.gather (line3 []) (quadK.off 0) ((n : Int), ()) ()
        (quadK.slotBufTape ((quadK.tapeStmt [] allActive).get (by rfl)) ((n : Int), ()) () (AnyBuf.ofTensor x, ())
          w (Fin n)) 0) :=
  PatternKernel.Lemmas.hasAdjoint_tanRun_tape quadK [] allActive (fun _ h => nomatch h) (by rfl)
    (Option.some_get _).symm ((n : Int), ()) () (AnyBuf.ofTensor x, ()) (Fin n) (Fin n) (Nat.mul_one n)
    (PatternKernel.Lemmas.smoothRun_of_check quadK [] allActive (by rfl) _ _ _ _)
    (a := 0) (ha := rfl) (Rel.shift1D n n 3 fun k => (k : Int) - 1) (fun _ _ => line3_computes [] n _ rfl)
    (D := fun dx => (AnyBuf.ofTensor dx, ())) (hD := fun dx => InsOnly.here InsZero.nil dx)

/--
info: 'NumLean.KernelLang.PatternKernel.Lemmas.hasAdjoint_tanRun_tape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PatternKernel.Lemmas.hasAdjoint_tanRun_tape

end Theorems

end NumLeanADKernel.PatternTapeExample
