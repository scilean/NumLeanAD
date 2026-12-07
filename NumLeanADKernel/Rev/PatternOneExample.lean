/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Rev.PatternOne
import NumLeanADKernel.Rev.PatternExample

/-!
# Reverse mode of a pattern kernel in one launch, end to end

The one launch `PatternKernel.pullOne` (`Rev/PatternOne.lean`) on the kernels of `Rev/PatternExample.lean`, at
`Float64` by the interpreter: the cotangent it accumulates is the cotangent of the two launches (launch A
`PatternKernel.slotBuf`, then launch B `PatternKernel.gather`), entry by entry. The same derivative statement
runs on the same data and the terms are added in the same order (the order of the backward slots), so the two
agree exactly at these data: the maximal difference is zero, not small. The second component of every check
says that the launch is not the identity (the cotangent changed).

* `quadK`: **a stencil on a line**;
* `lap2K`: **the five-point stencil on a matrix `R^[ny, nx]`**: the launch over the items has two axes, the
  one launch over the sources is flat, and the trees of the items are placed at the item
  (`Subst.atItemOf`) with the extents of `w`;
* `gradK`: **several outputs**, a cotangent `w : R^[n, 2]` (its first extent is the extent of the items);
* `ellK`: **the table input** (the vector of a sparse matrix in ELL form, read through a table in buffers) and
  the block input (the values) of a kernel with two differentiated inputs: one launch each, with the slots of
  the input at `ellK.off a`;
* the theorem: the one launch is the adjoint of the tangent launch (`Lemmas.hasAdjoint_tanRun_one`), for the
  five-point stencil on a matrix, and it accumulates (`Lemmas.pullOne_add`).
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel
open NumLeanADKernel.PatternExample

namespace NumLeanADKernel.PatternOneExample

/-! ### The one launch against the two launches, at `Float64` -/

-- a stencil on a line of 11 points: the one launch into `dx` and the two launches into `dx`
/-- info: (true, true) -/
#guard_msgs in
#eval
  let n := 11
  let x := data 5 (Fin n)
  let w := data 7 (Fin n)
  let dx := data 9 (Fin n)
  let A := quadK.slotBuf quad1.fwdRules allActive ((n : Int), ()) () (↑x, ()) w (Fin n)
  let two := quadK.gather (quadK.patAt 0) (quadK.off 0) ((n : Int), ()) () A dx
  let one := quadK.pullOne (quadK.patAt 0) (quadK.off 0) quad1.fwdRules allActive ((n : Int), ()) () (↑x, ()) w dx
    (Fin n)
  (maxDiff one two == 0, decide (maxDiff one dx > 0.1))

-- the five-point stencil on a grid `7 x 9`
/-- info: (true, true) -/
#guard_msgs in
#eval
  let x := data 2 (Fin 7 × Fin 9)
  let w := data 3 (Fin 7 × Fin 9)
  let dx := data 4 (Fin 7 × Fin 9)
  let A := lap2K.slotBuf lap2.fwdRules allActive ((7 : Int), (9 : Int), ()) () (↑x, ()) w (Fin 7 × Fin 9)
  let two := lap2K.gather (lap2K.patAt 0) (lap2K.off 0) ((7 : Int), (9 : Int), ()) () A dx
  let one := lap2K.pullOne (lap2K.patAt 0) (lap2K.off 0) lap2.fwdRules allActive ((7 : Int), (9 : Int), ()) ()
    (↑x, ()) w dx (Fin 7 × Fin 9)
  (maxDiff one two == 0, decide (maxDiff one dx > 0.1))

-- the pullback of the unit cotangent at the node `(1, 1)` of a grid `3 x 4`, from zero: the five points of the
-- node (as `lap2.revDeriv` in `Rev/PatternExample.lean`)
/--
info: [0.000000,1.000000,0.000000,0.000000]
[1.000000,-4.000000,1.000000,0.000000]
[0.000000,1.000000,0.000000,0.000000]
-/
#guard_msgs in
#eval lap2K.pullOne (lap2K.patAt 0) (lap2K.off 0) lap2.fwdRules allActive ((3 : Int), (4 : Int), ()) ()
  (↑(0 : Float64^[3, 4]), ())
  (⊞ (i : Fin 3) (j : Fin 4) => if i.val = 1 ∧ j.val = 1 then (1 : Float) else 0 : Float64^[3, 4])
  (0 : Float64^[3, 4]) (Fin 3 × Fin 4)

-- two outputs per point of a line of 29 points: the cotangent of the outputs is a tensor `R^[29, 2]`
/-- info: (true, true) -/
#guard_msgs in
#eval
  let n := 29
  let x := data 3 (Fin n)
  let w := data 7 (Fin n × Fin 2)
  let dx := data 11 (Fin n)
  let A := gradK.slotBuf grad1.fwdRules allActive ((n : Int), ()) () (↑x, ()) w (Fin n)
  let two := gradK.gather (gradK.patAt 0) (gradK.off 0) ((n : Int), ()) () A dx
  let one := gradK.pullOne (gradK.patAt 0) (gradK.off 0) grad1.fwdRules allActive ((n : Int), ()) () (↑x, ()) w dx
    (Fin n)
  (maxDiff one two == 0, decide (maxDiff one dx > 0.1))

-- a sparse matrix in ELL form times a vector: the input `x` read through the table of the columns (the sources
-- are the entries of `x`; an absent entry of the table is nothing), and the input `val` read by blocks
/-- info: (true, true, true, true, true) -/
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
    let A := ellK.slotBuf ellMul.fwdRules allActive ((t.m : Int), (t.n : Int), ()) (c, p, it, ()) (↑x, ↑val, ()) w
      (Fin t.m)
    let twoX := ellK.gather (ellK.patAt 0) (ellK.off 0) ((t.m : Int), (t.n : Int), ()) (c, p, it, ()) A dx
    let twoV := ellK.gather (ellK.patAt 1) (ellK.off 1) ((t.m : Int), (t.n : Int), ()) (c, p, it, ()) A dval
    let oneX := ellK.pullOne (ellK.patAt 0) (ellK.off 0) ellMul.fwdRules allActive ((t.m : Int), (t.n : Int), ())
      (c, p, it, ()) (↑x, ↑val, ()) w dx (Fin t.m)
    let oneV := ellK.pullOne (ellK.patAt 1) (ellK.off 1) ellMul.fwdRules allActive ((t.m : Int), (t.n : Int), ())
      (c, p, it, ()) (↑x, ↑val, ()) w dval (Fin t.m)
    (t.check, maxDiff oneX twoX == 0, decide (maxDiff oneX dx > 0.1), maxDiff oneV twoV == 0,
      decide (maxDiff oneV dval > 0.1))
  | _, _, _ => (false, false, false, false, false)

/-! ### The theorem -/

section Theorems

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] [ToReal R] [LawfulRealModelOps R]

/-- **The five-point stencil on a matrix: the one launch is the adjoint of the tangent launch.** The pullback
is one launch over the entries of the matrix, from zero; no slot buffer. -/
example (ny nx : Nat) (u : R^[ny, nx]) : letI := rclikeOfOps R
    _root_.HasAdjoint R
      (fun du : R^[ny, nx] => lap2K.tanRun lap2.fwdRules allActive ((ny : Int), (nx : Int), ()) () (↑u, ())
        (↑du, ()) (Fin ny × Fin nx) (Fin ny × Fin nx) (Nat.mul_one _))
      (fun w : R^[ny, nx] => lap2K.pullOne (lap2K.patAt 0) (lap2K.off 0) lap2.fwdRules allActive
        ((ny : Int), (nx : Int), ()) () (↑u, ()) w 0 (Fin ny × Fin nx)) :=
  PatternKernel.Lemmas.hasAdjoint_tanRun_one lap2K lap2.fwdRules allActive
    (fwd_rules_correct% : ∀ r ∈ lap2.fwdRules, PrimRule.Correct r) (lap2.fwdKernel_closed (R := R) ny nx)
    ((ny : Int), (nx : Int), ()) () (↑u, ()) (Fin ny × Fin nx) (Fin ny × Fin nx) (Nat.mul_one _) (fun _ _ => rfl)
    (PatternKernel.Lemmas.smoothRun_of_check lap2K lap2.fwdRules allActive (lap2.fwdKernel_smooth (R := R) ny nx)
      _ _ _ _)
    (a := 0) (p := lap2K.patAt 0) (ha := rfl) _ (fun i od => star5_computes ny nx i od)
    (D := fun du : R^[ny, nx] => ((AnyBuf.ofTensor du, ()) : Ins R lap2K.xTys))
    (hD := fun du => InsOnly.here (InsZero.nil (R := R)) du)

/-- **The one launch accumulates**: into a cotangent `du` it gives `du` plus what it gives into zero (the form
of `HasRevFDerivUpdate`). -/
example (ny nx : Nat) (u w du : R^[ny, nx]) :
    lap2K.pullOne (lap2K.patAt 0) (lap2K.off 0) lap2.fwdRules allActive ((ny : Int), (nx : Int), ()) () (↑u, ())
        w du (Fin ny × Fin nx)
      = du + lap2K.pullOne (lap2K.patAt 0) (lap2K.off 0) lap2.fwdRules allActive ((ny : Int), (nx : Int), ()) ()
        (↑u, ()) w 0 (Fin ny × Fin nx) :=
  PatternKernel.Lemmas.pullOne_add lap2K (lap2K.patAt 0) (lap2K.off 0) lap2.fwdRules allActive
    (fwd_rules_correct% : ∀ r ∈ lap2.fwdRules, PrimRule.Correct r) (lap2.fwdKernel_closed (R := R) ny nx)
    ((ny : Int), (nx : Int), ()) () (↑u, ()) w du (Fin ny × Fin nx) (fun _ _ => rfl)
    (PatternKernel.Lemmas.smoothRun_of_check lap2K lap2.fwdRules allActive (lap2.fwdKernel_smooth (R := R) ny nx)
      _ _ _ _)
    _ (fun i od => star5_computes ny nx i od)

/--
info: 'NumLean.KernelLang.PatternKernel.Lemmas.hasAdjoint_tanRun_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PatternKernel.Lemmas.hasAdjoint_tanRun_one

end Theorems

end NumLeanADKernel.PatternOneExample
