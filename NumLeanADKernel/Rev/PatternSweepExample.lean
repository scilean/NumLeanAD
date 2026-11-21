import NumLeanADKernel.Rev.PatternSweep
import NumLeanADKernel.Rev.PatternExample

/-!
# Launch A by one reverse sweep: examples

The kernels of `Rev/PatternExample.lean`, with launch A computed by the reverse sweep of the local function
(`PatternKernel.sweepBody?`, `PatternKernel.slotBufSweep`, `Rev/PatternSweep.lean`) in the place of the loop over
the slots (`PatternKernel.slotBuf`):

* the transformation succeeds on `quadK`, `lap2K`, `flux2K` (a `let`, inlined), `ellK` (two differentiated
  inputs) and `gradK` (two outputs), and it refuses a local function with a `dot` of two slot arrays (`dotK`);
* on `Float64`, in the interpreter, the slot buffer of the sweep is the slot buffer of launch A (the difference
  is below `1e-13`);
* `Lemmas.hasAdjoint_tanRun_sweep` for the stencil on a line: reverse mode with the sweep.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel
open NumLeanADKernel.PatternExample

namespace NumLeanADKernel.PatternSweepExample

/-! ### What is accepted and what is refused -/

example : (quadK.sweepBody? []).isSome = true := by rfl

example : (lap2K.sweepBody? []).isSome = true := by rfl

-- the `let` of the local function is inlined
example : (flux2K.sweepBody? []).isSome = true := by rfl

-- two differentiated inputs: the slots of the second start at `3`
example : (ellK.sweepBody? []).isSome = true := by rfl

-- two outputs
example : (gradK.sweepBody? []).isSome = true := by rfl

/-- A local function outside the grammar of the sweep: the dot product of two slot arrays, an active vector
operation. -/
def dotK : PatternKernel :=
  .ofReal [.int] [] [line3 [], line3 []] (.ret (.dot (.param .here) (.param (.there .here))))

-- it is a straight-line body, and forward mode covers it; the sweep refuses it
example : dotK.fn.inline?.isSome = true := by rfl

example : (dotK.sweepBody? []).isSome = false := by rfl

/-! ### The slot buffer of the sweep is the slot buffer of launch A -/

-- the slot buffer at the point of `Rev/PatternExample.lean`: the item `i` stores `(xᵢ₊₁, 2 xᵢ, xᵢ₋₁) wᵢ`
/--
info: [2.000000,2.000000,0.000000,3.000000,4.000000,1.000000,4.000000,6.000000,2.000000,0.000000,8.000000,3.000000]
-/
#guard_msgs in
#eval
  match quadK.sweepBody? [] with
  | some b =>
    quadK.slotBufSweep b ((4 : Int), ()) () (AnyBuf.ofTensor (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[4]), ())
      (⊞ _ => (1 : Float) : Float64^[4]) (Fin 4)
  | none => 0

/-- info: true -/
#guard_msgs in
#eval
  match quadK.sweepBody? [] with
  | some b =>
    let x := data 3 (Fin 29)
    let w := data 7 (Fin 29)
    decide (maxDiff (quadK.slotBufSweep b ((29 : Int), ()) () (AnyBuf.ofTensor x, ()) w (Fin 29))
      (quadK.slotBuf [] allActive ((29 : Int), ()) () (AnyBuf.ofTensor x, ()) w (Fin 29)) < 1e-13)
  | none => false

/-- info: true -/
#guard_msgs in
#eval
  match lap2K.sweepBody? [] with
  | some b =>
    let u := data 2 (Fin 7 × Fin 9)
    let w := data 3 (Fin 7 × Fin 9)
    decide (maxDiff (lap2K.slotBufSweep b ((7 : Int), (9 : Int), ()) () (AnyBuf.ofTensor u, ()) w (Fin 7 × Fin 9))
      (lap2K.slotBuf [] allActive ((7 : Int), (9 : Int), ()) () (AnyBuf.ofTensor u, ()) w (Fin 7 × Fin 9)) < 1e-13)
  | none => false

-- a nonlinear local function with a `let`
/-- info: true -/
#guard_msgs in
#eval
  match flux2K.sweepBody? [] with
  | some b =>
    let u := data 5 (Fin 7 × Fin 9)
    let w := data 11 (Fin 7 × Fin 9)
    decide (maxDiff (flux2K.slotBufSweep b ((7 : Int), (9 : Int), ()) () (AnyBuf.ofTensor u, ()) w (Fin 7 × Fin 9))
      (flux2K.slotBuf [] allActive ((7 : Int), (9 : Int), ()) () (AnyBuf.ofTensor u, ()) w (Fin 7 × Fin 9)) < 1e-13)
  | none => false

-- two differentiated inputs, the first through a table
/-- info: true -/
#guard_msgs in
#eval
  let t := ellCols 23
  match ellK.sweepBody? [], t.connBuf? (R := Float64), t.ptrBuf? (R := Float64), t.itemsBuf? (R := Float64) with
  | some b, some c, some p, some it =>
    let val := data 31 (Fin (t.m * 3))
    let x := data 37 (Fin t.n)
    let w := data 41 (Fin t.m)
    decide (maxDiff
      (ellK.slotBufSweep b ((t.m : Int), (t.n : Int), ()) (c, p, it, ()) (AnyBuf.ofTensor x, AnyBuf.ofTensor val, ())
        w (Fin t.m))
      (ellK.slotBuf [] allActive ((t.m : Int), (t.n : Int), ()) (c, p, it, ())
        (AnyBuf.ofTensor x, AnyBuf.ofTensor val, ()) w (Fin t.m)) < 1e-13)
  | _, _, _, _ => false

-- two outputs: the cotangent of the outputs is a tensor `R^[n, 2]`
/-- info: true -/
#guard_msgs in
#eval
  match gradK.sweepBody? [] with
  | some b =>
    let x := data 3 (Fin 29)
    let w := data 7 (Fin 29 × Fin 2)
    decide (maxDiff (gradK.slotBufSweep b ((29 : Int), ()) () (AnyBuf.ofTensor x, ()) w (Fin 29))
      (gradK.slotBuf [] allActive ((29 : Int), ()) () (AnyBuf.ofTensor x, ()) w (Fin 29)) < 1e-13)
  | none => false

/-! ### Reverse mode with the sweep -/

/-- The inlined local function of the stencil on a line. -/
def quadE : Expr quadK.lsig [] (.vec quadK.outs) := quadK.fn.inline?.getD (.vconst (.litNat 0))

/-- The local function of the stencil on a line is a straight-line body. -/
theorem quadE_eq : quadK.fn.inline? = some quadE := by rfl

/-- The program of the sweep of the stencil on a line. -/
def quadSweep : Body (quadK.sigP (.real :: quadK.xTys)) [] (.vec quadK.slots) :=
  (quadK.sweepBody? []).getD (.ret (.vconst (.litNat 0)))

/-- The sweep of the stencil on a line succeeds. -/
theorem quadSweep_eq : quadK.sweepBody? [] = some quadSweep := by rfl

section Theorems

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] [ToReal R] [LawfulRealModelOps R] {n : Nat}

/-- **Reverse mode of the stencil on a line with launch A by the sweep**: the tangent launch has the adjoint
that is the launch of the sweep followed by the transposed gather. -/
example (x : R^[n]) : letI := rclikeOfOps R
    _root_.HasAdjoint R
      (fun dx : R^[n] => quadK.tanRun [] allActive ((n : Int), ()) () (AnyBuf.ofTensor x, ())
        (AnyBuf.ofTensor dx, ()) (Fin n) (Fin n) (Nat.mul_one n))
      (fun w : R^[n] => quadK.gather (line3 []) (quadK.off 0) ((n : Int), ()) ()
        (quadK.slotBufSweep quadSweep ((n : Int), ()) () (AnyBuf.ofTensor x, ()) w (Fin n)) 0) :=
  PatternKernel.Lemmas.hasAdjoint_tanRun_sweep quadK [] allActive (fun _ h => nomatch h) (by rfl) quadE_eq
    quadSweep_eq ((n : Int), ()) () (AnyBuf.ofTensor x, ()) (Fin n) (Fin n) (Nat.mul_one n)
    (PatternKernel.Lemmas.smoothRun_of_check quadK [] allActive (by rfl) _ _ _ _) allActive
    (PatternKernel.Lemmas.smoothRun_of_check (quadK.withFn quadE) [] allActive (by rfl) _ _ _ _)
    (a := 0) (ha := rfl) (Rel.shift1D n n 3 fun k => (k : Int) - 1) (fun _ _ => line3_computes [] n _ rfl)
    (D := fun dx => (AnyBuf.ofTensor dx, ())) (hD := fun dx => InsOnly.here InsZero.nil dx)

end Theorems

end NumLeanADKernel.PatternSweepExample
