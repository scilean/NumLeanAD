import NumLeanADKernelDevice.Backend

/-!
# Pattern kernels through tables on the device: a P1 mesh energy, a sparse matrix in ELL form

The kernels of `NumLeanADKernel/Rev/PatternExample.lean` that read an input through a table in buffers of
integers (the connectivity and its transpose), on the four scalars of `Backend.lean`, with the checks of
`verdict`:

* `p1Energy`: the energies of the triangles of a mesh from the values at their nodes; the pullback is the
  assembly of the nodal residual (launch B over the nodes, through the transpose of the connectivity);
* `ellMul`: a matrix in ELL form times a vector, differentiated in the vector (a table) and in the values (the
  block pattern) at once: launch A once, launch B for each input; also the pullback accumulated in place.

The tables are host buffers of `Int32`, uploaded by the launch (NumLeanOpenCL: `AnyBuf` of integers on the host).
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLean.OpenCL NumLeanAD NumLeanADKernel
open NumLeanADKernel.PatternExample

namespace NumLeanADKernelDevice

section

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] [Backend R Rs]

open Backend

/-- `p1Energy` on the strip mesh of `2 q` triangles (one slot of every seventh triangle empty). -/
def runP1 (q : Nat) : Run :=
  let t := stripMesh q
  match t.connBuf? (R := R), t.ptrBuf? (R := R), t.itemsBuf? (R := R) with
  | some c, some p, some it =>
    let a : R^[t.m] := up (Tensor.ofFn fun i => 1.0 + 0.1 * i.val.toFloat)
    let u : R^[t.n] := up (data 19 (Fin t.n))
    let v : R^[t.n] := up (data 23 (Fin t.n))
    let w : R^[t.m] := up (data 29 (Fin t.m))
    let tg := (p1Energy.fwdDeriv t a c p it u v).2
    let g := (p1Energy.revDeriv t a c p it u).2 w
    { outs := [down (p1Energy t a c p it u), down tg, down g], dot := (down1 (tg.dot w), down1 (v.dot g)) }
  | _, _, _ => { outs := [], dot := (0, 1) }

/-- `ellMul` on `q` rows and columns, in the vector and the values at once. -/
def runEll (q : Nat) : Run :=
  let t := ellCols q
  match t.connBuf? (R := R), t.ptrBuf? (R := R), t.itemsBuf? (R := R) with
  | some c, some p, some it =>
    let val : R^[t.m * 3] := up (data 31 (Fin (t.m * 3)))
    let x : R^[t.n] := up (data 37 (Fin t.n))
    let w : R^[t.m] := up (data 41 (Fin t.m))
    let dx : R^[t.n] := up (data 43 (Fin t.n))
    let dval : R^[t.m * 3] := up (data 47 (Fin (t.m * 3)))
    let tg := (ellMul.fwdDeriv t c p it x val dx dval).2
    let (gx, gv) := (ellMul.revDeriv t c p it x val).2 w
    let (ix, iv) := ellMul.pullbackInto t c p it x val w dx dval
    { outs := [down (ellMul t c p it x val), down tg, down gx, down gv, down ix, down iv],
      dot := (down1 (tg.dot w), down1 (dx.dot gx + dval.dot gv)) }
  | _, _, _ => { outs := [], dot := (0, 1) }

end

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval four% runP1 20

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval four% runEll 47

end NumLeanADKernelDevice
