import NumLeanADKernelDevice.Backend

/-!
# Pattern kernels on the device: stencils on a line, on a matrix, on a tensor with three axes

The forward and reverse derivatives that `kernel_rev` generates for the stencils of
`NumLeanADKernel/Rev/PatternExample.lean` (`quad1`, `lap1`, `slope1` under `0 < eps`, `react` with two inputs,
`grad1` with two outputs, `lap2`, `flux2`, `lap3`), computed by one generic function on four scalars: host
`Float64` and host `Float32` (NumLean's interpreter of the kernel language, `instKernelOpsDefault`), `CL Float64`
and `CL Float32` (one launch of NumLean's generated OpenCL per kernel, NumLeanOpenCL's `KernelOps`). Each check is

1. **the value, the tangent and the pullback on the device are those of the host, bit for bit**, at `Float64` and
   at `Float32`. The device runs the same operations in the same order: the generated text is the program the
   interpreter runs (`FP_CONTRACT OFF`, no `fma` that the program does not call, the sums of launch B in the order
   of the backward slots), and `+ - * /` and `sqrt` are correctly rounded on both;
2. **`CL Float32` is within `2e-6` of host `Float64`** (relative to the largest entry of each result): this is
   the rounding of `Float32` (unit roundoff `6e-8`, a few operations per entry), since by 1 the device is the
   host's `Float32`;
3. **the dot-product test on the device**: `⟪tangent(v), w⟫ = ⟪v, pullback(w)⟫`, both dot products by the
   device's `TensorRingOps` (NumLean's lanes, with `fma`), to `1e-12` at `Float64` and `1e-5` at `Float32`
   (relative). The device's dot products are not the host's bit for bit (another order of the sum), so they are
   compared within these tolerances, not as bits.

The sizes are small: the host side is the interpreter, at build time.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLean.OpenCL NumLeanAD NumLeanADKernel
open NumLeanADKernel.PatternExample NumLeanADKernelDevice.Backend

namespace NumLeanADKernelDevice

section

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] [Backend R Rs]

/-- `quad1` on a line of `n` points. -/
def runQuad (n : Nat) : Run :=
  let x : R^[n] := up (data 3 (Fin n))
  let v : R^[n] := up (data 5 (Fin n))
  let w : R^[n] := up (data 7 (Fin n))
  let t := (quad1.fwdDeriv x v).2
  let g := (quad1.revDeriv x).2 w
  { outs := [down (quad1 x), down t, down g], dot := (down1 (t.dot w), down1 (v.dot g)) }

/-- `lap1` on a line of `n` points, and the pullback accumulated into a cotangent in place. -/
def runLap1 (n : Nat) : Run :=
  let x : R^[n] := up (data 1 (Fin n))
  let v : R^[n] := up (data 2 (Fin n))
  let w : R^[n] := up (data 3 (Fin n))
  let dx : R^[n] := up (data 4 (Fin n))
  let t := (lap1.fwdDeriv x v).2
  let g := (lap1.revDeriv x).2 w
  { outs := [down (lap1 x), down t, down g, down (lap1.pullbackInto x w dx)],
    dot := (down1 (t.dot w), down1 (v.dot g)) }

/-- `slope1` (a square root and a division) at `eps = 1/4`. -/
def runSlope (n : Nat) : Run :=
  let eps : R := up1 0.25
  let x : R^[n] := up (data 43 (Fin n))
  let v : R^[n] := up (data 47 (Fin n))
  let w : R^[n] := up (data 53 (Fin n))
  let t := (slope1.fwdDeriv eps x v).2
  let g := (slope1.revDeriv eps x).2 w
  { outs := [down (slope1 eps x), down t, down g], dot := (down1 (t.dot w), down1 (v.dot g)) }

/-- `react`: one input through the stencil, one at the own index; both differentiated. -/
def runReact (n : Nat) : Run :=
  let u : R^[n] := up (data 3 (Fin n))
  let a : R^[n] := up (data 5 (Fin n))
  let du : R^[n] := up (data 7 (Fin n))
  let da : R^[n] := up (data 11 (Fin n))
  let w : R^[n] := up (data 13 (Fin n))
  let t := (react.fwdDeriv u a du da).2
  let (gu, ga) := (react.revDeriv u a).2 w
  { outs := [down (react u a), down t, down gu, down ga], dot := (down1 (t.dot w), down1 (du.dot gu + da.dot ga)) }

/-- `grad1`: two outputs per point, a tensor `R^[n, 2]`. -/
def runGrad (n : Nat) : Run :=
  let x : R^[n] := up (data 3 (Fin n))
  let v : R^[n] := up (data 5 (Fin n))
  let w : R^[n, 2] := up (data 7 (Fin n × Fin 2))
  let t := (grad1.fwdDeriv x v).2
  let g := (grad1.revDeriv x).2 w
  { outs := [down (grad1 x), down t, down g], dot := (down1 (t.dot w), down1 (v.dot g)) }

/-- `lap2` on a grid `ny x nx`. -/
def runLap2 (ny nx : Nat) : Run :=
  let x : R^[ny, nx] := up (data 1 (Fin ny × Fin nx))
  let v : R^[ny, nx] := up (data 2 (Fin ny × Fin nx))
  let w : R^[ny, nx] := up (data 3 (Fin ny × Fin nx))
  let t := (lap2.fwdDeriv ny nx x v).2
  let g := (lap2.revDeriv ny nx x).2 w
  { outs := [down (lap2 ny nx x), down t, down g], dot := (down1 (t.dot w), down1 (v.dot g)) }

/-- `flux2`, `(1 + u²) Δu`, on a grid `ny x nx`. -/
def runFlux (ny nx : Nat) : Run :=
  let x : R^[ny, nx] := up (data 11 (Fin ny × Fin nx))
  let v : R^[ny, nx] := up (data 13 (Fin ny × Fin nx))
  let w : R^[ny, nx] := up (data 17 (Fin ny × Fin nx))
  let t := (flux2.fwdDeriv ny nx x v).2
  let g := (flux2.revDeriv ny nx x).2 w
  { outs := [down (flux2 ny nx x), down t, down g], dot := (down1 (t.dot w), down1 (v.dot g)) }

/-- `lap3` on a grid `nz x ny x nx`. -/
def runLap3 (nz ny nx : Nat) : Run :=
  let x : R^[nz, ny, nx] := up (data 1 (Fin nz × Fin ny × Fin nx))
  let v : R^[nz, ny, nx] := up (data 2 (Fin nz × Fin ny × Fin nx))
  let w : R^[nz, ny, nx] := up (data 3 (Fin nz × Fin ny × Fin nx))
  let t := (lap3.fwdDeriv nz ny nx x v).2
  let g := (lap3.revDeriv nz ny nx x).2 w
  { outs := [down (lap3 nz ny nx x), down t, down g], dot := (down1 (t.dot w), down1 (v.dot g)) }

end

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval four% runQuad 101

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval four% runLap1 101

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval four% runSlope 101

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval four% runReact 101

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval four% runGrad 101

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval four% runLap2 13 11

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval four% runFlux 13 11

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval four% runLap3 5 6 7

end NumLeanADKernelDevice
