import NumLeanADKernelDevice.Backend

/-!
# The nonlinear diffusion step on the device: a parameter, two steps, the three adjoints, the launches

The step of `NumLeanADKernel/Rev/PatternDiffusionExample.lean` (a five-point stencil with a nonlinear
conductivity on every face and a scalar parameter `κ`, read by the broadcast pattern), on the four scalars of
`Backend.lean`:

* `stepS` (the parameter a scalar `κ : R`, composed by `autodiff` with the broadcast) forward and reverse in the
  state and the parameter at once, with the checks of `verdict`. The cotangent of `κ` is the sum over the items
  that launch B computes in the order of the backward slots, on the device as on the host: bit for bit;
* `twoSteps` (`⟪step (step u κ) κ, y⟫` through the engine): the gradient in the state and the parameter, device
  = host bit for bit (the pullback of the dot product is `y` times the cotangent `1`: no sum of the device's);
* **the three adjoints** of `kernel_rev` (`step`: launch A by the tape, `stepSl`: launch A by one forward run per
  slot, `stepOne`: one launch per input), each device = host bit for bit, and against each other;
* **the launches of one pullback** on `CL Float64` (counted by NumLeanOpenCL's runtime; the inputs on the device
  before), for this step and for the five-point `flux2` of one input.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLean.OpenCL NumLeanAD NumLeanADKernel
open NumLeanADKernel.PatternExample NumLeanADKernel.PatternDiffusionExample

namespace NumLeanADKernelDevice

section

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] [Backend R Rs]

open Backend

/-- `stepS` on a grid `ny x nx` at `κ = 0.8`, in the state and the parameter at once. -/
def runStepS (ny nx : Nat) : Run :=
  let u : R^[ny, nx] := up (data 3 (Fin ny × Fin nx))
  let du : R^[ny, nx] := up (data 5 (Fin ny × Fin nx))
  let w : R^[ny, nx] := up (data 7 (Fin ny × Fin nx))
  let κ : R := up1 0.8
  let dκ : R := up1 (-0.4)
  let t := (stepS.fwdDeriv ny nx u κ (du, dκ)).2
  let (gu, gκ) := (stepS.revDeriv ny nx u κ).2 w
  { outs := [down (stepS ny nx u κ), down t, down gu, #[down1 gκ]],
    dot := (down1 (t.dot w), down1 (du.dot gu + dκ * gκ)) }

/-- The gradient of `twoSteps` in the state and the parameter. -/
def runTwo (ny nx : Nat) : List (Array Float64) :=
  let y : R^[ny, nx] := up (data 17 (Fin ny × Fin nx))
  let u : R^[ny, nx] := up (data 3 (Fin ny × Fin nx))
  let (gu, gκ) := (twoSteps.revDeriv ny nx y u (up1 0.8)).2 1
  [down gu, #[down1 gκ]]

/-- The pullbacks by the three adjoints: the tape, forward runs per slot, one launch per input. -/
def runAdj (ny nx : Nat) : List (Array Float64) :=
  let u : R^[ny, nx] := up (data 3 (Fin ny × Fin nx))
  let κ : R^[1] := up (⊞ _ => (0.8 : Float))
  let w : R^[ny, nx] := up (data 7 (Fin ny × Fin nx))
  let (gT, kT) := (step.revDeriv ny nx u κ).2 w
  let (gS, kS) := (stepSl.revDeriv ny nx u κ).2 w
  let (gO, kO) := (stepOne.revDeriv ny nx u κ).2 w
  [down gT, down kT, down gS, down kS, down gO, down kO]

end

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval four% runStepS 13 11

-- `twoSteps` through the engine: device = host bit for bit, at `Float64` and at `Float32`
/-- info: (true, true) -/
#guard_msgs in
#eval
  (sameBits (runTwo (R := CLFloat64) 13 11) (runTwo (R := Float64) 13 11),
    sameBits (runTwo (R := CLFloat32) 13 11) (runTwo (R := Float32) 13 11))

-- the three adjoints: each is device = host bit for bit at `Float64` and at `Float32`; on the device, forward runs
-- per slot and the one launch are equal bit for bit (the same derivative statement, the terms added in the same
-- order), the tape is not (its reverse sweep associates the products of the chain rule otherwise) and is within
-- `1e-14` at `Float64` (`2.9e-16` on these data) and `1e-6` at `Float32` (`1.6e-7`)
/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval
  let d := runAdj (R := CLFloat64) 13 11
  let d32 := runAdj (R := CLFloat32) 13 11
  (sameBits d (runAdj (R := Float64) 13 11), sameBits d32 (runAdj (R := Float32) 13 11),
    sameBits ((d.drop 2).take 2) (d.drop 4), sameBits ((d32.drop 2).take 2) (d32.drop 4),
    decide (relErr ((d.drop 2).take 2) (d.take 2) < 1e-14), decide (relErr ((d32.drop 2).take 2) (d32.take 2) < 1e-6))

/-- The launches of the forward run, of the tangent (the value and the tangent: two launches) and of one pullback
by each adjoint (the tape, forward runs per slot, the one launch), on `CL Float64`, a grid `ny x nx`, for the
step (two inputs) and for `flux2` (one input). Each pullback is run twice and the second is counted: the first
pullback of a process fills a constant zero tensor once more. -/
def launches (ny nx : Nat) : IO (List Nat × List Nat) := do
  let up {I : Type} {n : Nat} [IndexType I n] (x : Float64^[I]) : IO (CLFloat64^[I]) :=
    inside (fun x => Tensor.ofHost x) x
  let u ← up (data 3 (Fin ny × Fin nx))
  let v ← up (data 5 (Fin ny × Fin nx))
  let w ← up (data 7 (Fin ny × Fin nx))
  let κ ← up (⊞ _ => (0.8 : Float) : Float64^[1])
  let dκ ← up (⊞ _ => (-0.4 : Float) : Float64^[1])
  let twice {β : Type} (f : Unit → β) : IO Nat := do
    let _ ← withLaunches f ()
    return (← withLaunches f ()).2
  let rT := step.revDeriv ny nx u κ
  let rS := stepSl.revDeriv ny nx u κ
  let rO := stepOne.revDeriv ny nx u κ
  let nF ← twice fun _ => step ny nx u κ
  let nD ← twice fun _ => step.fwdDeriv ny nx u κ v dκ
  let nT ← twice fun _ => rT.2 w
  let nS ← twice fun _ => rS.2 w
  let nO ← twice fun _ => rO.2 w
  let fT := flux2.revDeriv ny nx u
  let mF ← twice fun _ => flux2 ny nx u
  let mD ← twice fun _ => flux2.fwdDeriv ny nx u v
  let mT ← twice fun _ => fT.2 w
  let mS ← twice fun _ => flux2K.gather (flux2K.patAt 0) (flux2K.off 0) ((ny : Int), (nx : Int), ()) ()
    (flux2K.slotBuf flux2.fwdRules allActive ((ny : Int), (nx : Int), ()) () (AnyBuf.ofTensor u, ()) w
      (Fin ny × Fin nx)) (0 : CLFloat64^[ny, nx])
  let mO ← twice fun _ => flux2K.pullOne (flux2K.patAt 0) (flux2K.off 0) flux2.fwdRules allActive
    ((ny : Int), (nx : Int), ()) () (AnyBuf.ofTensor u, ()) w (0 : CLFloat64^[ny, nx])
    (Fin ny × Fin nx)
  return ([nF, nD, nT, nS, nO], [mF, mD, mT, mS, mO])

-- `[forward, tangent, tape, slots, one]`. A pullback is one fill of the zero cotangent of the state (the
-- cotangent of the parameter `R^[1]` is a constant zero, copied) and: by the tape or by forward runs per slot,
-- launch A and one launch B per input; by the one launch, one launch per input
/-- info: ([1, 2, 4, 4, 3], [1, 2, 3, 3, 2]) -/
#guard_msgs in
#eval launches 13 11

end NumLeanADKernelDevice
