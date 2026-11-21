import NumLeanADKernel
import NumLeanKernelOpenCL

/-!
# The derivative launches on an OpenCL device

The forward derivatives that `kernel_fwd` and `Fwd/RuleExample.lean` define, run on device tensors
(`CL Float64`: one device launch of the derivative program, which returns the value and the tangent) and on host
tensors (the interpreter of the launch): the results are equal bit for bit.

* `axpyR.fwd`: `a x + y`, no shared array;
* `dotPartials.fwdDeriv`: the lanes of the dot product (an accumulator, `fma`, a shared array with its tangent
  array, barriers, the halving tree).

It needs a device at build time, so it is not a default target: `lake build NumLeanADKernelDevice`.
(`CL Float64` has no `RealModelOps`, so the functions stated with the bundle do not run on it yet.)
-/

open KernelLang NumLean NumLean.Tensor NumLean.OpenCL NumLeanAD NumLeanADKernel.CommandExample

namespace NumLeanADKernelDevice

def xh : Float64^[1000] := Tensor.ofFn fun i => (i.val.toFloat + 1 : Float) * 0.001
def yh : Float64^[1000] := Tensor.ofFn fun i => (2 : Float) - (i.val.toFloat : Float) * 0.0005
def dxh : Float64^[1000] := Tensor.ofFn fun _ => (1 : Float)
def dyh : Float64^[1000] := Tensor.ofFn fun i => (if i.val % 2 = 0 then 0.5 else -0.25 : Float)

def dotHost := dotPartials.fwdDeriv 4 xh yh (Tensor.replicate 0) dxh dyh

def dotDev : (CL Float64)^[4] × (CL Float64)^[4] :=
  dotPartials.fwdDeriv 4 (Tensor.ofHost xh : (CL Float64)^[1000]) (Tensor.ofHost yh)
    (Tensor.ofHost (Tensor.replicate 0 : Float64^[4])) (Tensor.ofHost dxh) (Tensor.ofHost dyh)

def axpyHost := NumLeanADKernel.axpyR.fwd (2 : Float64) xh dxh yh dyh

def axpyDev : (CL Float64)^[1000] × (CL Float64)^[1000] :=
  NumLeanADKernel.axpyR.fwd (2 : CL Float64) (Tensor.ofHost xh) (Tensor.ofHost dxh) (Tensor.ofHost yh)
    (Tensor.ofHost dyh)

-- the partial dot products of four groups and their tangents, on the host
/--
info: (#[62.995840, 177.290624, 274.808192, 319.238844], #[499.744000, 475.168000, 450.592000, 387.121000])
-/
#guard_msgs in
#eval (dotHost.1.data.toArray, dotHost.2.data.toArray)

-- device = host, values and tangents, for both programs
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval ((Tensor.toHost dotDev.1 : Float64^[4]).data.toArray == dotHost.1.data.toArray,
  (Tensor.toHost dotDev.2 : Float64^[4]).data.toArray == dotHost.2.data.toArray,
  (Tensor.toHost axpyDev.1 : Float64^[1000]).data.toArray == axpyHost.1.data.toArray,
  (Tensor.toHost axpyDev.2 : Float64^[1000]).data.toArray == axpyHost.2.data.toArray)

end NumLeanADKernelDevice
