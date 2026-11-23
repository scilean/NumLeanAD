import NumLeanADKernelDevice.Backend

/-!
# The derivative launches on an OpenCL device

The forward derivatives that `kernel_fwd` and `Fwd/RuleExample.lean` define, run on device tensors
(`CL Float64`: one device launch of the derivative program, which returns the value and the tangent) and on host
tensors (the interpreter of the launch): the results are equal bit for bit.

* `axpyR.fwd`: `a x + y`, no shared array;
* `dotPartials.fwdDeriv`: the lanes of the dot product, NumLean's `dotLanesN8` launched on two vectors
  (`Fwd/CommandExample.lean`: an accumulator, `fma`, a shared array with its tangent array, barriers, the halving
  tree);
* `gemmD.fwdDeriv`: the tiled matrix product on matrices (two shared tile arrays, a barrier in a loop);
* `rsqrtD.revDeriv`: reverse mode, the pullback of a pointwise launch.

It needs a device at build time, so it is not a default target: `lake build NumLeanADKernelDevice`. The
functions here are stated with the separate classes; those stated with the bundle `RealModelOps` (the pattern
kernels: `Pattern.lean`, `Mesh.lean`, `Diffusion.lean`) run on the device with the bundle of `Backend.lean`.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLean.OpenCL NumLeanAD NumLeanADKernel.CommandExample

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

section Gemm

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- `A B`, row-major, by one launch of the tiled product with tiles of 4 (stated with the separate classes, so
that it runs on the device). -/
def gemmD {I J K : Nat} (A : R^[I, K]) (B : R^[K, J]) (zero : R^[I * J]) : R^[I * J] :=
  (gemmTiled 4).run ((I : Int), (J : Int), (K : Int), ()) (↑A, ↑B, ()) [(I + 3) / 4, (J + 3) / 4] zero
    (Gemm.Lemmas.independent 4 I J K _ _ _ _ (I * J))

end Gemm

kernel_fwd gemmD in A B

def Ah : Float64^[9, 7] := ⊞ (i : Fin 9) (j : Fin 7) => ((i.val * 7 + j.val * 3) % 11).toFloat * 0.25 - 1
def Bh : Float64^[7, 10] := ⊞ (i : Fin 7) (j : Fin 10) => ((i.val * 5 + j.val * 2) % 13).toFloat * 0.125 - 0.5
def dAh : Float64^[9, 7] := ⊞ (i : Fin 9) (j : Fin 7) => (if (i.val + j.val) % 2 = 0 then 1 else -0.5 : Float)
def dBh : Float64^[7, 10] := ⊞ (i : Fin 7) (_ : Fin 10) => (i.val.toFloat * 0.1 : Float)

def gemmHost := gemmD.fwdDeriv Ah Bh (Tensor.replicate 0) dAh dBh

def gemmDev : (CL Float64)^[9 * 10] × (CL Float64)^[9 * 10] :=
  gemmD.fwdDeriv (Tensor.ofHost Ah : (CL Float64)^[9, 7]) (Tensor.ofHost Bh : (CL Float64)^[7, 10])
    (Tensor.ofHost (Tensor.replicate 0 : Float64^[9 * 10])) (Tensor.ofHost dAh) (Tensor.ofHost dBh)

-- the tiled matrix product (9 x 7 times 7 x 10, three by three groups): device = host, the value and the tangent
/-- info: (true, true) -/
#guard_msgs in
#eval ((Tensor.toHost gemmDev.1 : Float64^[9 * 10]).data.toArray == gemmHost.1.data.toArray,
  (Tensor.toHost gemmDev.2 : Float64^[9 * 10]).data.toArray == gemmHost.2.data.toArray)

section Rev

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- `x / sqrt(x x + eps)`, entry by entry (stated with the separate classes, so that it runs on the device). -/
def rsqrtD {n : Nat} (eps : R) (x zero : R^[n]) : R^[n] :=
  (NumLeanADKernel.rsqrt 64).run (eps, (n : Int), ()) (↑x, ()) [(n + 63) / 64] zero
    (NumLeanADKernel.CommandExample.rsqrt_independent 64 _ _ _ n)

end Rev

kernel_rev rsqrtD in x (assuming := (heps : 0 < eps))
  (smooth := NumLeanADKernel.rsqrt_smooth 64 eps _ _ _ heps _ _)

def wh : Float64^[1000] := Tensor.ofFn fun i => (Float.ofNat ((i.val * 7) % 13) - 6 : Float)

def revHost := (rsqrtD.revDeriv (0.25 : Float64) xh (Tensor.replicate 0)).2 wh

def revDev : (CL Float64)^[1000] :=
  (rsqrtD.revDeriv (0.25 : CL Float64) (Tensor.ofHost xh) (Tensor.ofHost (Tensor.replicate 0 : Float64^[1000]))).2
    (Tensor.ofHost wh)

-- reverse mode: the pullback of `rsqrtD` is one device launch; device = host
/-- info: true -/
#guard_msgs in
#eval (Tensor.toHost revDev : Float64^[1000]).data.toArray == revHost.data.toArray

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
