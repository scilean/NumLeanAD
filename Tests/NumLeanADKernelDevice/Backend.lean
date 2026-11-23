import NumLeanADKernel
import NumLeanOpenCL

/-!
# The scalars of the device tests, and how their results are compared

* **`RealModelOps (CL Float64) (CLBuffer Float64)` and `RealModelOps (CL Float32) (CLBuffer Float32)`**: the
  bundle of NumLean's scalar model, assembled from the instances NumLeanOpenCL has (`ROps`, the storage
  `CLBuffer K`, `TensorType`, `TensorRingOps`, `Axpy`). The pattern kernels of `NumLeanADKernel/Rev/` and the
  functions `kernel_rev` generates are stated with this bundle (and `[KernelOps R]`), so this is all that is
  needed for them to run on the device. NumLeanOpenCL does not declare the bundle (its instance tests pin the
  heads of the instances it has); here it is declared for the tests only.
* **`Backend R Rs`**: moving test data between `Float64` on the host and the scalar `R` (host `Float64`, host
  `Float32`, `CL Float64`, `CL Float32`), so that one generic function computes an example on all four, and its
  results come back as arrays of `Float64` (a `Float32` is exact as a `Float64`).
* `Run` (the results of an example on one scalar), `verdict` (the checks of an example on the four scalars) and
  `four% f a …` (the verdict of `f a …` on host `Float64`, host `Float32`, `CL Float64`, `CL Float32`).
* The comparisons: `sameBits` (bit for bit, `Float.toBits`), `relErr` (the largest difference relative to the
  largest entry of the reference), `withLaunches` (the kernel launches of the OpenCL runtime while an action
  runs, from its counters).
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLean.OpenCL

/-- The model bundle of `CL Float64`, from NumLeanOpenCL's instances. -/
instance instRealModelOpsCLFloat64 : RealModelOps CLFloat64 (CLBuffer Float64) where

/-- The model bundle of `CL Float32`, from NumLeanOpenCL's instances. -/
instance instRealModelOpsCLFloat32 : RealModelOps CLFloat32 (CLBuffer Float32) where

namespace NumLeanADKernelDevice

/-- Test data in and out of the scalar `R`: from `Float64` on the host, and back as `Float64`. -/
class Backend (R : Type) (Rs : outParam Type) [RealModelOps R Rs] where
  /-- A scalar. -/
  up1 : Float64 → R
  /-- A tensor (on the device: one upload). -/
  up : {I : Type} → {n : Nat} → [IndexType I n] → Float64^[I] → R^[I]
  /-- A scalar back (on the device: one sync). -/
  down1 : R → Float64
  /-- The entries of a tensor in row-major order (on the device: one download). -/
  down : {I : Type} → {n : Nat} → [IndexType I n] → R^[I] → Array Float64

/-- A tensor of `Float64` rounded to `Float32`. -/
def to32 {I : Type} {n : Nat} [IndexType I n] (x : Float64^[I]) : Float32^[I] := Tensor.ofFn fun i => x[i].toFloat32

/-- The entries of a tensor of `Float32` as `Float64` (exact). -/
def of32 {I : Type} {n : Nat} [IndexType I n] (x : Float32^[I]) : Array Float64 :=
  (List.finRange n).toArray.map fun i => (x[(IndexType.fromFin i : I)]).toFloat

instance : Backend Float64 (Buffer Float64) where
  up1 x := x
  up x := x
  down1 x := x
  down x := x.data.toArray

instance : Backend Float32 (Buffer Float32) where
  up1 x := x.toFloat32
  up x := to32 x
  down1 x := x.toFloat
  down x := of32 x

instance : Backend CLFloat64 (CLBuffer Float64) where
  up1 x := OpenCLType.toDevice x
  up x := Tensor.ofHost x
  down1 x := OpenCLType.toHost x
  down := fun {I _ _} x => (Tensor.toHost x : Tensor Float64 I).data.toArray

instance : Backend CLFloat32 (CLBuffer Float32) where
  up1 x := OpenCLType.toDevice x.toFloat32
  up x := Tensor.ofHost (to32 x)
  down1 x := (OpenCLType.toHost x : Float32).toFloat
  down := fun {I _ _} x => of32 (Tensor.toHost x : Tensor Float32 I)

/-- Equal bit for bit, entry by entry. -/
def sameBits (a b : List (Array Float64)) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) => x.map Float.toBits == y.map Float.toBits

/-- Every result has an entry that is not zero, and no entry that is not finite (the checks are not vacuous). -/
def nonTrivial (a : List (Array Float64)) : Bool :=
  !a.isEmpty && a.all fun x => x.any (· != 0) && x.all Float.isFinite

/-- The largest difference of the entries, relative to the largest entry of the reference `b` (array by
array). -/
def relErr (a b : List (Array Float64)) : Float64 := Id.run do
  let mut e : Float64 := 0
  for (x, y) in a.zip b do
    let s := y.foldl (fun m v => max m v.abs) 0
    for (p, q) in x.zip y do
      e := max e ((p - q).abs / (if s == 0 then 1 else s))
  return e

/-- `|l - r| / max(|l|, |r|)`: the two sides of the dot-product test. -/
def dotGap (l r : Float64) : Float64 :=
  let s := max l.abs r.abs
  if s == 0 then 0 else (l - r).abs / s

/-- `f a`, evaluated when the action runs, with `a` held by nothing else (`KernelBenchmark.inside` of
NumLeanOpenCL). -/
@[noinline] def inside {α β : Type} (f : α → β) (a : α) : IO β := do
  let r ← IO.mkRef (some a)
  let b ← r.modifyGet fun o => (o.map f, none)
  match b with
  | some b => return b
  | none => throw (IO.userError "NumLeanADKernelDevice: lost")

/-- The kernel launches of the OpenCL runtime while `f a` is evaluated (the inputs in `a` are on the device
before). -/
def withLaunches {α β : Type} (f : α → β) (a : α) : IO (β × Nat) := do
  OpenCL.resetCounters
  let b ← inside f a
  return (b, (← OpenCL.counters).kernelLaunches)

/-- The results of an example on one scalar: the tensors (value, tangent, pullback, …) and the two sides of the
dot-product test. -/
structure Run where
  /-- The results, compared bit for bit. -/
  outs : List (Array Float64)
  /-- `(⟪tangent(v), w⟫, ⟪v, pullback(w)⟫)`. -/
  dot : Float64 × Float64

/-- The verdict of an example computed on the four scalars: the results are not trivial (`nonTrivial`), device =
host bit for bit at `Float64` and at `Float32`, `CL Float32` within `2e-6` of `Float64`, and the dot-product test
on the device at both precisions (`1e-12` and `1e-5`, relative). -/
def verdict (h64 h32 d64 d32 : Run) : Bool × Bool × Bool × Bool × Bool × Bool :=
  (nonTrivial h64.outs, sameBits d64.outs h64.outs, sameBits d32.outs h32.outs,
    decide (relErr d32.outs h64.outs < 2e-6),
    decide (dotGap d64.dot.1 d64.dot.2 < 1e-12), decide (dotGap d32.dot.1 d32.dot.2 < 1e-5))

/-- `four% f a b …`: the verdict of `f a b …` computed on host `Float64`, host `Float32`, `CL Float64` and
`CL Float32`. -/
macro "four% " f:ident args:term:max* : term =>
  `(verdict ($f (R := Float64) $args*) ($f (R := Float32) $args*) ($f (R := CLFloat64) $args*)
    ($f (R := CLFloat32) $args*))

end NumLeanADKernelDevice
