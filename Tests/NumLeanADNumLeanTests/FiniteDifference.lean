/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD
meta import NumLean

/-!
# Finite differences at `Float64`

Shared by the end-to-end tests: `fdGrad`, the central finite-difference gradient of a scalar
function of a tensor, `fdDeriv`, the central finite-difference derivative of a scalar function,
and `maxAbsDiff`, the maximum entrywise distance of two tensors.
-/

@[expose] public section

open NumLean (Tensor Float64 IndexType)

namespace NumLeanADNumLeanTests

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Central finite differences of `f` at `x` with the step `h`. -/
def fdGrad [DecidableEq I] (f : Float64^[I] → Float64) (x : Float64^[I]) (h : Float64) :
    Float64^[I] :=
  Tensor.ofFn fun i =>
    let e : Float64^[I] := Tensor.ofFn fun j => if j = i then h else 0
    (f (x + e) - f (x - e)) / (2 * h)

/-- The central finite difference of the scalar function `f` at `x` with the step `h`. -/
def fdDeriv (f : Float64 → Float64) (x : Float64) (h : Float64) : Float64 :=
  (f (x + h) - f (x - h)) / (2 * h)

/-- `max |aᵢ - bᵢ|` over the entries. -/
def maxAbsDiff (a b : Float64^[I]) : Float64 := Id.run do
  let mut m : Float64 := 0
  for k in List.finRange nI do
    let i := IndexType.fromFin (I := I) k
    let d := Float.abs (a[i] - b[i])
    if d > m then m := d
  return m

end NumLeanADNumLeanTests
