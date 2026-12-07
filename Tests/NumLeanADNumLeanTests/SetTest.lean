/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `Tensor.set` end to end at `Float64`

`pullbackSet` is the engine's pullback of `x ↦ (x.set 0 (x[1] * x[2])).dot y` (the write of a
value that depends on the tensor, then a contraction), synthesized under the lawful assumptions and
freed of them (`assuming … rewrite_by simp -zeta only [revFDeriv_simproc, ops_simp]`): a program over
`[RealModelOps R Rs]` only, run at `Float64` against the exact gradient
`(0, y₀ x₂ + y₁, y₀ x₁ + y₂)` and central finite differences.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64)
open NumLeanAD NumLeanADNumLeanTests

/-- The pullback of `x ↦ (x.set 0 (x[1] * x[2])).dot y` at `x`, applied to `dr`. -/
def pullbackSet {R Rs : Type} [RealModelOps R Rs] (y x : R^[3]) (dr : R) : R^[3] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R^[3] =>
      (x.set (0 : Fin 3) (x[(1 : Fin 3)] * x[(2 : Fin 3)])).dot y) x).2 dr
  rewrite_by simp -zeta only [revFDeriv_simproc, ops_simp]

/-! ## At `Float64` -/

def y3 : Float64^[3] := ⊞[1.0, 2.0, 3.0]
def x3 : Float64^[3] := ⊞[0.5, -1.0, 2.0]

def f (x : Float64^[3]) : Float64 := (x.set (0 : Fin 3) (x[(1 : Fin 3)] * x[(2 : Fin 3)])).dot y3

/-- `∇f = (0, y₀ x₂ + y₁, y₀ x₁ + y₂)`: entry `0` is overwritten, so it does not enter. -/
def gradExact (x : Float64^[3]) : Float64^[3] :=
  ⊞[0.0, y3[(0 : Fin 3)] * x[(2 : Fin 3)] + y3[(1 : Fin 3)],
    y3[(0 : Fin 3)] * x[(1 : Fin 3)] + y3[(2 : Fin 3)]]

/-- info: [0.000000,4.000000,2.000000] -/
#guard_msgs in
#eval pullbackSet y3 x3 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackSet y3 x3 1) (gradExact x3) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackSet y3 x3 1) (fdGrad f x3 1e-6) ≤ 1e-6
