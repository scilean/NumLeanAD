/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `x ^ 2` and `x ^ 5` end to end at `Float64`

The derivatives extracted with `assuming`, pinned, and run against finite differences.
-/

open NumLean (RealModelOps LawfulRealModelOps ToReal Float64)
open NumLeanAD NumLeanADNumLeanTests

/-- The derivative of `x ↦ x ^ 2`. -/
def dSq {R Rs : Type} [RealModelOps R Rs] (x : R) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R => x ^ 2) x).2 1
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The extracted program: `x` read once. -/
example {R Rs : Type} [RealModelOps R Rs] (x : R) : dSq x = 2 * x := rfl

/-- The derivative of `x ↦ x ^ 5`. -/
def dPow5 {R Rs : Type} [RealModelOps R Rs] (x : R) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R => x ^ 5) x).2 1
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- info: true -/
#guard_msgs in
#eval Float.abs (dSq (1.7 : Float64) - fdDeriv (fun x => x ^ 2) 1.7 1e-6) ≤ 1e-8

/-- info: true -/
#guard_msgs in
#eval Float.abs (dPow5 (1.7 : Float64) - fdDeriv (fun x => x ^ 5) 1.7 1e-6) ≤ 1e-6
