/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `ite` end to end at `Float64`

The engine's pullback of `x ↦ (if n = 0 then x + x else x).dot x`, synthesized under the lawful
assumptions and freed of them, runs at `Float64` against the exact gradients (`4 • x`, `2 • x`) and
against central finite differences in both branches. The branches are tensors: a scalar `ite` over
entries (`if n = 0 then x[0] * x[0] else x[1]`) is synthesized but its product leaves a
`NonAssocSemiring R` that `assuming` cannot normalize (`docs/design/engine-limits.md`, E3); `IteRuleTest.lean` pins the
scalar forms through the simproc.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps Float64)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of `(if n = 0 then x + x else x).dot x` at `x`, applied to `dr`. -/
def pullbackIteDot {R Rs : Type} [RealModelOps R Rs] (n : ℕ) (x : R^[2]) (dr : R) : R^[2] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R^[2] => (if n = 0 then x + x else x).dot x) x).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The extracted program: the `dot` pullback, then the branch of the `ite`. -/
example {R Rs : Type} [RealModelOps R Rs] (n : ℕ) (x : R^[2]) (dr : R) :
    pullbackIteDot n x dr =
      if n = 0 then (dr • if n = 0 then x + x else x) + dr • x + dr • x
      else (dr • if n = 0 then x + x else x) + dr • x := rfl

/-! ## At `Float64` -/

def x2 : Float64^[2] := ⊞[0.5, -1.5]

/-- info: [2.000000,-6.000000] -/
#guard_msgs in
#eval pullbackIteDot 0 x2 1

/-- info: [1.000000,-3.000000] -/
#guard_msgs in
#eval pullbackIteDot 1 x2 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackIteDot 0 x2 1) ((4 : Float64) • x2) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackIteDot 1 x2 1) ((2 : Float64) • x2) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackIteDot 0 x2 1)
  (fdGrad (fun x => (if (0 : ℕ) = 0 then x + x else x).dot x) x2 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackIteDot 1 x2 1)
  (fdGrad (fun x => (if (1 : ℕ) = 0 then x + x else x).dot x) x2 1e-6) ≤ 1e-6
