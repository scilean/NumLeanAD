/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADTests.SilentSorry
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `exp`, `log`, `sqrt` end to end at `Float64`

The engine's pullbacks of `exp`, `log`, `sqrt` at the scalar `R` itself (`fun x : R => ROps.exp x`,
the `simple` rules of `Rules/RealFun.lean` through `assuming`), synthesized under the lawful
assumptions and freed of them, run at `Float64` against the exact derivatives and against central
finite differences at `x = 0.3` (`log` and `sqrt` carry the side condition `x ≠ 0`, closed by
`silent_sorry`, as in `RealFunRuleTest.lean`). The compositions are pinned through the simproc in
`RealFunRuleTest.lean`.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps Float64)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of `exp x` at `x`, applied to `dr`. -/
def pullbackExp {R Rs : Type} [RealModelOps R Rs] (x dr : R) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R => ROps.exp x) x).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The extracted program: `dr * exp x`. -/
example {R Rs : Type} [RealModelOps R Rs] (x dr : R) : pullbackExp x dr = dr * ROps.exp x := rfl

set_option linter.unusedVariables false in
/-- The pullback of `log x` at `x`, applied to `dr`. -/
def pullbackLog {R Rs : Type} [RealModelOps R Rs] (x dr : R) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R => ROps.log x) x).2 dr
  rewrite_by simp (disch := silent_sorry) only [revFDeriv_simproc, ops_simp]

/-- The extracted program: `dr * x⁻¹`. -/
example {R Rs : Type} [RealModelOps R Rs] (x dr : R) : pullbackLog x dr = dr * x⁻¹ := rfl

set_option linter.unusedVariables false in
/-- The pullback of `sqrt x` at `x`, applied to `dr`. -/
def pullbackSqrt {R Rs : Type} [RealModelOps R Rs] (x dr : R) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R => ROps.sqrt x) x).2 dr
  rewrite_by simp (disch := silent_sorry) only [revFDeriv_simproc, ops_simp]

/-- The extracted program: `dr * (1 / (2 * sqrt x))`. -/
example {R Rs : Type} [RealModelOps R Rs] (x dr : R) :
    pullbackSqrt x dr = dr * (1 / (2 * ROps.sqrt x)) := rfl

/-! ## At `Float64` -/

/-- info: 1.349859 -/
#guard_msgs in
#eval pullbackExp (0.3 : Float64) 1

/-- info: 3.333333 -/
#guard_msgs in
#eval pullbackLog (0.3 : Float64) 1

/-- info: 0.912871 -/
#guard_msgs in
#eval pullbackSqrt (0.3 : Float64) 1

/-- info: true -/
#guard_msgs in
#eval Float.abs (pullbackExp (0.3 : Float64) 1 - ROps.exp (0.3 : Float64)) ≤ 1e-15

/-- info: true -/
#guard_msgs in
#eval Float.abs (pullbackLog (0.3 : Float64) 1 - 1 / 0.3) ≤ 1e-15

/-- info: true -/
#guard_msgs in
#eval Float.abs (pullbackSqrt (0.3 : Float64) 1 - 1 / (2 * ROps.sqrt (0.3 : Float64))) ≤ 1e-15

/-- info: true -/
#guard_msgs in
#eval Float.abs (pullbackExp (0.3 : Float64) 1 - fdDeriv ROps.exp 0.3 1e-6) ≤ 1e-9

/-- info: true -/
#guard_msgs in
#eval Float.abs (pullbackLog (0.3 : Float64) 1 - fdDeriv ROps.log 0.3 1e-6) ≤ 1e-8

/-- info: true -/
#guard_msgs in
#eval Float.abs (pullbackSqrt (0.3 : Float64) 1 - fdDeriv ROps.sqrt 0.3 1e-6) ≤ 1e-9
