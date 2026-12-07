/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `sin`, `cos`, `tanh` end to end at `Float64`

The engine's pullbacks of `sin`, `cos`, `tanh` at the scalar `R` itself (`fun x : R => ROps.sin x`,
the `simple` rules of `Rules/Trig.lean` through `assuming`), synthesized under the lawful
assumptions and freed of them, run at `Float64` against the exact derivatives and against central
finite differences (`tanh` at `0.3`, well inside its range: `tanh' 0.3 ≈ 0.915`). The compositions
(`sin (x * x)`, `tanh (x * x)`) are pinned through the simproc in `TrigRuleTest.lean`.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps Float64)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of `sin x` at `x`, applied to `dr`. -/
def pullbackSin {R Rs : Type} [RealModelOps R Rs] (x dr : R) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R => ROps.sin x) x).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The extracted program: `dr * cos x`. -/
example {R Rs : Type} [RealModelOps R Rs] (x dr : R) : pullbackSin x dr = dr * ROps.cos x := rfl

set_option linter.unusedVariables false in
/-- The pullback of `cos x` at `x`, applied to `dr`. -/
def pullbackCos {R Rs : Type} [RealModelOps R Rs] (x dr : R) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R => ROps.cos x) x).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The extracted program: `dr * -sin x`. -/
example {R Rs : Type} [RealModelOps R Rs] (x dr : R) : pullbackCos x dr = dr * -ROps.sin x := rfl

set_option linter.unusedVariables false in
/-- The pullback of `tanh x` at `x`, applied to `dr`. -/
def pullbackTanh {R Rs : Type} [RealModelOps R Rs] (x dr : R) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R => ROps.tanh x) x).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The extracted program: `dr * (1 - t * t)` with `t := tanh x`. -/
example {R Rs : Type} [RealModelOps R Rs] (x dr : R) :
    pullbackTanh x dr = dr * (1 - ROps.tanh x * ROps.tanh x) := rfl

/-! ## At `Float64` -/

/-- info: 0.955336 -/
#guard_msgs in
#eval pullbackSin (0.3 : Float64) 1

/-- info: -0.295520 -/
#guard_msgs in
#eval pullbackCos (0.3 : Float64) 1

/-- info: 0.915137 -/
#guard_msgs in
#eval pullbackTanh (0.3 : Float64) 1

/-- info: true -/
#guard_msgs in
#eval Float.abs (pullbackSin (0.3 : Float64) 1 - ROps.cos (0.3 : Float64)) ≤ 1e-15

/-- info: true -/
#guard_msgs in
#eval Float.abs (pullbackTanh (0.3 : Float64) 1 - 1 / (ROps.cosh (0.3 : Float64) ^ 2)) ≤ 1e-15

/-- info: true -/
#guard_msgs in
#eval Float.abs (pullbackSin (0.3 : Float64) 1 - fdDeriv ROps.sin 0.3 1e-6) ≤ 1e-9

/-- info: true -/
#guard_msgs in
#eval Float.abs (pullbackCos (0.3 : Float64) 1 - fdDeriv ROps.cos 0.3 1e-6) ≤ 1e-9

/-- info: true -/
#guard_msgs in
#eval Float.abs (pullbackTanh (0.3 : Float64) 1 - fdDeriv ROps.tanh 0.3 1e-6) ≤ 1e-9
