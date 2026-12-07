/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `dot` end to end at `Float64`

`pullbackDot` is the engine's pullback of `x ↦ ⟪x, y⟫`, synthesized under the lawful assumptions
(`assuming … in … rewrite_by simp only [revFDeriv_simproc]`) and freed of them: a program over
`[RealModelOps R Rs]` only (`dr • y` with `Tensor.instSMul` and the operations' `Star R`; before
normalization the `Star R` argument was the one derived from `rclikeOfOps R`), which runs at
`Float64`. `gradDot_spec` is the same synthesis as a theorem at the lawful tier: the engine's
output is definitionally the program. The `#eval`s compare `gradDot` at `Float64` with the exact
gradient `y` and with central finite differences.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of `x ↦ ⟪x, y⟫` at `x`, applied to `dr`: synthesized, then an Ops-tier program
(`x` is unused: the function is linear). -/
def pullbackDot {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y x : R^[n]) (dr : R) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => x.dot y) x).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program, Ops-tier. -/
example {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y x : R^[n]) (dr : R) :
    pullbackDot y x dr = dr • y := rfl

/-- The gradient of `x ↦ ⟪x, y⟫` at `x`. -/
def gradDot {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y x : R^[n]) : R^[n] := pullbackDot y x 1

/-- The program `pullbackDot` is the pullback: the same synthesis, as a theorem at the lawful
tier (the engine's output is definitionally `fun x => (x.dot y, fun dr => pullbackDot y x dr)`). -/
theorem gradDot_spec {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}
    (y : R^[n]) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R^[n] => x.dot y)
      (fun x => (x.dot y, fun dr => pullbackDot y x dr)) := by
  data_synth

/-! ## At `Float64` -/

def y3 : Float64^[3] := ⊞[1.0, 2.0, 3.0]
def x3 : Float64^[3] := ⊞[0.5, -1.0, 2.0]

/-- info: [1.000000,2.000000,3.000000] -/
#guard_msgs in
#eval gradDot y3 x3

/-- info: [1.000000,2.000000,3.000000] -/
#guard_msgs in
#eval fdGrad (fun x => x.dot y3) x3 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradDot y3 x3) y3 ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradDot y3 x3) (fdGrad (fun x => x.dot y3) x3 1e-6) ≤ 1e-6
