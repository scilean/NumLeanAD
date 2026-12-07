/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `Platform.select` end to end: generic, at `Float64`, at `ℝ`

The pullback of `x ↦ Platform.select R (x.dot x) ((x + x).dot x)` (code generic in the model that
runs one algorithm on the `cpu` and another on a device), synthesized under the lawful assumptions
and freed of them:
* (a) generic in the model, the program is the selection of the two branches' pullbacks (`rfl`);
* (b) at `Float64` it is the `cpu` branch's program by `rfl` (`platform Float64 = .cpu`), and runs
  against the exact gradient `2 • x` and central finite differences of `x.dot x`;
* (c) at `ℝ` the selection does not reduce (`Platform.undetermined`): neither branch's program can
  be proved to be the derivative alone, and a theorem about it is proved for both branches
  (`split_platform`).
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps Float64 Platform HasPlatform platform)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of the selection at `x`, applied to `dr`. -/
def pullbackSelDot {R Rs : Type} [RealModelOps R Rs] (x : R^[2]) (dr : R) : R^[2] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R^[2] => Platform.select R (x.dot x) ((x + x).dot x)) x).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- (a) Generic in the model: the selection of the two branches' pullbacks. -/
example {R Rs : Type} [RealModelOps R Rs] (x : R^[2]) (dr : R) :
    pullbackSelDot x dr =
      Platform.select R (dr • x + dr • x) (dr • (x + x) + dr • x + dr • x) := rfl

/-! ## (b) At `Float64`: the `cpu` branch -/

/-- The program at `Float64` is the `cpu` branch's, by `rfl`. -/
example (x : Float64^[2]) (dr : Float64) : pullbackSelDot x dr = dr • x + dr • x := rfl

def x2 : Float64^[2] := ⊞[0.5, -1.5]

/-- info: [1.000000,-3.000000] -/
#guard_msgs in
#eval pullbackSelDot x2 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackSelDot x2 1) ((2 : Float64) • x2) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackSelDot x2 1) (fdGrad (fun x => x.dot x) x2 1e-6) ≤ 1e-6

/-! ## (c) At `ℝ`: both branches -/

/-- The program at `ℝ` is still the selection: no branch is chosen. -/
example (x : ℝ^[2]) (dr : ℝ) :
    pullbackSelDot x dr =
      Platform.select ℝ (dr • x + dr • x) (dr • (x + x) + dr • x + dr • x) := rfl

/-- Neither branch alone is the program at `ℝ`: `rfl` and `simp` fail. -/
example : True := by
  fail_if_success
    have : ∀ (x : ℝ^[2]) (dr : ℝ), pullbackSelDot x dr = dr • x + dr • x := fun _ _ => rfl
  fail_if_success
    have : ∀ (x : ℝ^[2]) (dr : ℝ), pullbackSelDot x dr = dr • (x + x) + dr • x + dr • x :=
      fun _ _ => rfl
  fail_if_success
    have : ∀ (x : ℝ^[2]) (dr : ℝ), pullbackSelDot x dr = dr • x + dr • x := by
      intro x dr; simp [pullbackSelDot]
  trivial

/-- A theorem at `ℝ` about the derivative is proved on both platforms: the pullback at `0`
vanishes, in the `cpu` branch and in the `gpu` branch. -/
theorem pullbackSelDot_zero_real (dr : ℝ) : pullbackSelDot (0 : ℝ^[2]) dr = 0 := by
  show Platform.select ℝ (dr • (0 : ℝ^[2]) + dr • 0) (dr • ((0 : ℝ^[2]) + 0) + dr • 0 + dr • 0) = 0
  split_platform <;> simp
