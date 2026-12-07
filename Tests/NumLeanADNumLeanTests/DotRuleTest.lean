/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `dot` rules through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R` the engine applies
`Tensor.dot.arg_a0a1.*` to `fun x => x.dot y` (one argument constant) and `fun x => x.dot x`; the
outputs are pinned through the simproc forms, which close the stated equalities.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open NumLeanAD NumLeanADNumLeanTests

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ} (y : R^[n])

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x.dot y) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => x.dot y) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => x.dot y) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x.dot x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => x.dot x) f' := ⟨_, by data_synth⟩

/-- The engine's reverse output for `x ↦ ⟪x, y⟫` is `dr ↦ dr • y` (`simp` closes the goal by
`rfl` after the simproc: the output is this up to `let`s). -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => x.dot y)) =
    (letI := rclikeOfOps R; fun x => (x.dot y, fun dr => dr • y)) := by
  simp only [revFDeriv_simproc]

/-- The forward output for `x ↦ ⟪x, y⟫` (the constant argument's `0` tangent is removed: `dot_zero_right`). -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => x.dot y)) =
    (letI := rclikeOfOps R; fun x dx => (x.dot y, dx.dot y)) := by
  simp only [fwdFDeriv_simproc]

/-- `x ↦ ⟪x, x⟫`: both arguments. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => x.dot x)) =
    (letI := rclikeOfOps R; fun x => (x.dot x, fun dr => dr • x + dr • x)) := by
  simp only [revFDeriv_simproc]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): the constant argument's pullback is dropped as a dead `let`.
/--
info: fun x =>
  let y₁ := x.dot y;
  (y₁, fun dy =>
    let dy := dy • y;
    dy)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x.dot y) f' := ⟨_, by data_synth_trace⟩
