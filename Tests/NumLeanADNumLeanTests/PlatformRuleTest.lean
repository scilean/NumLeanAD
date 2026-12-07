/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `Platform.select` rules through the engine

`fun x => Platform.select R (f x) (g x)` at a generic lawful real scalar `R` (code generic in the
model that runs `x.dot x` on the `cpu` and `(x + x).dot x` on a device): the engine selects the rule
(`R` and its `HasPlatform` instance, the model's parent, are pattern variables) and differentiates
both branches; the output is the selection of the two derivatives. Pinned: the three relations
synthesize, the raw reverse and forward outputs (`data_synth_trace`), the normalized outputs through
the simprocs, and the selections of the derivative operators (`revFDeriv_select`, …).
`PlatformTest.lean` runs the extracted program at `Float64` and states the theorem at `ℝ`.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps Platform)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[2] => Platform.select R (x.dot x) ((x + x).dot x)) f' :=
  ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[2] => Platform.select R (x.dot x) ((x + x).dot x)) f' :=
  ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[2] => Platform.select R (x.dot x) ((x + x).dot x)) f' :=
  ⟨_, by data_synth⟩

-- The raw reverse output: both primals, the selection of the values and of the pullbacks.
/--
info: fun x =>
  let y₁ := x.dot x;
  let y₁_1 := x + x;
  let y₁_2 := y₁_1.dot x;
  let y₁ := Platform.select R y₁ y₁_2;
  (y₁, fun dy =>
    let dz := dy • x;
    let dy_1 := dy • x;
    let dx := dz + dy_1;
    let dz := dy • y₁_1;
    let dy := dy • x;
    let dx_1 := dz + dy;
    let dx_2 := dx_1 + dy;
    let dx := Platform.select R dx dx_2;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[2] => Platform.select R (x.dot x) ((x + x).dot x)) f' :=
  ⟨_, by data_synth_trace⟩

-- The raw forward output: the selection of the two pairs.
/--
info: fun x x' =>
  let y₁ := x.dot x;
  let y₂ := x.dot x' + x'.dot x;
  let y₁_1 := x + x;
  let y₂_1 := x' + x';
  let y₁_2 := y₁_1.dot x;
  let y₂_2 := y₁_1.dot x' + y₂_1.dot x;
  let y := Platform.select R (y₁, y₂) (y₁_2, y₂_2);
  y
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[2] => Platform.select R (x.dot x) ((x + x).dot x)) f' :=
  ⟨_, by data_synth_trace⟩

-- Composed: tensor-valued branches, then a `dot`, reverse.
/--
info: fun x =>
  let y₁ := x + x;
  let y₁ := Platform.select R x y₁;
  let y₁_1 := y₁.dot x;
  (y₁_1, fun dy =>
    let dz := dy • y₁;
    let dy := dy • x;
    let dx := dz + dy;
    let dx := dx + dy;
    let dx := Platform.select R (dz + dy) dx;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[2] => (Platform.select R x (x + x)).dot x) f' :=
  ⟨_, by data_synth_trace⟩

/-- (a) Generic in the model: the derivative is the selection of the two derivatives. -/
example :
    (letI := rclikeOfOps R; revFDeriv R (fun x : R^[2] => Platform.select R (x.dot x) ((x + x).dot x))) =
    (letI := rclikeOfOps R; Platform.select R (revFDeriv R fun x : R^[2] => x.dot x)
      (revFDeriv R fun x : R^[2] => (x + x).dot x)) := by
  letI := rclikeOfOps R
  exact revFDeriv_select _ _

example :
    (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[2] => Platform.select R (x.dot x) ((x + x).dot x))) =
    (letI := rclikeOfOps R; Platform.select R (fwdFDeriv R fun x : R^[2] => x.dot x)
      (fwdFDeriv R fun x : R^[2] => (x + x).dot x)) := by
  letI := rclikeOfOps R
  exact fwdFDeriv_select _ _

example :
    (letI := rclikeOfOps R; fderiv R (fun x : R^[2] => Platform.select R (x.dot x) ((x + x).dot x))) =
    (letI := rclikeOfOps R; Platform.select R (fderiv R fun x : R^[2] => x.dot x)
      (fderiv R fun x : R^[2] => (x + x).dot x)) := by
  letI := rclikeOfOps R
  exact fderiv_select _ _

/-- The reverse output through the simproc and `ops_simp`. -/
example :
    (letI := rclikeOfOps R; revFDeriv R (fun x : R^[2] => Platform.select R (x.dot x) ((x + x).dot x))) =
    (letI := rclikeOfOps R; fun x =>
      (Platform.select R (x.dot x) ((x + x).dot x),
        fun dr => Platform.select R (dr • x + dr • x) (dr • (x + x) + dr • x + dr • x))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- `fun_prop` through a selection (`IsContinuousLinearMap.select_rule`). -/
example : letI := rclikeOfOps R
    IsContinuousLinearMap R (fun x : R^[2] × R^[2] => Platform.select R x.1 x.2) := by
  letI := rclikeOfOps R
  fun_prop
