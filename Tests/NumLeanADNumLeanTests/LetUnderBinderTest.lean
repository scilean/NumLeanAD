/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# A `let` under a binder in reverse mode

`let y := v; b` in a sum's or a fold's step, as the application `letIn v (fun y => b)` through
`letIn_rule` and `letIn_const_rule` (`NumLeanAD/AD/HasRevFDeriv.lean`): the cotangent of `y` is
summed before the value is pulled back, once, and a value that does not depend on the variable is
a parameter of the body, with no cotangent. An alias and `let y := v; y` are no levels at all.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}

-- The value depends on the variable: one pullback through `x[i] * x[i]`, the two factors of `r * r`
-- summed first.
/--
info: fun x =>
  let y₁ :=
    ∑ i,
      let y₁ := x[i];
      let y₁ := y₁ * y₁;
      let y₁ := y₁ * y₁;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let y₁ := x[i];
          let y₁_1 := y₁ * y₁;
          let dy₁ := (starRingEnd R) y₁_1 • dy;
          let dy₂ := (starRingEnd R) y₁_1 • dy;
          let dx₂ := dy₁ + dy₂;
          let dy₁ := (starRingEnd R) y₁ • dx₂;
          let dy₂ := (starRingEnd R) y₁ • dx₂;
          let dx := dx.set i (dx[i] + dy₁);
          let dx := dx.set i (dx[i] + dy₂);
          dx)
        0;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R
      (fun x : R^[n] => ∑ i : Fin n, let r := x[i] * x[i]; r * r) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩

-- A constant value: `t` is a parameter of the body, bound once per step, no cotangent of it.
/--
info: fun x =>
  let y₁ :=
    ∑ i,
      let t := c i;
      let y₁ := x[i];
      let y₁ := y₁ * t;
      let y₁ := y₁ + t;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let t := c i;
          let dy₂ := (starRingEnd R) t • dy;
          let dx := dx.set i (dx[i] + dy₂);
          dx)
        0;
    dx)
-/
#guard_msgs in
example (c : Fin n → R) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R
      (fun x : R^[n] => ∑ i : Fin n, let t := c i; x[i] * t + t) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩

-- An alias and a value returned at once are no levels.
/--
info: fun x =>
  let y₁ :=
    ∑ i,
      let y₁ := x[i];
      let y₁ := y₁ * y₁;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let y₁ := x[i];
          let dy₁ := (starRingEnd R) y₁ • dy;
          let dy₂ := (starRingEnd R) y₁ • dy;
          let dx := dx.set i (dx[i] + dy₁);
          let dx := dx.set i (dx[i] + dy₂);
          dx)
        0;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R
      (fun x : R^[n] => ∑ i : Fin n, let a := x; let r := a[i] * a[i]; r) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩

-- In a fold's step, the accumulator read by the value: the rewrite `0 + dy` in the body's tape
-- reaches the fold's closures through the family's output.
/--
info: fun x =>
  let x :=
    Fin.foldl n
      (fun adf i =>
        let a := adf.1;
        let df := adf.2;
        let t := c i;
        let y₁ := a * t;
        let x₁ := x[i];
        let y₁ := y₁ + x₁;
        let y₁_1 := y₁ * y₁;
        (y₁_1, fun da dx =>
          let dy₁ := (starRingEnd R) y₁ • da;
          let dy₂ := (starRingEnd R) y₁ • da;
          let dx₂ := dy₁ + dy₂;
          let dy₂ := (starRingEnd R) t • dx₂;
          let dx₂_1 := 0 + dy₂;
          let dx₁ := dx.set i (dx[i] + dx₂);
          let x := df dx₂_1 dx₁;
          let da := x.1;
          let dx := x.2;
          (da, dx)))
      (0, fun da dx => (da, dx));
  let a := x.1;
  let df := x.2;
  (a, fun dy =>
    let x := df dy 0;
    let dx := x.2;
    dx)
-/
#guard_msgs in
example (c : Fin n → R) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R
      (fun x : R^[n] => Fin.foldl n (fun acc i => let t := c i; let r := acc * t + x[i]; r * r) 0) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩

-- Nested `let`s.
/--
info: fun x =>
  let y₁ :=
    ∑ i,
      let y₁ := x[i];
      let y₁ := y₁ * y₁;
      let x₁ := x[i];
      let y₁_1 := y₁ * x₁;
      let y₁ := y₁ * y₁_1;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let y₁ := x[i];
          let y₁_1 := y₁ * y₁;
          let x₁ := x[i];
          let y₁_2 := y₁_1 * x₁;
          let dy₁ := (starRingEnd R) y₁_1 • dy;
          let dy₂ := (starRingEnd R) y₁_2 • dy;
          let dy₁_1 := (starRingEnd R) y₁_1 • dy₁;
          let dy₂_1 := (starRingEnd R) x₁ • dy₁;
          let dx₁ := dx.set i (dx[i] + dy₁_1);
          let dx₂ := dy₂ + dy₂_1;
          let dy₁ := (starRingEnd R) y₁ • dx₂;
          let dy₂ := (starRingEnd R) y₁ • dx₂;
          let dx := dx₁.set i (dx₁[i] + dy₁);
          let dx := dx.set i (dx[i] + dy₂);
          dx)
        0;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R
      (fun x : R^[n] => ∑ i : Fin n, let a := x[i] * x[i]; let b := a * x[i]; a * b) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩
