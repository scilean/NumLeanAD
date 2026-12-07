/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `sin`, `cos`, `tanh` rules through the engine

`ROps.sin`, `ROps.cos`, `ROps.tanh` at a generic lawful real scalar `R` with
`letI := rclikeOfOps R`, alone and composed (`sin (x * x)`, `tanh (x * x)`); the outputs are pinned
through the simproc forms, the raw output of `sin (x * x)` with `data_synth_trace`.
-/

open NumLean (RealModelOps LawfulRealModelOps ToReal ROps)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => ROps.sin x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R => ROps.cos x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R => ROps.tanh x) f' := ⟨_, by data_synth⟩

/-- The reverse output for `sin`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => ROps.sin x)) =
    (letI := rclikeOfOps R; fun x => (ROps.sin x, fun dr => dr * ROps.cos x)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output for `sin`. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R => ROps.sin x)) =
    (letI := rclikeOfOps R; fun x dx => (ROps.sin x, dx * ROps.cos x)) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

/-- The reverse output for `cos`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => ROps.cos x)) =
    (letI := rclikeOfOps R; fun x => (ROps.cos x, fun dr => dr * -ROps.sin x)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output for `cos`. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R => ROps.cos x)) =
    (letI := rclikeOfOps R; fun x dx => (ROps.cos x, dx * -ROps.sin x)) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

/-- The reverse output for `tanh`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => ROps.tanh x)) =
    (letI := rclikeOfOps R; fun x =>
      (ROps.tanh x, fun dr => dr * (1 - ROps.tanh x * ROps.tanh x))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output for `tanh`. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R => ROps.tanh x)) =
    (letI := rclikeOfOps R; fun x dx => (ROps.tanh x, dx * (1 - ROps.tanh x * ROps.tanh x))) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

/-- Composed: `sin (x * x)`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => ROps.sin (x * x))) =
    (letI := rclikeOfOps R; fun x =>
      (ROps.sin (x * x), fun dr => x * (dr * ROps.cos (x * x)) + x * (dr * ROps.cos (x * x)))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- Composed: `tanh (x * x)`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => ROps.tanh (x * x))) =
    (letI := rclikeOfOps R; fun x =>
      (ROps.tanh (x * x), fun dr =>
        x * (dr * (1 - ROps.tanh (x * x) * ROps.tanh (x * x))) +
          x * (dr * (1 - ROps.tanh (x * x) * ROps.tanh (x * x))))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): `sin (x * x)`: the scalar rule's `conj x • dy`, which `ops_simp`
-- normalizes.
/--
info: fun x =>
  let y₁ := x * x;
  let x₁ := ROps.sin y₁;
  (x₁, fun dy =>
    let dy := dy * ROps.cos y₁;
    let dy₁ := (starRingEnd R) x • dy;
    let dy₂ := (starRingEnd R) x • dy;
    let dx := dy₁ + dy₂;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => ROps.sin (x * x)) f' := ⟨_, by data_synth_trace⟩

-- `tanh` alone: the shared `t`.
/--
info: fun x =>
  let t := ROps.tanh x;
  (t, fun dy =>
    let dx := dy * (1 - t * t);
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => ROps.tanh x) f' := ⟨_, by data_synth_trace⟩
