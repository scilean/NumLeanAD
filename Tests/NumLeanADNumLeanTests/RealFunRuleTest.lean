/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADTests.SilentSorry
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The scalar function rules through the engine

`ROps.exp`, `ROps.log`, `ROps.sqrt` at a generic lawful real scalar `R` with
`letI := rclikeOfOps R`, alone and composed (`exp (x ^ 2)`, `log (x ^ 2)`); the outputs are pinned
through the simproc forms. `log` and `sqrt` carry the side condition `f x ≠ 0`, which no
discharger proves at a generic `x`: those examples close it with `silent_sorry` as `simp`'s
discharger, the simprocs' last stage, instead of failing the rule.
-/

open NumLean (RealModelOps LawfulRealModelOps ToReal ROps)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => ROps.exp x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R => ROps.exp x) f' := ⟨_, by data_synth⟩

/-- The reverse output for `exp`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => ROps.exp x)) =
    (letI := rclikeOfOps R; fun x => (ROps.exp x, fun dr => dr * ROps.exp x)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output for `exp`. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R => ROps.exp x)) =
    (letI := rclikeOfOps R; fun x dx => (ROps.exp x, dx * ROps.exp x)) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

/-- Composed: `exp (x ^ 2)`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => ROps.exp (x ^ 2))) =
    (letI := rclikeOfOps R; fun x =>
      (ROps.exp (x ^ 2), fun dr => 2 * x * (dr * ROps.exp (x ^ 2)))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- `log` under `x ^ 2` (the side condition `x ^ 2 ≠ 0` is closed by `silent_sorry`). -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => ROps.log (x ^ 2))) =
    (letI := rclikeOfOps R; fun x =>
      (ROps.log (x ^ 2), fun dr => 2 * x * (dr * (x ^ 2)⁻¹))) := by
  letI := rclikeOfOps R
  simp (disch := silent_sorry) only [revFDeriv_simproc, ops_simp]

/-- `sqrt` (the side condition `x ≠ 0` is closed by `silent_sorry`). -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => ROps.sqrt x)) =
    (letI := rclikeOfOps R; fun x =>
      (ROps.sqrt x, fun dr => dr * (1 / (2 * ROps.sqrt x)))) := by
  letI := rclikeOfOps R
  simp (disch := silent_sorry) only [revFDeriv_simproc, ops_simp]

/-- `log`, forward (the side condition `x ≠ 0` is closed by `silent_sorry`). -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R => ROps.log x)) =
    (letI := rclikeOfOps R; fun x dx => (ROps.log x, dx * x⁻¹)) := by
  letI := rclikeOfOps R
  simp (disch := silent_sorry) only [fwdFDeriv_simproc, ops_simp]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): `exp (x ^ 2)`: the scalar rule's `conj x • dy`, which `ops_simp`
-- normalizes.
/--
info: fun x =>
  let y₁ := x ^ 2;
  let y := ROps.exp y₁;
  (y, fun dy =>
    let dy := dy * y;
    let dz := (starRingEnd R) (2 * x) * dy;
    dz)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => ROps.exp (x ^ 2)) f' := ⟨_, by data_synth_trace⟩
