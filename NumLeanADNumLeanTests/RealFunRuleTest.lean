module

import NumLeanADNumLean
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The scalar function rules through the engine

`ROps.exp`, `ROps.log`, `ROps.sqrt` at a generic lawful real scalar `R` with
`letI := rclikeOfOps R`, alone and composed (`exp (x * x)`, `log (x * x)`); the outputs are pinned
through the simproc forms. `log` and `sqrt` carry the side condition `f x ≠ 0`, which no
discharger proves at a generic `x`: those examples set `data_synth.sorrySides`, which closes it
with `sorry` instead of failing the rule.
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

/-- Composed: `exp (x * x)`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => ROps.exp (x * x))) =
    (letI := rclikeOfOps R; fun x =>
      (ROps.exp (x * x), fun dr => x * (dr * ROps.exp (x * x)) + x * (dr * ROps.exp (x * x)))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- warning: declaration uses `sorry` -/
#guard_msgs in
set_option data_synth.sorrySides true in
/-- `log` under `x * x` (the side condition `x * x ≠ 0` is closed with `sorry`). -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => ROps.log (x * x))) =
    (letI := rclikeOfOps R; fun x =>
      (ROps.log (x * x), fun dr => x * (dr * (x * x)⁻¹) + x * (dr * (x * x)⁻¹))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- warning: declaration uses `sorry` -/
#guard_msgs in
set_option data_synth.sorrySides true in
/-- `sqrt` (the side condition `x ≠ 0` is closed with `sorry`). -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => ROps.sqrt x)) =
    (letI := rclikeOfOps R; fun x =>
      (ROps.sqrt x, fun dr => dr * (1 / (2 * ROps.sqrt x)))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- warning: declaration uses `sorry` -/
#guard_msgs in
set_option data_synth.sorrySides true in
/-- `log`, forward (the side condition `x ≠ 0` is closed with `sorry`). -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R => ROps.log x)) =
    (letI := rclikeOfOps R; fun x dx => (ROps.log x, dx * x⁻¹)) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): `exp (x * x)`: the scalar rule's `conj x • dy`, which `ops_simp`
-- normalizes.
/--
info: fun x =>
  let y₁ := x * x;
  let y := ROps.exp y₁;
  (y, fun dy =>
    let dy := dy * y;
    let dy₁ := (starRingEnd R) x • dy;
    let dy₂ := (starRingEnd R) x • dy;
    let dx := 0 + dy₁;
    let dx := dx + dy₂;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => ROps.exp (x * x)) f' := ⟨_, by data_synth_trace⟩
