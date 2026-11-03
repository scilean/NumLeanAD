module

import NumLeanADNumLean

/-!
# The scalar function rules through the engine

`ROps.exp` at a generic lawful real scalar `R` with `letI := rclikeOfOps R`, alone and composed
(`exp (x * x)`); the outputs are pinned through the simproc forms.
-/

open NumLean (RealModelOps LawfulRealModelOps ToReal ROps)
open NumLeanAD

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
