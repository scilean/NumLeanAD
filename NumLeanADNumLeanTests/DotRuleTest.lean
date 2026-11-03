module

import NumLeanADNumLean

/-!
# The `dot` rules through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfRCOps R` the engine applies
`Tensor.dot.arg_a0a1.*` to `fun x => x.dot y` (one argument constant) and `fun x => x.dot x`; the
outputs are pinned through the simproc forms, which close the stated equalities.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal rclikeOfRCOps)
open NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ} (y : R^[n])

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x.dot y) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => x.dot y) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => x.dot y) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x.dot x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => x.dot x) f' := ⟨_, by data_synth⟩

/-- The engine's reverse output for `x ↦ ⟪x, y⟫` is `dr ↦ dr • y` (`simp` closes the goal by
`rfl` after the simproc: the output is this up to `let`s). -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R^[n] => x.dot y)) =
    (letI := rclikeOfRCOps R; fun x => (x.dot y, fun dr => dr • y)) := by
  simp only [revFDeriv_simproc]

/-- The forward output for `x ↦ ⟪x, y⟫` (the constant argument's `0` tangent stays). -/
example : (letI := rclikeOfRCOps R; fwdFDeriv R (fun x : R^[n] => x.dot y)) =
    (letI := rclikeOfRCOps R; fun x dx => (x.dot y, x.dot 0 + dx.dot y)) := by
  simp only [fwdFDeriv_simproc]

/-- `x ↦ ⟪x, x⟫`: both arguments. -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R^[n] => x.dot x)) =
    (letI := rclikeOfRCOps R; fun x => (x.dot x, fun dr => dr • x + dr • x)) := by
  simp only [revFDeriv_simproc]
