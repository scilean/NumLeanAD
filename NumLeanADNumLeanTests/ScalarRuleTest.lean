module

import NumLeanADNumLean

/-!
# Scalar rules at a generic real scalar

The engine's scalar rules (`HMul.hMul.arg_a0a1.*`, `HAdd`, `HSub`, `HDiv`) match a program whose
`Mul R` comes from `RingOps R` when the goal is stated with `letI := rclikeOfRCOps R` (the instance
paths agree up to the engine's matching), and `ops_simp` brings the output to the operations tier.
-/

open NumLean (RealModelOps LawfulRealModelOps ToReal rclikeOfRCOps)
open NumLeanAD

-- The `ops_simp` lemmas synthesize their class arguments (`AddZeroClass R` for `zero_add`), so the
-- proofs put `rclikeOfRCOps R` in scope with `letI`, inlined as the statements have it.
set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun x : R => x * x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasFwdFDeriv R (fun x : R => x * x) f' := ⟨_, by data_synth⟩

/-- The engine's reverse output for `x ↦ x * x`, through the simproc and `ops_simp` (the rule's
`conj x • dr` is `x * dr` at a real scalar, the accumulator's `0 + _` is dropped). -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R => x * x)) =
    (letI := rclikeOfRCOps R; fun x => (x * x, fun dr => x * dr + x * dr)) := by
  letI := rclikeOfRCOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output for `x ↦ x * x`. -/
example : (letI := rclikeOfRCOps R; fwdFDeriv R (fun x : R => x * x)) =
    (letI := rclikeOfRCOps R; fun x dx => (x * x, x * dx + x * dx)) := by
  letI := rclikeOfRCOps R
  simp only [fwdFDeriv_simproc, ops_simp]
