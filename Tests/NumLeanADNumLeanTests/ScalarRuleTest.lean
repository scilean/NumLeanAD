/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# Scalar rules at a generic real scalar

The engine's scalar rules (`HMul.hMul.arg_a0a1.*`, `HAdd`, `HSub`, `HDiv`) match a program whose
`Mul R` comes from `RingOps R` when the goal is stated with `letI := rclikeOfOps R` (the instance
paths agree up to the engine's matching), and `ops_simp` brings the output to the operations tier.
-/

open NumLean (RealModelOps LawfulRealModelOps ToReal)
open NumLeanAD NumLeanADNumLeanTests

-- The `ops_simp` lemmas synthesize their class arguments (`AddZeroClass R` for `zero_add`), so the
-- proofs put `rclikeOfOps R` in scope with `letI`, inlined as the statements have it.
set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => x * x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R => x * x) f' := ⟨_, by data_synth⟩

/-- The engine's reverse output for `x ↦ x * x`, through the simproc and `ops_simp` (the rule's
`conj x • dr` is `x * dr` at a real scalar, the accumulator's `0 + _` is dropped). -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => x * x)) =
    (letI := rclikeOfOps R; fun x => (x * x, fun dr => x * dr + x * dr)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output for `x ↦ x * x`. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R => x * x)) =
    (letI := rclikeOfOps R; fun x dx => (x * x, x * dx + x * dx)) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): `x * x`: the generic rule's `conj x • dy` and the accumulator's `0 + _`,
-- which `ops_simp` normalizes.
/--
info: fun x =>
  let y₁ := x * x;
  (y₁, fun dy =>
    let dy₁ := (starRingEnd R) x • dy;
    let dy₂ := (starRingEnd R) x • dy;
    let dx := dy₁ + dy₂;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => x * x) f' := ⟨_, by data_synth_trace⟩
