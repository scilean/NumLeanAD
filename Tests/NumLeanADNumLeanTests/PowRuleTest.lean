/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The rules of `x ^ n` through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R`. The square has rules of its own
(`HPow.hPow.arg_a0.*_sq_rule`), whose derivative is `2 * x` with one use of `x`, where the product rule of
`x * x` (`ScalarRuleTest.lean`) uses it twice; another exponent gives `↑n * x ^ (n - 1)`.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open NumLeanAD NumLeanADNumLeanTests
open scoped NumLean

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {m : ℕ}

/-! ## The square -/

example : (letI := rclikeOfOps R; revFDeriv R (fun x : R => x ^ 2)) =
    (letI := rclikeOfOps R; fun x => (x ^ 2, fun dr => 2 * x * dr)) := by
  let := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R => x ^ 2)) =
    (letI := rclikeOfOps R; fun x dx => (x ^ 2, 2 * x * dx)) := by
  let := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

/--
info: fun x =>
  let y₁ := x ^ 2;
  (y₁, fun dy =>
    let dz := (starRingEnd R) (2 * x) * dy;
    dz)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => x ^ 2) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x =>
  let y₁ := x ^ 2;
  (y₁, fun dy dx =>
    let dz := (starRingEnd R) (2 * x) * dy;
    let dx := dx + dz;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R => x ^ 2) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x x' =>
  let y₁ := x ^ 2;
  let y₂ := 2 * x * x';
  (y₁, y₂)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R => x ^ 2) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x x' =>
  let y₁ := x ^ 2;
  let y₂ := (2 * x) • x';
  (y₁, y₂)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasVecFwdFDeriv R (Fin m) (YI := R^[m]) (fun x : R => x ^ 2) f' := ⟨_, by data_synth_trace⟩

/-! ## Another exponent -/

/--
info: fun x =>
  let y₁ := x ^ 3;
  (y₁, fun dy =>
    let dz := (starRingEnd R) (↑3 * x ^ (3 - 1)) * dy;
    dz)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => x ^ 3) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x =>
  let y₁ := x ^ n;
  (y₁, fun dy =>
    let dz := (starRingEnd R) (↑n * x ^ (n - 1)) * dy;
    dz)
-/
#guard_msgs in
example (n : ℕ) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => x ^ n) f' := ⟨_, by data_synth_trace⟩
