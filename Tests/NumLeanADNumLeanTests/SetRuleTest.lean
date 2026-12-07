/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `Tensor.set` rules through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R` the engine applies
`Tensor.set.arg_xsv.*` to `fun x => x.set i (x[j] * x[j])` (both the tensor and the value vary) and to
a write of a constant value (the scalar's `RCLike` in the proof's context, as `GetElemRuleTest`
does for the products: the value's rules need its normed group); the raw reverse output is pinned: the pullback reads `dz[i]` and clears
the entry, `dz.set i 0`.
-/

set_option linter.style.haveILetI false

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open NumLeanAD NumLeanADNumLeanTests

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ} (i j : Fin n)
  (c : R)

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => x.set i (x[j] * x[j])) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => x.set i (x[j] * x[j])) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x.set i c) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth⟩

-- The raw output (`data_synth_trace`): the entry `i` of the cotangent goes to the value and is cleared
-- in place; the value's pullback (the product's `conj`, removed by `ops_simp` on normalization) writes
-- entry `j`.
/--
info: fun x =>
  let y₁ := x[j];
  let y₁_1 := y₁ * y₁;
  let y₁_2 := x.set i y₁_1;
  (y₁_2, fun dy =>
    let dv := dy[i];
    let dy := dy.set i 0;
    let dy₁ := (starRingEnd R) y₁ • dv;
    let dy₂ := (starRingEnd R) y₁ • dv;
    let dx₁ := dy₁ + dy₂;
    let dx := dy.set j (dy[j] + dx₁);
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x.set i (x[j] * x[j])) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩
