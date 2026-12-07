/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `Tensor.replicate` rules through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R` the engine applies
`Tensor.replicate.arg_x.*_simple_rule` to `fun c => replicate c` (pullback `dy.dot (replicate 1)`,
the sum of the entries), to `fun x => ⟪replicate ⟪x, y⟫, z⟫` through the `dot` rules, and the
`const` rule to a constant `replicate c` (the fold's seed of the `ode` and `ht` evals); the outputs
are pinned through the simproc forms.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}
  (y z : R^[n]) (c : R)

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun c : R => (Tensor.replicate c : R^[n])) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun c : R => (Tensor.replicate c : R^[n])) f' :=
  ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun c : R => (Tensor.replicate c : R^[n])) f' := ⟨_, by data_synth⟩

/-- The reverse output for `c ↦ replicate c`: the sum of the entries of `dy`, as a `dot`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun c : R => (Tensor.replicate c : R^[n]))) =
    (letI := rclikeOfOps R;
      fun c => (Tensor.replicate c, fun dy => dy.dot (Tensor.replicate 1))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc]

/-- The forward output for `c ↦ replicate c`. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun c : R => (Tensor.replicate c : R^[n]))) =
    (letI := rclikeOfOps R; fun c dc => (Tensor.replicate c, Tensor.replicate dc)) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc]

/-- `x ↦ ⟪replicate ⟪x, y⟫, z⟫`: the pullback is `(∑ i, (dr • z)[i]) • y`, with the sum a `dot`. -/
example : (letI := rclikeOfOps R;
      revFDeriv R (fun x : R^[n] => (Tensor.replicate (x.dot y) : R^[n]).dot z)) =
    (letI := rclikeOfOps R; fun x =>
      ((Tensor.replicate (x.dot y) : R^[n]).dot z,
        fun dr => ((dr • z).dot (Tensor.replicate 1)) • y)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc]

/-- A constant `replicate c` added to the variable: the `const` rule, the pullback is `dy`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => x + Tensor.replicate c)) =
    (letI := rclikeOfOps R; fun x => (x + Tensor.replicate c, fun dy => dy)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): `replicate` between two `dot`s.
/--
info: fun x =>
  let y₁ := x.dot y;
  let x₁ := Tensor.replicate y₁;
  let y₁ := x₁.dot z;
  (y₁, fun dy =>
    let dy := dy • z;
    let dy := dy.dot (Tensor.replicate 1);
    let dy := dy • y;
    dy)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => (Tensor.replicate (x.dot y) : R^[n]).dot z) f' :=
  ⟨_, by data_synth_trace⟩
