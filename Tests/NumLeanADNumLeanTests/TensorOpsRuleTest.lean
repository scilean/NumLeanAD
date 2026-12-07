/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# Tensor arithmetic through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R`: the generic rules of `+`, `-`
and unary `-` apply to `R^[n]` as they are; `•` takes the Tensor rules of `Rules/TensorOps.lean`
(pullback `(c • dy, x.dot dy)`, no `conj`); `Axpy.axpy` its own, in all three arguments and with
the scalar constant. The outputs are pinned through
the simproc forms.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Axpy)
open scoped NumLean
open NumLeanAD NumLeanADNumLeanTests

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n m : ℕ}
  (y z : R^[n]) (c : R)

/-! ### `+`, `-`, unary `-`: the generic rules -/

example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => x + y)) =
    (letI := rclikeOfOps R; fun x => (x + y, fun dy => dy)) := by
  simp only [revFDeriv_simproc]

example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => x + y)) =
    (letI := rclikeOfOps R; fun x dx => (x + y, dx)) := by
  simp only [fwdFDeriv_simproc]

example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => x - y)) =
    (letI := rclikeOfOps R; fun x => (x - y, fun dy => dy)) := by
  simp only [revFDeriv_simproc]

example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => x - y)) =
    (letI := rclikeOfOps R; fun x dx => (x - y, dx)) := by
  simp only [fwdFDeriv_simproc]

example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => -x)) =
    (letI := rclikeOfOps R; fun x => (-x, fun dy => -dy)) := by
  simp only [revFDeriv_simproc]

example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => -x)) =
    (letI := rclikeOfOps R; fun x dx => (-x, -dx)) := by
  simp only [fwdFDeriv_simproc]

/-! ### `•`: the Tensor rules -/

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => (x.dot y) • x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => (x.dot y) • x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => (x.dot y) • x) f' := ⟨_, by data_synth⟩

/-- `x ↦ ⟪x, y⟫ • x + z`: `dot`, `•` and `+`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => (x.dot y) • x + z)) =
    (letI := rclikeOfOps R;
      fun x => ((x.dot y) • x + z, fun dy => (x.dot y) • dy + (x.dot dy) • y)) := by
  simp only [revFDeriv_simproc]

example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => (x.dot y) • x + z)) =
    (letI := rclikeOfOps R;
      fun x dx => ((x.dot y) • x + z, (x.dot y) • dx + (dx.dot y) • x)) := by
  simp only [fwdFDeriv_simproc]

/-! ### `axpy` -/

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => Axpy.axpy c x y) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => Axpy.axpy c x y) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => Axpy.axpy c x y) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => Axpy.axpy (x.dot y) x z) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => Axpy.axpy (x.dot y) x z) f' :=
  ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => Axpy.axpy (x.dot y) x z) f' := ⟨_, by data_synth⟩

/-- `x ↦ axpy ⟪x, y⟫ x z`, all three arguments of `axpy` functions of `x` (`arg_a0a1a2`): the
pullback `⟪x, y⟫ • dz + ⟪x, dz⟫ • y`, as for `⟪x, y⟫ • x + z`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => Axpy.axpy (x.dot y) x z)) =
    (letI := rclikeOfOps R;
      fun x => (Axpy.axpy (x.dot y) x z, fun dz => (x.dot y) • dz + (x.dot dz) • y)) := by
  simp only [revFDeriv_simproc]

/-- `x ↦ axpy ⟪x, y⟫ x z`, forward: `axpy a dx (axpy da x dy)` with `dy = 0`. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => Axpy.axpy (x.dot y) x z)) =
    (letI := rclikeOfOps R; fun x dx =>
      (Axpy.axpy (x.dot y) x z, Axpy.axpy (x.dot y) dx (Axpy.axpy (dx.dot y) x 0))) := by
  simp only [fwdFDeriv_simproc]

/-- `x ↦ axpy c x y` with `c`, `y` constant: the pullback is `c • dy`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => Axpy.axpy c x y)) =
    (letI := rclikeOfOps R; fun x => (Axpy.axpy c x y, fun dy => c • dy)) := by
  simp only [revFDeriv_simproc]

/-- `x ↦ c • x` with `c` constant (`arg_a1`). -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => c • x)) =
    (letI := rclikeOfOps R; fun x => (c • x, fun dy => c • dy)) := by
  simp only [revFDeriv_simproc]

example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => c • x)) =
    (letI := rclikeOfOps R; fun x dx => (c • x, c • dx)) := by
  simp only [fwdFDeriv_simproc]

/-- `x ↦ axpy c x y`, forward: `axpy c dx 0`. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => Axpy.axpy c x y)) =
    (letI := rclikeOfOps R; fun x dx => (Axpy.axpy c x y, Axpy.axpy c dx 0)) := by
  simp only [fwdFDeriv_simproc]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): `dot`, `•` and `+`: the tensor `•` rule's pullback `(c • dy, x.dot dy)`.
/--
info: fun x =>
  let y₁ := x.dot y;
  let y₁_1 := y₁ • x;
  let y₁_2 := y₁_1 + z;
  (y₁_2, fun dy =>
    let ds := x.dot dy;
    let dx := y₁ • dy;
    let dy := ds • y;
    let dx := dx + dy;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => (x.dot y) • x + z) f' := ⟨_, by data_synth_trace⟩

-- `axpy` with three function arguments (`arg_a0a1a2`, three slots): the pullback binds
-- `ds := ⟪x, dz⟫`, `a • dz` and `ds • y` in the rule's order.
/--
info: fun x =>
  let y₁ := x.dot y;
  let y₁_1 := Axpy.axpy y₁ x z;
  (y₁_1, fun dy =>
    let ds := x.dot dy;
    let dx := y₁ • dy;
    let dy := ds • y;
    let dx := dx + dy;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => Axpy.axpy (x.dot y) x z) f' := ⟨_, by data_synth_trace⟩

/-! ### `reindex` and `reshape`

No pin here: the rules fire (`TensorOpsTest`, `pullbackReshapeMatVec`, whose extracted program
is pinned by `rfl` and checked against finite differences), but the engine's proof term for a rule
whose body carries a `Prop` argument (`matching_size`) is not kernel-checkable
(`docs/design/engine-limits.md`, E2), so `data_synth` and the simproc forms fail here. -/
