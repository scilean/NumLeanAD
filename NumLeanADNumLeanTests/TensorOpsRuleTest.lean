module

import NumLeanADNumLean
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# Tensor arithmetic through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfRCOps R`: the generic rules of `+`, `-`
and unary `-` apply to `R^[n]` as they are; `•` takes the Tensor rules of `Rules/TensorOps.lean`
(pullback `(c • dy, x.dot dy)`, no `conj`); `Axpy.axpy` its own. The outputs are pinned through
the simproc forms.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal rclikeOfRCOps Axpy)
open scoped NumLean
open NumLeanAD NumLeanADNumLeanTests

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n m : ℕ}
  (y z : R^[n]) (c : R)

/-! ### `+`, `-`, unary `-`: the generic rules -/

example : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R^[n] => x + y)) =
    (letI := rclikeOfRCOps R; fun x => (x + y, fun dy => dy)) := by
  simp only [revFDeriv_simproc]

example : (letI := rclikeOfRCOps R; fwdFDeriv R (fun x : R^[n] => x + y)) =
    (letI := rclikeOfRCOps R; fun x dx => (x + y, dx)) := by
  simp only [fwdFDeriv_simproc]

example : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R^[n] => x - y)) =
    (letI := rclikeOfRCOps R; fun x => (x - y, fun dy => dy)) := by
  simp only [revFDeriv_simproc]

example : (letI := rclikeOfRCOps R; fwdFDeriv R (fun x : R^[n] => x - y)) =
    (letI := rclikeOfRCOps R; fun x dx => (x - y, dx)) := by
  simp only [fwdFDeriv_simproc]

example : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R^[n] => -x)) =
    (letI := rclikeOfRCOps R; fun x => (-x, fun dy => -dy)) := by
  simp only [revFDeriv_simproc]

example : (letI := rclikeOfRCOps R; fwdFDeriv R (fun x : R^[n] => -x)) =
    (letI := rclikeOfRCOps R; fun x dx => (-x, -dx)) := by
  simp only [fwdFDeriv_simproc]

/-! ### `•`: the Tensor rules -/

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => (x.dot y) • x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => (x.dot y) • x) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => (x.dot y) • x) f' := ⟨_, by data_synth⟩

/-- `x ↦ ⟪x, y⟫ • x + z`: `dot`, `•` and `+`. -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R^[n] => (x.dot y) • x + z)) =
    (letI := rclikeOfRCOps R;
      fun x => ((x.dot y) • x + z, fun dy => (x.dot y) • dy + (x.dot dy) • y)) := by
  simp only [revFDeriv_simproc]

example : (letI := rclikeOfRCOps R; fwdFDeriv R (fun x : R^[n] => (x.dot y) • x + z)) =
    (letI := rclikeOfRCOps R;
      fun x dx => ((x.dot y) • x + z, (x.dot y) • dx + (x.dot 0 + dx.dot y) • x)) := by
  simp only [fwdFDeriv_simproc]

/-! ### `axpy` -/

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => Axpy.axpy c x y) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => Axpy.axpy c x y) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfRCOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => Axpy.axpy c x y) f' := ⟨_, by data_synth⟩

/-- `x ↦ axpy c x y` with `c`, `y` constant: the pullback is `c • dy`. -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R^[n] => Axpy.axpy c x y)) =
    (letI := rclikeOfRCOps R; fun x => (Axpy.axpy c x y, fun dy => c • dy)) := by
  simp only [revFDeriv_simproc]

/-- `x ↦ c • x` with `c` constant (`arg_a1`). -/
example : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R^[n] => c • x)) =
    (letI := rclikeOfRCOps R; fun x => (c • x, fun dy => c • dy)) := by
  simp only [revFDeriv_simproc]

example : (letI := rclikeOfRCOps R; fwdFDeriv R (fun x : R^[n] => c • x)) =
    (letI := rclikeOfRCOps R; fun x dx => (c • x, c • dx)) := by
  simp only [fwdFDeriv_simproc]

/-- `x ↦ axpy c x y`, forward: `axpy c dx 0`. -/
example : (letI := rclikeOfRCOps R; fwdFDeriv R (fun x : R^[n] => Axpy.axpy c x y)) =
    (letI := rclikeOfRCOps R; fun x dx => (Axpy.axpy c x y, Axpy.axpy c dx 0)) := by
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
example : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => (x.dot y) • x + z) f' := ⟨_, by data_synth_trace⟩

/-! ### `reindex` and `reshape`

No pin here: the rules fire (`TensorOpsTest`, `pullbackReshapeMatVec`, whose extracted program
is pinned by `rfl` and checked against finite differences), but the engine's proof term for a rule
whose body carries a `Prop` argument (`matching_size`) is not kernel-checkable
(`ai/notes/numlean_gaps.md`, engine entries), so `data_synth` and the simproc forms fail here. -/
