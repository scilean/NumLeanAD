/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `getElem` rules through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R` the engine applies
`GetElem.getElem.arg_xs.*` to `fun x => x[i]`, to a sum of two entries (the update rule writes
one entry per read), to a pair index on `R^[n, m]` and to a read of a component of a pair (the
update rule restricted to the component writes one entry of that component's cotangent); the
outputs are pinned through the simproc forms. A read at an untyped index (`A[i, 0]`) is brought to
the read at the typed index first (`untypedReads`, `Rules/NumLean/UntypedRead.lean`).
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open NumLeanAD NumLeanADNumLeanTests

-- The `ops_simp` lemmas synthesize their class arguments, so the proofs put `rclikeOfOps R` in
-- scope with `letI`, inlined as the statements have it.
set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n m : ℕ}

example (i : Fin n) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x[i]) f' := ⟨_, by data_synth⟩

example (i : Fin n) : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => x[i]) f' := ⟨_, by data_synth⟩

example (i : Fin n) : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => x[i]) f' := ⟨_, by data_synth⟩

/-- The reverse output for `x ↦ x[i]` is the one-hot. -/
example (i : Fin n) : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => x[i])) =
    (letI := rclikeOfOps R; fun x => (x[i], fun dr => (0 : R^[n]).set i dr)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output for `x ↦ x[i]`. -/
example (i : Fin n) : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => x[i])) =
    (letI := rclikeOfOps R; fun x dx => (x[i], dx[i])) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

/-- Two entries: the first read pulls back through the update rule (one entry written), the second
through the one-hot. -/
example (i j : Fin n) : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => x[i] * x[j])) =
    (letI := rclikeOfOps R; fun x =>
      (x[i] * x[j], fun dr =>
        let dx := (0 : R^[n]).set j (x[i] * dr)
        dx.set i (dx[i] + x[j] * dr))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- A pair index on a matrix. -/
example (i : Fin n) (j : Fin m) :
    (letI := rclikeOfOps R; revFDeriv R (fun A : R^[n, m] => A[i, j])) =
    (letI := rclikeOfOps R; fun A => (A[i, j], fun dr => (0 : R^[n, m]).set (i, j) dr)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): the first read pulls back through the update rule, the second through
-- the one-hot.
/--
info: fun x =>
  let y₁ := x[i];
  let y₁_1 := x[j];
  let y₁_2 := y₁ * y₁_1;
  (y₁_2, fun dy =>
    let dy₁ := (starRingEnd R) y₁ • dy;
    let dy₂ := (starRingEnd R) y₁_1 • dy;
    let dx := Tensor.set 0 j (0[j] + dy₁);
    let dx := dx.set i (dx[i] + dy₂);
    dx)
-/
#guard_msgs in
example (i j : Fin n) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x[i] * x[j]) f' := ⟨_, by data_synth_trace⟩

-- A read of a component of a pair: the argument `xa.1` is a projection chain of the variable, so
-- the update rule applies at the component and writes one entry of `dx.1`; `xa.2`'s update lands
-- on `dx.2`.
/--
info: fun xa =>
  let y₁ := xa.1;
  let x₁ := y₁[j];
  let y₁ := xa.2;
  let y₁_1 := x₁ * y₁;
  (y₁_1, fun dy dx =>
    let dy₁ := (starRingEnd R) x₁ • dy;
    let dy₂ := (starRingEnd R) y₁ • dy;
    let dx' := dx.1;
    let dy' := dx.2;
    let dx₂ := dy' + dy₁;
    let dx₁ := dx'.set j (dx'[j] + dy₂);
    (dx₁, dx₂))
-/
#guard_msgs in
example (j : Fin n) : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun xa : R^[n] × R => xa.1[j] * xa.2) f' := ⟨_, by data_synth_trace⟩

/-- The same through the simproc form: the one-hot on the first component, the scalar on the
second. -/
example (j : Fin n) :
    (letI := rclikeOfOps R; revFDeriv R (fun xa : R^[n] × R => xa.1[j] * xa.2)) =
    (letI := rclikeOfOps R; fun xa =>
      (xa.1[j] * xa.2, fun dr => ((0 : R^[n]).set j (xa.2 * dr), xa.1[j] * dr))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- `x + x`, a primal to unfold under `getElem`. -/
def plus (x : R^[n]) : R^[n] := x + x

/-- A read `(plus x)[i]` unfolded by `simp only [plus]`: the rewrite under `getElem` transports
the validity proof (a cast of `True.intro`), which the `getElem` rules' pattern holes
(`Rule.proofArgs`), so the rule applies as on `x[i]`. -/
example (i : Fin n) : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => (plus x)[i])) =
    (letI := rclikeOfOps R; fun x =>
      ((plus x)[i], fun dr => (0 : R^[n]).set i dr + (0 : R^[n]).set i dr)) := by
  letI := rclikeOfOps R
  simp only [plus]
  simp only [revFDeriv_simproc, ops_simp]

/-! ### A read at an untyped index -/

example (i : Fin n) : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun A : R^[n, 3] => A[i, 0]) f' := ⟨_, by data_synth⟩

example (i : Fin n) : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun A : R^[n, 3] => A[i, 0]) f' := ⟨_, by data_synth⟩

/-- Two entries of a row at raw columns: the reads and the writes are at the typed indices that the
raw ones name (equal to the raw form by `rfl`). -/
example (i : Fin n) :
    (letI := rclikeOfOps R; revFDeriv R (fun A : R^[n, 3] => A[i, 0] * A[i, 2])) =
    (letI := rclikeOfOps R; fun A =>
      (A[i, 0] * A[i, 2], fun dr =>
        let dA := (0 : R^[n, 3]).set (i, 2) (A[i, 0] * dr)
        dA.set (i, 0) (dA[i, 0] + A[i, 2] * dr))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]
  rfl
