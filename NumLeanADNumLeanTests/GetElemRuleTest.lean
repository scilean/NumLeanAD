module

import NumLeanADNumLean
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `getElem` rules through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R` the engine applies
`GetElem.getElem.arg_xs.*` to `fun x => x[i]`, to a sum of two entries (the update rule writes
one entry per read) and to a pair index on `R^[n, m]`; the outputs are pinned through the simproc
forms.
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
