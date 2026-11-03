module

import NumLeanADNumLean

/-!
# The `getElem` rules through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfRCOps R` the engine applies
`GetElem.getElem.arg_xs.*` to `fun x => x[i]`, to a sum of two entries (the update rule writes
one entry per read) and to a pair index on `R^[n, m]`; the outputs are pinned through the simproc
forms.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal rclikeOfRCOps)
open NumLeanAD

-- The `ops_simp` lemmas synthesize their class arguments, so the proofs put `rclikeOfRCOps R` in
-- scope with `letI`, inlined as the statements have it.
set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n m : ℕ}

example (i : Fin n) : letI := rclikeOfRCOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x[i]) f' := ⟨_, by data_synth⟩

example (i : Fin n) : letI := rclikeOfRCOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => x[i]) f' := ⟨_, by data_synth⟩

example (i : Fin n) : letI := rclikeOfRCOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => x[i]) f' := ⟨_, by data_synth⟩

/-- The reverse output for `x ↦ x[i]` is the one-hot. -/
example (i : Fin n) : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R^[n] => x[i])) =
    (letI := rclikeOfRCOps R; fun x => (x[i], fun dr => (0 : R^[n]).set i dr)) := by
  letI := rclikeOfRCOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output for `x ↦ x[i]`. -/
example (i : Fin n) : (letI := rclikeOfRCOps R; fwdFDeriv R (fun x : R^[n] => x[i])) =
    (letI := rclikeOfRCOps R; fun x dx => (x[i], dx[i])) := by
  letI := rclikeOfRCOps R
  simp only [fwdFDeriv_simproc, ops_simp]

/-- Two entries: the first read pulls back through the update rule (one entry written), the second
through the one-hot. -/
example (i j : Fin n) : (letI := rclikeOfRCOps R; revFDeriv R (fun x : R^[n] => x[i] * x[j])) =
    (letI := rclikeOfRCOps R; fun x =>
      (x[i] * x[j], fun dr =>
        let dx := (0 : R^[n]).set j (x[i] * dr)
        dx.set i (dx[i] + x[j] * dr))) := by
  letI := rclikeOfRCOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- A pair index on a matrix. -/
example (i : Fin n) (j : Fin m) :
    (letI := rclikeOfRCOps R; revFDeriv R (fun A : R^[n, m] => A[i, j])) =
    (letI := rclikeOfRCOps R; fun A => (A[i, j], fun dr => (0 : R^[n, m]).set (i, j) dr)) := by
  letI := rclikeOfRCOps R
  simp only [revFDeriv_simproc, ops_simp]
