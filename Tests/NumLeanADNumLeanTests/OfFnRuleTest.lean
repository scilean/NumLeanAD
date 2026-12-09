/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `Tensor.ofFn` rules through the engine

`fun x : R^[n] => ⊞ i => x[i] * x[i]` at a generic lawful real scalar `R`: the rule's `Tensor`
classes occur only in the conclusion's codomain, which the rule compiler copies into the key
(`Rule.hasCod`). The pullback accumulates the entries' pullbacks in a fold.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}

/-- The reverse output: the entries' pullbacks accumulated in a fold (each `x[i]` is read from the
variable itself, so the `getElem` update rule applies: one entry written). -/
example :
    (letI := rclikeOfOps R;
      revFDeriv R (fun x : R^[n] => (Tensor.ofFn fun i : Fin n => x[i] * x[i] : R^[n]))) =
    (letI := rclikeOfOps R; fun x =>
      ((Tensor.ofFn fun i : Fin n => x[i] * x[i] : R^[n]), fun dy =>
        Fin.foldl n (fun dx i =>
          let dx := dx.set i (dx[i] + x[i] * dy[i])
          dx.set i (dx[i] + x[i] * dy[i])) (0 : R^[n]))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output: the entries' tangents, read into a tensor. -/
example :
    (letI := rclikeOfOps R;
      fwdFDeriv R (fun x : R^[n] => (Tensor.ofFn fun i : Fin n => x[i] * x[i] : R^[n]))) =
    (letI := rclikeOfOps R; fun x dx =>
      ((Tensor.ofFn fun i : Fin n => x[i] * x[i] : R^[n]),
        (Tensor.ofFn fun i : Fin n => x[i] * dx[i] + x[i] * dx[i] : R^[n]))) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

-- The engine's raw output, before the simproc forms normalize it (`data_synth_trace`,
-- `DataSynthTrace.lean`): the entries' pullbacks accumulated in a fold.
/--
info: fun x =>
  let y₁ :=
    ⊞ i =>
      let y₁ := x[i];
      let y₁ := y₁ * y₁;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let y₁ := x[i];
          let dyi := dy[i];
          let dy₁ := (starRingEnd R) y₁ • dyi;
          let dy₂ := (starRingEnd R) y₁ • dyi;
          let dx := dx.set i (dx[i] + dy₁);
          let dx := dx.set i (dx[i] + dy₂);
          dx)
        0;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => (Tensor.ofFn fun i : Fin n => x[i] * x[i] : R^[n])) f' :=
  ⟨_, by data_synth_trace⟩

-- A `let` telescope whose body is an `ofFn` reading the `let` variable: the body's pullback is a
-- fold into the context's cotangent, a computation and not a syntactic pair, which the let level
-- splits by its projections (`Rev.lean`, `forceLevel`); the level is lifted (`x` is dead in the
-- body), so the proof needs `RCLike R` as a local instance (`letI` in the tactic block).
/--
info: fun x =>
  let y₁ := x + x;
  let y₁_1 :=
    ⊞ i =>
      let y₁ := y₁[i];
      let y₁ := y₁ * y₁;
      y₁;
  (y₁_1, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let y₁ := y₁[i];
          let dyi := dy[i];
          let dy₁ := (starRingEnd R) y₁ • dyi;
          let dy₂ := (starRingEnd R) y₁ • dyi;
          let dx := dx.set i (dx[i] + dy₁);
          let dx := dx.set i (dx[i] + dy₂);
          dx)
        0;
    let dx := dx + dx;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R
      (fun x : R^[n] => let y := x + x; (Tensor.ofFn fun i : Fin n => y[i] * y[i] : R^[n])) f' :=
  ⟨_, by letI := rclikeOfOps R; data_synth_trace⟩

/-! ### A pair index

`fun x : R^[m, n] => ⊞ ij => x[ij] * x[ij]`: the `Fin n` rules do not apply (the index is
`Fin m × Fin n`), the `IndexType` rules (`Tensor.ofFn.arg_f.*_index_rule`, priority 900) do: the
pullback's fold runs over `Fin (m * n)` and reads the entry `fromFin j`. -/

/-- The reverse output at a pair index. -/
example {m : ℕ} :
    (letI := rclikeOfOps R;
      revFDeriv R (fun x : R^[m, n] =>
        (Tensor.ofFn fun ij : Fin m × Fin n => x[ij] * x[ij] : R^[m, n]))) =
    (letI := rclikeOfOps R; fun x =>
      ((Tensor.ofFn fun ij : Fin m × Fin n => x[ij] * x[ij] : R^[m, n]), fun dy =>
        Fin.foldl (m * n) (fun dx j =>
          let i : Fin m × Fin n := NumLean.IndexType.fromFin j
          let dx := dx.set i (dx[i] + x[i] * dy[i])
          dx.set i (dx[i] + x[i] * dy[i])) (0 : R^[m, n]))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output at a pair index: the same shape as at `Fin n`. -/
example {m : ℕ} :
    (letI := rclikeOfOps R;
      fwdFDeriv R (fun x : R^[m, n] =>
        (Tensor.ofFn fun ij : Fin m × Fin n => x[ij] * x[ij] : R^[m, n]))) =
    (letI := rclikeOfOps R; fun x dx =>
      ((Tensor.ofFn fun ij : Fin m × Fin n => x[ij] * x[ij] : R^[m, n]),
        (Tensor.ofFn fun ij : Fin m × Fin n => x[ij] * dx[ij] + x[ij] * dx[ij] : R^[m, n]))) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

/-! ### A read whose proof mentions the index of the fold

`fun y : R^[n] => ⊞ ij => P[ij.1, 0] * y[ij.2]` with `P : R^[m, 2]`: the read `P[ij.1, 0]` is at the typed index
`(ij.1, ⟨0, h ij⟩)`, with a proof that mentions `ij`. Under the `let i := fromFin j` of the pullback's fold,
`Lean.Meta.letToHave` finds a dependence on the value of `i` that is not one, and `simp` rewrote nothing under
it: the `conj y • dy` of the product rule stayed in the program, and `autodiff` refused the program. The output
of the engine has that `let` as a `have` (`DataSynth.letsToHaves`), so the body is normalized. -/

/-- The reverse output: no conjugation is left under the fold. -/
example {m : ℕ} (P : R^[m, 2]) :
    (letI := rclikeOfOps R;
      revFDeriv R (fun y : R^[n] =>
        (Tensor.ofFn fun ij : Fin m × Fin n => P[ij.1, 0] * y[ij.2] : R^[m, n]))) =
    (letI := rclikeOfOps R; fun y =>
      ((Tensor.ofFn fun ij : Fin m × Fin n => P[ij.1, 0] * y[ij.2] : R^[m, n]), fun dy =>
        Fin.foldl (m * n) (fun dx j =>
          let i : Fin m × Fin n := NumLean.IndexType.fromFin j
          dx.set i.2 (dx[i.2] + P[i.1, 0] * dy[i])) (0 : R^[n]))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]
  rfl
