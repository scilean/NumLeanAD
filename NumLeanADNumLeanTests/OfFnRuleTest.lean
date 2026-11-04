module

import NumLeanADNumLean
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `Tensor.ofFn` rules through the engine

`fun x : R^[n] => ⊞ i => x[i] * x[i]` at a generic lawful real scalar `R`: the rule's `Tensor`
classes occur only in the conclusion's codomain, which the rule compiler copies into the key
(`Rule.hasCod`). The primal binds the entries' `(value, pullback)` pairs once (`ydf`, a `Vector`;
the pullback closures hold the entries' intermediate values), the value tensor reads `ydf[i].1`
and the pullback accumulates the stored pullbacks `ydf[i].2` in a fold; so an entry's forward
pass runs once in total, not once more per pullback. The equality tests run `simp -zeta`, since
zeta would copy `ydf`'s value into its two uses, and end in `rfl`, as `autodiff`'s proofs do
(`Autodiff.lean`, `uncurriedProof`): the `*` that `ops_simp` makes of the engine's `conj y • dy`
carries the `Mul R` of `rclikeOfOps R`, the right-hand side's the `Mul R` of `ROps R`, equal at
default transparency; the raw shape is pinned by `data_synth_trace` below.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}

/-- The reverse output: the entries' `(value, pullback)` pairs stored once, the value tensor and
the fold reading them (each `x[i]` is read from the variable itself, so the `getElem` update rule
applies: one entry written per pullback). -/
example :
    (letI := rclikeOfOps R;
      revFDeriv R (fun x : R^[n] => (Tensor.ofFn fun i : Fin n => x[i] * x[i] : R^[n]))) =
    (letI := rclikeOfOps R; fun x =>
      let ydf : Vector (R × (R → R^[n] → R^[n])) n := Vector.ofFn fun i =>
        let y := x[i]
        let y' := y * y
        (y', fun dyi dx =>
          let dy₁ := y * dyi
          let dy₂ := y * dyi
          let dx := dx.set i (dx[i] + dy₁)
          let dx := dx.set i (dx[i] + dy₂)
          dx)
      let y := (Tensor.ofFn fun i : Fin n => ydf[i].1 : R^[n])
      (y, fun dy =>
        let dx := Fin.foldl n (fun dx i =>
          let ydfi := ydf[i]
          let df' := ydfi.2
          let dyi := dy[i]
          let dx := df' dyi dx
          dx) (0 : R^[n])
        dx)) := by
  letI := rclikeOfOps R
  simp -zeta only [revFDeriv_simproc, ops_simp]
  rfl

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
-- `DataSynthTrace.lean`): `ydf` bound once (the emitter binds a data computation once; the
-- entries' pullbacks are materialized inside it with their tapes), the value tensor and the fold
-- reading it.
/--
info: fun x =>
  let ydf :=
    Vector.ofFn fun i =>
      let y₁ := x[i];
      let y₁_1 := y₁ * y₁;
      (y₁_1, fun dyi dx =>
        let dy₁ := (starRingEnd R) y₁ • dyi;
        let dy₂ := (starRingEnd R) y₁ • dyi;
        let dx := dx.set i (dx[i] + dy₁);
        let dx := dx.set i (dx[i] + dy₂);
        dx);
  let y₁ := ⊞ i => ydf[i].1;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let x := ydf[i];
          let df' := x.2;
          let dyi := dy[i];
          let dx := df' dyi dx;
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
  let ydf :=
    Vector.ofFn fun i =>
      let y₁ := y₁[i];
      let y₁_1 := y₁ * y₁;
      (y₁_1, fun dyi dx =>
        let dy₁ := (starRingEnd R) y₁ • dyi;
        let dy₂ := (starRingEnd R) y₁ • dyi;
        let dx := dx.set i (dx[i] + dy₁);
        let dx := dx.set i (dx[i] + dy₂);
        dx);
  let y₁ := ⊞ i => ydf[i].1;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let x := ydf[i];
          let df' := x.2;
          let dyi := dy[i];
          let dx := df' dyi dx;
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
stored pairs are indexed by `Fin (m * n)` (the entry `fromFin j` at `j`), the value tensor reads
`ydf[toFin ij]`, and the pullback's fold runs over `Fin (m * n)` and reads the entry `fromFin j`. -/

/-- The reverse output at a pair index. -/
example {m : ℕ} :
    (letI := rclikeOfOps R;
      revFDeriv R (fun x : R^[m, n] =>
        (Tensor.ofFn fun ij : Fin m × Fin n => x[ij] * x[ij] : R^[m, n]))) =
    (letI := rclikeOfOps R; fun x =>
      let ydf : Vector (R × (R → R^[m, n] → R^[m, n])) (m * n) := Vector.ofFn fun j =>
        let i : Fin m × Fin n := NumLean.IndexType.fromFin j
        let y := x[i]
        let y' := y * y
        (y', fun dyi dx =>
          let dy₁ := y * dyi
          let dy₂ := y * dyi
          let dx := dx.set i (dx[i] + dy₁)
          let dx := dx.set i (dx[i] + dy₂)
          dx)
      let y := (Tensor.ofFn fun ij : Fin m × Fin n => ydf[NumLean.IndexType.toFin ij].1 : R^[m, n])
      (y, fun dy =>
        let dx := Fin.foldl (m * n) (fun dx j =>
          let i : Fin m × Fin n := NumLean.IndexType.fromFin j
          let ydfj := ydf[j]
          let df' := ydfj.2
          let dyi := dy[i]
          let dx := df' dyi dx
          dx) (0 : R^[m, n])
        dx)) := by
  letI := rclikeOfOps R
  simp -zeta only [revFDeriv_simproc, ops_simp]
  rfl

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
