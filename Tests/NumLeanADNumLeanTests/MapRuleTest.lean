/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLean
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# `Tensor.map` and `Tensor.zipWith` through the engine

At a generic lawful real scalar `R` a map in the function of a goal is its specification
(`mapSpec`, `NumLeanAD/Rules/NumLean/Map.lean`): `x.map f` is differentiated as `⊞ i => f x[i]` and
`x.zipWith f y` as `⊞ i => f x[i] y[i]`, with the rules of `Tensor.ofFn`. The outputs are pinned
through the simproc forms and as the engine gives them.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ} (a : R)

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => x.map fun v => v * v) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => x.map fun v => v * v) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => x.map fun v => v * v) f' := ⟨_, by data_synth⟩

-- A captured scalar is a constant of type `R`: its rule needs the instance of `rclikeOfOps R` in the context.
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun xy : R^[n] × R^[n] => xy.1.zipWith (fun u v => a * u * v) xy.2) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun xy : R^[n] × R^[n] => xy.1.zipWith (fun u v => a * u * v) xy.2) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by data_synth⟩

/-- The reverse output of a map: that of `⊞ i => x[i] * x[i]`. -/
example :
    (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => x.map fun v => v * v)) =
    (letI := rclikeOfOps R; fun x =>
      ((Tensor.ofFn fun i : Fin n => x[i] * x[i] : R^[n]), fun dy =>
        Fin.foldl n (fun dx i =>
          let dx := dx.set i (dx[i] + x[i] * dy[i])
          dx.set i (dx[i] + x[i] * dy[i])) (0 : R^[n]))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output of a map: the entries' tangents, read into a tensor. -/
example :
    (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => x.map fun v => v * v)) =
    (letI := rclikeOfOps R; fun x dx =>
      ((Tensor.ofFn fun i : Fin n => x[i] * x[i] : R^[n]),
        (Tensor.ofFn fun i : Fin n => x[i] * dx[i] + x[i] * dx[i] : R^[n]))) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

-- The engine's raw output for a map of two tensors with a captured scalar (`data_synth_trace`,
-- `DataSynthTrace.lean`): the pullbacks of the entries accumulated in a fold over both cotangents.
/--
info: fun xy =>
  let y₁ :=
    ⊞ i =>
      let y₁ := xy.1;
      let x₁ := y₁[i];
      let y₁ := a * x₁;
      let y₁_1 := xy.2;
      let x₁ := y₁_1[i];
      let y := ROps.exp x₁;
      let y₁ := y₁ * y;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let y₁ := xy.1;
          let x₁ := y₁[i];
          let y₁ := a * x₁;
          let y₁_1 := xy.2;
          let x₁ := y₁_1[i];
          let y := ROps.exp x₁;
          let dyi := dy[i];
          let dy₁ := (starRingEnd R) y₁ • dyi;
          let dy₂ := (starRingEnd R) y • dyi;
          let dy := dy₁ * y;
          let dx₁ := dx.1;
          let dx := dx.2;
          let dx₂ := dx.set i (dx[i] + dy);
          let dy₁ := (starRingEnd R) a • dy₂;
          let dx₁ := dx₁.set i (dx₁[i] + dy₁);
          (dx₁, dx₂))
        0;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun xy : R^[n] × R^[n] => xy.1.zipWith (fun u v => a * u * ROps.exp v) xy.2) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by data_synth_trace⟩
