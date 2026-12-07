/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The tape form chosen at one site

`Tensor.ofFnStacked` beside a plain `Tensor.ofFn` in one program: no attribute, the primal says
which site stores its tapes, and the plain site keeps the default rule.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}

-- `y` stores its entries' tapes, `z` recomputes them.
/--
info: fun x =>
  let as :=
    forAllInAcc₂ (0...n) ⟨0, TapeStack.empty R n⟩ fun as k h =>
      let j := finOfMem k h;
      let i := NumLean.fromFin j;
      let y₁ := x[i];
      let y₁_1 := y₁ * y₁;
      ⟨as.fst.set i y₁_1, TapeStack.set as.snd j y₁⟩;
  let y := as.fst;
  let s := as.snd;
  let y₁ :=
    ⊞ i =>
      let y₁ := y[i];
      let y₁ := y₁ * y₁;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let y₁ := y[i];
          let dyi := dy[i];
          let dy₁ := (starRingEnd R) y₁ • dyi;
          let dy₂ := (starRingEnd R) y₁ • dyi;
          let dx := dx.set i (dx[i] + dy₁);
          let dx := dx.set i (dx[i] + dy₂);
          dx)
        0;
    let dx :=
      Fin.foldl n
        (fun dx_1 j =>
          let i := NumLean.fromFin j;
          let dyi := dx[i];
          let t := TapeStack.get s j;
          let dy₁ := (starRingEnd R) t • dyi;
          let dy₂ := (starRingEnd R) t • dyi;
          let dx := dx_1.set i (dx_1[i] + dy₁);
          let dx := dx.set i (dx[i] + dy₂);
          dx)
        0;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] =>
      let y : R^[n] := Tensor.ofFnStacked fun i : Fin n => x[i] * x[i]
      let z : R^[n] := Tensor.ofFn fun i : Fin n => y[i] * y[i]
      z) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩

-- The loop.
/--
info: fun x =>
  let as :=
    forAllInAcc₂ (0...n) ⟨0, TapeStack.empty Unit n⟩ fun as i h =>
      let xa₂ := as.fst;
      let y₁ := xa₂ * t;
      let x₁ := x[finOfMem i h];
      let y₁ := y₁ + x₁;
      let x₂ := ();
      ⟨y₁, TapeStack.set as.snd (finOfMem i h) x₂⟩;
  let a := as.fst;
  (a, fun dy =>
    let dxda :=
      forAllInAcc₂ (0...n) ⟨0, dy⟩ fun dxda k h =>
        let dy := dxda.snd;
        let dx₁ := dxda.fst;
        let dy₂ := (starRingEnd R) t • dy;
        let dx₂ := 0 + dy₂;
        let dx₁ := dx₁.set (finOfMem ↑(finOfMem k h).rev ⋯) (dx₁[finOfMem ↑(finOfMem k h).rev ⋯] + dy);
        ⟨dx₁, dx₂⟩;
    let dx := dxda.fst;
    dx)
-/
#guard_msgs in
example (t : R) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] =>
      forAllInAccStacked n (0 : R) fun acc i h => acc * t + x[finOfMem i h]) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩

-- Forward mode goes through the wrapper unchanged.
/--
info: fun x x' =>
  let s₁ :=
    ⊞ i =>
      let y₁ := x[i];
      let y₁ := y₁ * y₁;
      y₁;
  let s₂ :=
    ⊞ i =>
      let y₁ := x[i];
      let y₂ := x'[i];
      let y₂ := y₁ * y₂ + y₁ * y₂;
      y₂;
  (s₁, s₂)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] =>
      (Tensor.ofFnStacked fun i : Fin n => x[i] * x[i] : R^[n])) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩
