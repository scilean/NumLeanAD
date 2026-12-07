/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The stack rules through the engine

The opt-in rules with a `TapeSplit` premise, `Tensor.ofFn.arg_f.HasRevFDerivUpdate_stack_rule` and
`forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule`, and `Fin.foldl`'s. Each `example` goes
through the kernel, unlike a `def` under `assuming` alone. An input, or a projection chain of it, is
read from `x` by the backward pass and is no slot of the tape.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n m : ℕ}

attribute [local data_synth 1200] Tensor.ofFn.arg_f.HasRevFDerivUpdate_stack_rule
  forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule Fin.foldl.arg_initf.HasRevFDerivUpdate_stack_rule

-- One loop writes the values and the tapes (`x[i]`, read by the entry's pullback).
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
  (y, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx j =>
          let i := NumLean.fromFin j;
          let dyi := dy[i];
          let t := TapeStack.get s j;
          let dy₁ := (starRingEnd R) t • dyi;
          let dy₂ := (starRingEnd R) t • dyi;
          let dx := dx.set i (dx[i] + dy₁);
          let dx := dx.set i (dx[i] + dy₂);
          dx)
        0;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => (Tensor.ofFn fun i : Fin n => x[i] * x[i] : R^[n])) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩

-- At a pair index.
/--
info: fun x =>
  let as :=
    forAllInAcc₂ (0...m * n) ⟨0, TapeStack.empty R (m * n)⟩ fun as k h =>
      let j := finOfMem k h;
      let i := NumLean.fromFin j;
      let y₁ := x[i];
      let y := ROps.exp y₁;
      ⟨as.fst.set i y, TapeStack.set as.snd j y⟩;
  let y := as.fst;
  let s := as.snd;
  (y, fun dy =>
    let dx :=
      Fin.foldl (m * n)
        (fun dx j =>
          let i := NumLean.fromFin j;
          let dyi := dy[i];
          let t := TapeStack.get s j;
          let dy := dyi * t;
          let dx := dx.set i (dx[i] + dy);
          dx)
        0;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R
      (fun x : R^[m, n] => (Tensor.ofFn fun ij : Fin m × Fin n => ROps.exp x[ij] : R^[m, n])) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩

-- Under a top-level `let`, with a `let` in the entry; the entry's tape is `(c i, r)`.
/--
info: fun x =>
  let y₁ := x + x;
  let as :=
    forAllInAcc₂ (0...n) ⟨0, TapeStack.empty (R × R) n⟩ fun as k h =>
      let j := finOfMem k h;
      let i := NumLean.fromFin j;
      let y₁ := y₁[i];
      let y₁_1 := c i;
      let y₁ := y₁ * y₁_1;
      let y₁_2 := y₁ * y₁;
      ⟨as.fst.set i y₁_2, TapeStack.set as.snd j (y₁_1, y₁)⟩;
  let y := as.fst;
  let s := as.snd;
  (y, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx j =>
          let i := NumLean.fromFin j;
          let dyi := dy[i];
          let t := TapeStack.get s j;
          let dy₁ := (starRingEnd R) t.2 • dyi;
          let dy₂ := (starRingEnd R) t.2 • dyi;
          let dx₂ := dy₁ + dy₂;
          let dy₂ := (starRingEnd R) t.1 • dx₂;
          let dx := dx.set i (dx[i] + dy₂);
          dx)
        0;
    let dx := dx + dx;
    dx)
-/
#guard_msgs in
example (c : Fin n → R) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] =>
      let y := x + x; (Tensor.ofFn fun i : Fin n => let r := y[i] * c i; r * r : R^[n])) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩

-- A loop with a tape-free step: the step reads nothing but `t`, a constant, and `x[i]`.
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
      forAllInAcc (0...n) (0 : R) fun acc i h => acc * t + x[finOfMem i h]) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩

-- The accumulator is a slot, `x` is not: the step reads `acc` and an input.
/--
info: fun x =>
  let as :=
    forAllInAcc₂ (0...n) ⟨0, TapeStack.empty (R × R) n⟩ fun as i h =>
      let xa₂ := as.fst;
      let y₁ := x.dot x;
      let y₁_1 := xa₂ * y₁;
      ⟨y₁_1, TapeStack.set as.snd (finOfMem i h) (xa₂, y₁)⟩;
  let a := as.fst;
  let s := as.snd;
  (a, fun dy =>
    let dxda :=
      forAllInAcc₂ (0...n) ⟨0, dy⟩ fun dxda k h =>
        let t := TapeStack.get s (finOfMem k h).rev;
        let dy := dxda.snd;
        let dx₁ := dxda.fst;
        let dy₁ := (starRingEnd R) t.1 • dy;
        let dy₂ := (starRingEnd R) t.2 • dy;
        let dz := dy₁ • x;
        let dy := dy₁ • x;
        let dx₁ := dx₁ + dz;
        let dx₁ := dx₁ + dy;
        let dx₂ := 0 + dy₂;
        ⟨dx₁, dx₂⟩;
    let dx := dxda.fst;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] =>
      forAllInAcc (0...n) (0 : R) fun acc _ _ => acc * x.dot x) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩

-- `Fin.foldl`'s stack rule.
/--
info: fun x =>
  let x :=
    Fin.foldl n
      (fun as i =>
        let a := as.1;
        let s := as.2;
        let x₁ := x[i];
        let y₁ := a * x₁;
        (y₁, TapeStack.set s i (a, x₁)))
      (0, TapeStack.empty (R × R) n);
  let a := x.1;
  let s := x.2;
  (a, fun dy =>
    let x :=
      Fin.foldr n
        (fun i dxda =>
          let dx := dxda.1;
          let da := dxda.2;
          let t := TapeStack.get s i;
          let dy₁ := (starRingEnd R) t.1 • da;
          let dy₂ := (starRingEnd R) t.2 • da;
          let dx₁ := dx.set i (dx[i] + dy₁);
          let dx₂ := 0 + dy₂;
          (dx₁, dx₂))
        (0, dy);
    let dx := x.1;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] =>
      Fin.foldl n (fun acc i => acc * x[i]) (0 : R)) f' := by
  letI := rclikeOfOps R; exact ⟨_, by data_synth_trace⟩
