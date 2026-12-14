/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The rules of `‖x‖₂²` and `‖x‖₂` through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R`: the outputs of forward, reverse,
accumulating reverse and vectorized forward mode, for tensors, `SmallTensor` vectors, the scalar and a
product. `‖x‖₂²` is differentiable everywhere; the rule of `‖x‖₂` has the side condition `f x ≠ 0`.
-/

open NumLean (Tensor SmallTensor RealModelOps LawfulRealModelOps ToReal)
open NumLeanAD NumLeanADNumLeanTests
open scoped NumLean

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {m n : ℕ}

/-! ## `‖x‖₂²` of a tensor: everywhere -/

/-- The pullback scales `x` once, where that of `x.dot x` scales it twice and adds. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => ‖x‖₂²)) =
    (letI := rclikeOfOps R; fun x => (‖x‖₂², fun dr => (2 * dr) • x)) := by
  simp only [revFDeriv_simproc]

example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => ‖x‖₂²)) =
    (letI := rclikeOfOps R; fun x dx => (‖x‖₂², 2 * x.dot dx)) := by
  simp only [fwdFDeriv_simproc]

/--
info: fun x =>
  let y₁ := ‖x‖₂²;
  (y₁, fun dy =>
    let dx := (2 * dy) • x;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => ‖x‖₂²) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x =>
  let y₁ := ‖x‖₂²;
  (y₁, fun dr dx =>
    let dx_1 := (2 * dr) • x;
    let dx := dx + dx_1;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => ‖x‖₂²) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x x' =>
  let y₁ := ‖x‖₂²;
  let y₂ := 2 * x.dot x';
  (y₁, y₂)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => ‖x‖₂²) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x x' =>
  let y₁ := ‖x‖₂²;
  let y₂ := 2 • x *ᵥ x';
  (y₁, y₂)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasVecFwdFDeriv R (Fin m) (YI := R^[m]) (fun x : R^[n] => ‖x‖₂²) f' := ⟨_, by data_synth_trace⟩

-- a residual
/--
info: fun x =>
  let y₁ := A *ᵥ x;
  let y₁ := y₁ - b;
  let y₁_1 := ‖y₁‖₂²;
  (y₁_1, fun dy =>
    let dy := (2 * dy) • y₁;
    let dx := dy *ᵥ A;
    dx)
-/
#guard_msgs in
example (A : R^[m, n]) (b : R^[m]) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => ‖A *ᵥ x - b‖₂²) f' := ⟨_, by data_synth_trace⟩

/-! ## `‖x‖₂` of a tensor, away from `0` -/

/--
info: fun x =>
  let y₁ := x - b;
  let s := ‖y₁‖₂;
  (s, fun dy =>
    let dy := (dy / s) • y₁;
    dy)
-/
#guard_msgs in
example (b : R^[n]) (h : ∀ x : R^[n], x - b ≠ 0) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => ‖x - b‖₂) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x =>
  let y₁ := x - b;
  let s := ‖y₁‖₂;
  (s, fun dr dx =>
    let dy := (dr / s) • y₁;
    let dx := dx + dy;
    dx)
-/
#guard_msgs in
example (b : R^[n]) (h : ∀ x : R^[n], x - b ≠ 0) : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => ‖x - b‖₂) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x x' =>
  let y₁ := x - b;
  let s := ‖y₁‖₂;
  let y₂ := y₁.dot x' / s;
  (s, y₂)
-/
#guard_msgs in
example (b : R^[n]) (h : ∀ x : R^[n], x - b ≠ 0) : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => ‖x - b‖₂) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x x' =>
  let y₁ := x - b;
  let s := ‖y₁‖₂;
  let y₂ := s⁻¹ • y₁ *ᵥ x';
  (s, y₂)
-/
#guard_msgs in
example (b : R^[n]) (h : ∀ x : R^[n], x - b ≠ 0) : letI := rclikeOfOps R
    ∃ f', HasVecFwdFDeriv R (Fin m) (YI := R^[m]) (fun x : R^[n] => ‖x - b‖₂) f' := ⟨_, by data_synth_trace⟩

-- without the hypothesis the rule does not apply
/--
error: data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  ‖x‖₂
  NumLeanAD.RNorm.rnorm.arg_x.HasRevFDerivUpdate_rule: the side condition ∀ (x : R^[n]), x ≠ 0 was not discharged (prove it with `(disch := tac)`, or set `data_synth.sorrySides` to close it with `sorry`)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => ‖x‖₂) f' := ⟨_, by data_synth⟩

/-! ## The scalar -/

/--
info: fun x =>
  let y₁ := ‖x‖₂²;
  (y₁, fun dy =>
    let dx := (2 * dy) • x;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => ‖x‖₂²) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x x' =>
  let y₁ := ‖x‖₂²;
  let y₂ := 2 * (x * x');
  (y₁, y₂)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R => ‖x‖₂²) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x x' =>
  let y₁ := ‖x‖₂²;
  let y₂ := (2 * x) • x';
  (y₁, y₂)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasVecFwdFDeriv R (Fin m) (YI := R^[m]) (fun x : R => ‖x‖₂²) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x =>
  let y₁ := x - b;
  let s := ‖y₁‖₂;
  (s, fun dy =>
    let dy := (dy / s) • y₁;
    dy)
-/
#guard_msgs in
example (b : R) (h : ∀ x : R, x - b ≠ 0) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => ‖x - b‖₂) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x x' =>
  let y₁ := x - b;
  let y₂ := x' - 0;
  let s := ‖y₁‖₂;
  let y₂ := y₁ * y₂ / s;
  (s, y₂)
-/
#guard_msgs in
example (b : R) (h : ∀ x : R, x - b ≠ 0) : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R => ‖x - b‖₂) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x x' =>
  let y₁ := x - b;
  let s := ‖y₁‖₂;
  let y₂ := (y₁ / s) • x';
  (s, y₂)
-/
#guard_msgs in
example (b : R) (h : ∀ x : R, x - b ≠ 0) : letI := rclikeOfOps R
    ∃ f', HasVecFwdFDeriv R (Fin m) (YI := R^[m]) (fun x : R => ‖x - b‖₂) f' := ⟨_, by data_synth_trace⟩

/-! ## `SmallTensor` vectors -/

/--
info: fun x =>
  let y₁ := ‖x‖₂²;
  (y₁, fun dy =>
    let dx := (2 * dy) • x;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : SmallTensor R h(3) => ‖x‖₂²) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x x' =>
  let y₁ := ‖x‖₂²;
  let y₂ := 2 * x.dot x';
  (y₁, y₂)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : SmallTensor R h(3) => ‖x‖₂²) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x =>
  let s := ‖x‖₂;
  (s, fun dy =>
    let dx := (dy / s) • x;
    dx)
-/
#guard_msgs in
example (h : ∀ x : SmallTensor R h(3), x ≠ 0) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : SmallTensor R h(3) => ‖x‖₂) f' := ⟨_, by data_synth_trace⟩

/--
info: fun x x' =>
  let s := ‖x‖₂;
  let y₂ := x.dot x' / s;
  (s, y₂)
-/
#guard_msgs in
example (h : ∀ x : SmallTensor R h(3), x ≠ 0) : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : SmallTensor R h(3) => ‖x‖₂) f' := ⟨_, by data_synth_trace⟩

/-! ## A product (reverse mode) -/

/--
info: fun x =>
  let y₁ := ‖x‖₂²;
  (y₁, fun dy =>
    let dx := (2 * dy) • x;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] × R => ‖x‖₂²) f' := ⟨_, by data_synth_trace⟩
