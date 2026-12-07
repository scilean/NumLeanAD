/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# Division by a constant and `scalar_ne_zero` through the engine

`fun x : R => x * x / c` at a generic lawful real scalar: the `HDiv.hDiv.arg_a0.*_const_rule`s
(`Rules/DivConst.lean`) apply with no side condition (the divisor is a plain argument), where the
engine's two-slot division rule would leave `c ≠ 0` to the discharger. `scalar_ne_zero`
(`Rules/Positivity.lean`) discharges the positivity side conditions `1 + exp (−x) ≠ 0` and
`sumExp y + 2 ≠ 0`.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]

-- The engine's raw output: the pullback scales by `1 / c`, no side condition.
/--
info: fun x =>
  let y₁ := x * x;
  let y₁ := y₁ / c;
  (y₁, fun dy =>
    let dy := dy * (1 / c);
    let dy₁ := (starRingEnd R) x • dy;
    let dy₂ := (starRingEnd R) x • dy;
    let dx := dy₁ + dy₂;
    dx)
-/
#guard_msgs in
example (c : R) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => x * x / c) f' :=
  ⟨_, by data_synth_trace⟩

/-- The normalized reverse output. -/
example (c : R) :
    (letI := rclikeOfOps R; revFDeriv R (fun x : R => x * x / c)) =
    (letI := rclikeOfOps R; fun x => (x * x / c, fun dy =>
      let dy := dy * (1 / c)
      x * dy + x * dy)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output (`ops_simp` writes `dy * (1 / c)` as `dy / c`). -/
example (c : R) :
    (letI := rclikeOfOps R; fwdFDeriv R (fun x : R => x * x / c)) =
    (letI := rclikeOfOps R; fun x dx => (x * x / c, (x * dx + x * dx) / c)) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

/-- `1 + exp (−x) ≠ 0` by positivity. -/
example : ∀ x : R, (fun x : R => 1 + ROps.exp (-x)) x ≠ 0 := by scalar_ne_zero

/-- `sumExp y + 2 ≠ 0` by positivity. -/
example {n : ℕ} : ∀ y : R^[n], Tensor.sumExp y + 2 ≠ 0 := by scalar_ne_zero

/-- `(n : R) * exp x + 1 ≠ 0` by positivity. -/
example (m : ℕ) : ∀ x : R, (m : R) * ROps.exp x + 1 ≠ 0 := by scalar_ne_zero
