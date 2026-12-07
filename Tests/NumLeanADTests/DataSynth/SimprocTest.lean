/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD

/-!
# The simproc form: `fwdFDeriv K f` and `revFDeriv K f` rewritten through the engines
-/

open NumLeanAD

example : fwdFDeriv ℝ (fun x : ℝ => x * x + Real.sin x) =
    fun x dx => (x * x + Real.sin x, x * dx + x * dx + dx * Real.cos x) := by
  simp only [fwdFDeriv_simproc]

-- the reverse output of `RevFixturesTest` for `fun x => let y := Real.exp x; y * y` (`-zeta`: the
-- `let` of the function and of the output stay)
example : revFDeriv ℝ (fun x : ℝ => let y := Real.exp x; y * y) =
    fun x =>
      let y := Real.exp x
      let y₁ := y * y
      (y₁, fun dy =>
        let dy₁ := (starRingEnd ℝ) y • dy
        let dy₂ := (starRingEnd ℝ) y • dy
        let dx := dy₁ + dy₂
        let dx := dx * y
        dx) := by
  simp -zeta only [revFDeriv_simproc]
  rfl

-- an engine failure is logged with the rule and the premise, the term is left alone
/--
error: failed to transform
  fwdFDeriv ℝ fun x => √x + x
data_synth: no rule of NumLeanAD.HasFwdFDeriv applies to
  √x + x
  HAdd.hAdd.arg_a0a1.HasFwdFDeriv_comp_rule: premise hf on √x: no rule for Real.sqrt
---
error: `simp` made no progress
-/
#guard_msgs in
example : fwdFDeriv ℝ (fun x : ℝ => Real.sqrt x + x) = fun x dx => (x, dx) := by
  simp only [fwdFDeriv_simproc]

-- a side condition that depends on the variable (the division rule's `∀ x, g x ≠ 0` with
-- `g x = exp x + 1`): the default discharger's stages (a hypothesis, the numeral set) do not prove
-- it, and the rule fails naming it
/--
error: failed to transform
  revFDeriv ℝ fun x => x / (Real.exp x + 1)
data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  x / (Real.exp x + 1)
  NumLeanAD.HDiv.hDiv.arg_a0.HasRevFDerivUpdate_const_rule: the body does not match
  HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule: the side condition ∀ (x : ℝ), Real.exp x + 1 ≠ 0 was not discharged (prove it with `(disch := tac)`, or set `data_synth.sorrySides` to close it with `sorry`)
---
error: `simp` made no progress
-/
#guard_msgs in
example : revFDeriv ℝ (fun x : ℝ => x / (Real.exp x + 1)) = 0 := by
  simp -zeta only [revFDeriv_simproc]

-- `simp`'s `(disch := tac)` is the last stage of the engine's discharger (`Simproc.lean`): it gets
-- the condition as the rule states it, `∀ x, Real.exp x + 1 ≠ 0` (its `≠` kept: `positivity`
-- takes `≠ 0`, not `¬ _ = 0`), in the engine's context
#guard_msgs in
example : revFDeriv ℝ (fun x : ℝ => x / (Real.exp x + 1)) =
    fun x =>
      let y := Real.exp x
      let y₁ := y + 1
      let y₁_1 := x / y₁
      (y₁_1, fun dy =>
        let s := ((starRingEnd ℝ) y₁ ^ 2)⁻¹
        let dy₁ := -s * (starRingEnd ℝ) x • dy
        let dy₂ := s * (starRingEnd ℝ) y₁ • dy
        let dx := dy₁ * y
        let dx := dx + dy₂
        dx) := by
  simp -zeta (disch := intro x; positivity) only [revFDeriv_simproc]
  rfl

-- leading `let`s of the function are instantiated at the entry of both engines
example : ∃ f', HasFwdFDeriv ℝ (let c : ℝ := 2; fun x => c * x) f' := ⟨_, by data_synth⟩

example : ∃ f', HasRevFDeriv ℝ (let c : ℝ := 2; fun x => c * x) f' := ⟨_, by data_synth⟩

example : fwdFDeriv ℝ (let c : ℝ := 2; fun x : ℝ => c * x) = fun x dx => (2 * x, 2 * dx) := by
  simp only [fwdFDeriv_simproc]
