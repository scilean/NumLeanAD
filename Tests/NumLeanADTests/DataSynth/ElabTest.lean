/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD

/-!
# The `data_synth` tactic
-/

open NumLeanAD

example : HasFwdFDeriv ℝ (fun x : ℝ => x * x + Real.sin x)
    (fun x dx => (x * x + Real.sin x, x * dx + x * dx + dx * Real.cos x)) := by
  data_synth

example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => let y := x * x; y + x) f' := ⟨_, by data_synth⟩

-- products, projections and `Prod.mk`
example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ × ℝ => (x.1 * x.2, Real.exp x.2 + x.1)) f' :=
  ⟨_, by data_synth⟩

example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ × ℝ => let y := (x.2, x.1); y.1 * y.2) f' :=
  ⟨_, by data_synth⟩

-- an outer variable
example (c : ℝ) : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => c * x) f' := ⟨_, by data_synth⟩

-- a premise under a binder: the `pi` rule on a lambda body
example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => fun i : Fin 3 => x * ((i : ℕ) : ℝ)) f' :=
  ⟨_, by data_synth⟩

-- a binder slot: the sum rule's premise `∀ i, HasFwdFDeriv ℝ (f · i) (f' i)`; the given `f'`
-- (the simplified tangent, no `let`) is checked by `isDefEq` against the synthesized one
example : HasFwdFDeriv ℝ (fun x : ℝ => ∑ i : Fin 3, x * ((i : ℕ) : ℝ))
    (fun x dx => ∑ i : Fin 3, (x * ((i : ℕ) : ℝ), ((i : ℕ) : ℝ) * dx)) := by
  data_synth

-- reverse mode: the sum and the pi rule, the family's pullback forced once into the fold
example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => ∑ i : Fin 3, x * ((i : ℕ) : ℝ)) f' :=
  ⟨_, by data_synth⟩

example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => fun i : Fin 3 => x * ((i : ℕ) : ℝ)) f' :=
  ⟨_, by data_synth⟩

-- a packed slot: the fold rule's premise `∀ i, R ℝ (fun xa : ℝ × ℝ => f xa.1 xa.2 i) (f' i)`
example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => Fin.foldl 3 (fun acc i => acc * x + ((i : ℕ) : ℝ)) x) f' :=
  ⟨_, by data_synth⟩

example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => Fin.foldl 2 (fun acc _i => acc + x * x) (x * 2)) f' :=
  ⟨_, by data_synth⟩

-- the debug option checks the proof
set_option data_synth.check true in
example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => Real.exp x * x) f' := ⟨_, by data_synth⟩

/--
error: data_synth: the synthesized function is not definitionally equal to the given one
synthesized:
  fun x x' =>
    let y₁ := x * x;
    let y₂ := x * x' + x * x';
    (y₁, y₂)
given:
  fun x dx => (x * x, dx)
-/
#guard_msgs in
example : HasFwdFDeriv ℝ (fun x : ℝ => x * x) (fun x dx => (x * x, dx)) := by data_synth

-- failures name the rules that were tried and the premise that had none: the rule, its premise (a
-- premise under binders as `hf (∀ i, …)`) and the subterm it was tried on
/--
error: data_synth: no rule of NumLeanAD.HasFwdFDeriv applies to
  √x + x
  HAdd.hAdd.arg_a0a1.HasFwdFDeriv_comp_rule: premise hf on √x: no rule for Real.sqrt
-/
#guard_msgs in
example : HasFwdFDeriv ℝ (fun x : ℝ => Real.sqrt x + x) (fun x dx => (x, dx)) := by data_synth

/--
error: data_synth: no rule of NumLeanAD.HasFwdFDeriv applies to
  x / √x
  HDiv.hDiv.arg_a0.HasFwdFDeriv_comp_rule: the body does not match
  NumLeanAD.HDiv.hDiv.arg_a0.HasFwdFDeriv_const_rule: the body does not match
  HDiv.hDiv.arg_a0a1.HasFwdFDeriv_comp_rule: premise hg on √x: no rule for Real.sqrt
-/
#guard_msgs in
example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => x / Real.sqrt x) f' := ⟨_, by data_synth⟩

/--
error: data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  x / √x
  NumLeanAD.HDiv.hDiv.arg_a0.HasRevFDerivUpdate_const_rule: the body does not match
  HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule: premise hg on √x: no rule for Real.sqrt
-/
#guard_msgs in
example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => x / Real.sqrt x) f' := ⟨_, by data_synth⟩

/--
error: data_synth: no rule of NumLeanAD.HasFwdFDeriv applies to
  ∑ i, √x
  Finset.sum.arg_f.HasFwdFDeriv_rule: premise hf (∀ i, …) on fun i => √x: no rule for Real.sqrt
-/
#guard_msgs in
example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => ∑ i : Fin 2, Real.sqrt x) f' := ⟨_, by data_synth⟩

-- a local function without a hypothesis
/--
error: data_synth: no rule of NumLeanAD.HasFwdFDeriv applies to
  f x + x
  HAdd.hAdd.arg_a0a1.HasFwdFDeriv_comp_rule: premise hf on f x: no hypothesis NumLeanAD.HasFwdFDeriv ℝ f _ in the context
-/
#guard_msgs in
example (f : ℝ → ℝ) : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => f x + x) f' := ⟨_, by data_synth⟩

/--
error: data_synth: no hypothesis NumLeanAD.HasFwdFDeriv ℝ f _ in the context, in
  f a✝
-/
#guard_msgs in
example (f : ℝ → ℝ) : ∃ f', HasFwdFDeriv ℝ f f' := ⟨_, by data_synth⟩

-- the lifted levels' `hp₁` are proved by the engine (`clmProof`, s4), so no `sorry` is left, with a
-- discharger or without one (before s4 the run without a discharger left `hp₁ := sorry`)
#guard_msgs in
example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => let y := x * x; let z := y + x; z * y) f' :=
  ⟨_, by data_synth (disch := fun_prop)⟩

#guard_msgs in
example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => let y := x * x; let z := y + x; z * y) f' :=
  ⟨_, by data_synth⟩

-- reverse goals: `HasRevFDeriv`, `HasRevFDerivUpdate`, products, outer variables
example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => x * x) f' := ⟨_, by data_synth⟩

example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => let y := Real.exp x; y * y) f' := ⟨_, by data_synth⟩

example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => let y := x * x; y + x) f' := ⟨_, by data_synth⟩

example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ × ℝ => (x.1 * x.2, Real.exp x.2)) f' :=
  ⟨_, by data_synth⟩

example (c : ℝ) : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => c * x) f' := ⟨_, by data_synth⟩

-- the simplified `f'` stated explicitly is checked by `isDefEq` against the synthesized one
example : HasRevFDeriv ℝ (fun x : ℝ => let y := x * x; y + x)
    (fun x =>
      let y₁ := x * x
      let y₂ := y₁ + x
      (y₂, fun dy =>
        let dy₁ := (starRingEnd ℝ) x • dy
        let dy₂ := (starRingEnd ℝ) x • dy
        let dx := dy + dy₁
        let dx := dx + dy₂
        dx)) := by
  data_synth

-- a wrong `f'` is rejected
/--
error: data_synth: the synthesized function is not definitionally equal to the given one
synthesized:
  fun x =>
    let y₁ := x * x;
    (y₁, fun dy =>
      let dy₁ := (starRingEnd ℝ) x • dy;
      let dy₂ := (starRingEnd ℝ) x • dy;
      let dx := dy₁ + dy₂;
      dx)
given:
  fun x => (x * x, fun dy => dy)
-/
#guard_msgs in
example : HasRevFDeriv ℝ (fun x : ℝ => x * x) (fun x => (x * x, fun dy => dy)) := by data_synth

-- a relation without a synthesizer is named
/-- error: data_synth: no synthesizer for the relation Eq -/
#guard_msgs in
example : (1 : ℝ) = 1 := by data_synth

-- the propositional tier: the tangent of a constant has no `* 0` and no atom binding
example : ∃ f', HasFwdFDeriv ℝ (fun x : ℝ => let a := x * 2; let b := a + 3; b * b) f' :=
  ⟨_, by data_synth⟩

-- the simplified `f'` stated explicitly is checked by `isDefEq` against the synthesized one
example : HasFwdFDeriv ℝ (fun x : ℝ => let a := x * 2; let b := a + 3; b * b)
    (fun x x' =>
      let y₁ := x * 2
      let y₂ := 2 * x'
      let y₁ := y₁ + 3
      let y₁_1 := y₁ * y₁
      let y₂ := y₁ * y₂ + y₁ * y₂
      (y₁_1, y₂)) := by
  data_synth

/-! ### The side conditions -/

-- a division by a numeral (reverse mode: the forward rule for a constant divisor has no condition):
-- the division rule's `∀ x, g x ≠ 0` reaches the default discharger as `∀ x, 2 ≠ 0` (`g`
-- unfolded to the source), which `Sym.simp` with the `@[data_synth_disch]` set closes; no tactic
-- runs (the default discharger has none, `Discharge.lean`)
#guard_msgs in
example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => x / 2) f' := ⟨_, by data_synth⟩

#guard_msgs in
example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => x * x / 2 ^ 2) f' := ⟨_, by data_synth⟩

#guard_msgs in
example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => x / (2 * 3)⁻¹) f' := ⟨_, by data_synth⟩

-- under a let level: the condition is over the level's product domain, `∀ x : ℝ × ℝ, 2 ≠ 0`
#guard_msgs in
example : ∃ f', HasRevFDerivUpdate ℝ (fun x : ℝ => let y := x * x; y / 2 + x * y) f' :=
  ⟨_, by data_synth⟩

-- a hypothesis of the context closes the condition under its binder (`intros; assumption`)
set_option linter.unusedVariables false in
#guard_msgs in
example (c : ℝ) (hc : c ≠ 0) : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => x / c) f' := ⟨_, by data_synth⟩

-- without one, the rule fails naming the condition
/--
error: data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  x / c
  NumLeanAD.HDiv.hDiv.arg_a0.HasRevFDerivUpdate_const_rule: the body does not match
  HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule: the side condition ∀ (x : ℝ), c ≠ 0 was not discharged (prove it with `(disch := tac)`, or set `data_synth.sorrySides` to close it with `sorry`)
-/
#guard_msgs in
example (c : ℝ) : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => x / c) f' := ⟨_, by data_synth⟩

-- `(disch := tac)` runs after the default discharger
set_option linter.unusedVariables false in
#guard_msgs in
example (c : ℝ) (hc : 0 < c) : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => x / c) f' :=
  ⟨_, by data_synth (disch := intros; exact hc.ne')⟩
