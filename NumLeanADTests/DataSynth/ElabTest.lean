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

/--
error: data_synth: no rule for Real.sqrt among the rules of NumLeanAD.HasFwdFDeriv, in
  √x
-/
#guard_msgs in
example : HasFwdFDeriv ℝ (fun x : ℝ => Real.sqrt x + x) (fun x dx => (x, dx)) := by data_synth

-- a relation other than `HasFwdFDeriv`
/-- error: data_synth: relation not supported yet -/
#guard_msgs in
example : ∃ f', HasRevFDeriv ℝ (fun x : ℝ => x * x) f' := ⟨_, by data_synth⟩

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
