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
    let p :=
      have x_1 := (x, x');
      have y := x_1.1;
      have dy := x_1.2;
      have x := (x, x');
      have z := x.1;
      have dz := x.2;
      (y * z, y * dz + z * dy);
    p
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
