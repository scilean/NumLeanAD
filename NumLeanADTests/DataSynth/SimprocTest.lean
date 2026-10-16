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

-- leading `let`s of the function are instantiated at the entry of both engines
example : ∃ f', HasFwdFDeriv ℝ (let c : ℝ := 2; fun x => c * x) f' := ⟨_, by data_synth⟩

example : ∃ f', HasRevFDeriv ℝ (let c : ℝ := 2; fun x => c * x) f' := ⟨_, by data_synth⟩

example : fwdFDeriv ℝ (let c : ℝ := 2; fun x : ℝ => c * x) = fun x dx => (2 * x, 2 * dx) := by
  simp only [fwdFDeriv_simproc]
