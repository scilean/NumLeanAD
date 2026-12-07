/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import Lean.Elab.Tactic

/-!
# Local hypotheses

Rules compiled from the hypotheses of the local context at the start of a run (`collectLocalRules`),
looked up by the function variable they are about: `hf : R K f f'`, the quantified
`hg : ∀ i, R K (g · i) (g' i)` (`i` is a pattern variable assigned by the match), a hypothesis of
the sibling relation used through `comp`, and one of an unrelated relation, which is ignored.
-/

open NumLeanAD Lean Meta Elab

meta section

/-- Logs the synthesized `f'` of the goal prefix `pre` (forward or reverse, by its relation). -/
def logSynth (pre : Expr) : MetaM Unit := do
  let r ← match pre.getAppFn.constName? with
    | some ``HasFwdFDeriv => DataSynth.synthFwd pre
    | _ => DataSynth.synthRev pre
  logInfo m!"{r.out}"

end

-- a function variable with a hypothesis of the engine's relation: forward
example (f : ℝ → ℝ) (f') (hf : HasFwdFDeriv ℝ f f') :
    ∃ f', HasFwdFDeriv ℝ (fun x => f x + f x) f' := ⟨_, by data_synth⟩

-- reverse (accumulating relation), the output pinned: `f' x` once (the second occurrence is the
-- same node), bound with its projections; the value `f x` is used twice, so it is let-bound by
-- the engine (`shareLets`, E16) and its pullback applied once to the summed cotangent
set_option linter.unusedTactic false in
/--
info: fun x =>
  let r := f' x;
  let y₁ := r.1;
  let y₁ := y₁ + y₁;
  (y₁, fun dz dx =>
    let dx_1 := dz + dz;
    let dx := r.2 dx_1 dx;
    dx)
-/
#guard_msgs in
example (f : ℝ → ℝ) (f') (hf : HasRevFDerivUpdate ℝ f f') :
    ∃ f', HasRevFDerivUpdate ℝ (fun x => f x + f x) f' :=
  ⟨_, by
    run_tac Tactic.withMainContext do
      logSynth (← instantiateMVars
        (← Tactic.elabTerm (← `(HasRevFDerivUpdate ℝ (fun x : ℝ => $(mkIdent `f) x + $(mkIdent `f) x))) none))
    data_synth⟩

-- the goal's relation is the other one: the conversion at the root
example (f : ℝ → ℝ) (f') (hf : HasRevFDerivUpdate ℝ f f') :
    ∃ f', HasRevFDeriv ℝ (fun x => f x + f x) f' := ⟨_, by data_synth⟩

-- a quantified hypothesis: `i` is assigned by the match
example (n : ℕ) (g : ℝ → Fin n → ℝ) (g' : Fin n → _)
    (hg : ∀ i, HasRevFDerivUpdate ℝ (g · i) (g' i)) (i : Fin n) :
    HasRevFDerivUpdate ℝ (fun x => g x i) (g' i) := by
  data_synth

example (n : ℕ) (g : ℝ → Fin n → ℝ) (g' : Fin n → _)
    (hg : ∀ i, HasFwdFDeriv ℝ (g · i) (g' i)) (i : Fin n) :
    ∃ f', HasFwdFDeriv ℝ (fun x => g x i * g x i) f' := ⟨_, by data_synth⟩

-- a bare function variable: eta-expanded by the entry and found by the hypothesis
example (f : ℝ → ℝ) (f') (hf : HasRevFDerivUpdate ℝ f f') : HasRevFDerivUpdate ℝ f f' := by
  data_synth

-- a hypothesis of the sibling relation inside an accumulating synthesis, through `comp`
set_option linter.unusedTactic false in
/--
info: fun x =>
  let r := f' x;
  let x₁ := r.1;
  let y := Real.exp x₁;
  (y, fun dz dx =>
    let dy := dz * y;
    let dy := r.2 dy;
    let dx := dx + dy;
    dx)
-/
#guard_msgs in
example (f : ℝ → ℝ) (f') (hf : HasRevFDeriv ℝ f f') :
    ∃ f', HasRevFDerivUpdate ℝ (fun x => Real.exp (f x)) f' :=
  ⟨_, by
    run_tac Tactic.withMainContext do
      logSynth (← instantiateMVars
        (← Tactic.elabTerm (← `(HasRevFDerivUpdate ℝ
          (fun x : ℝ => Real.exp ($(mkIdent `f) x)))) none))
    data_synth⟩

example (f : ℝ → ℝ) (f') (hf : HasRevFDeriv ℝ f f') :
    ∃ f', HasRevFDeriv ℝ (fun x => Real.exp (f x) * x) f' := ⟨_, by data_synth⟩

-- a hypothesis of another relation is ignored: no rule for `f x`
/--
error: data_synth: no hypothesis NumLeanAD.HasRevFDerivUpdate ℝ f _ (or NumLeanAD.HasRevFDeriv ℝ f _) in the context, in
  f x
-/
#guard_msgs in
example (f : ℝ → ℝ) (f') (hf : HasFwdFDeriv ℝ f f') :
    ∃ f', HasRevFDeriv ℝ (fun x => f x) f' := ⟨_, by data_synth⟩

-- the cost is one pass over the context: unrelated hypotheses add no templates, instances,
-- fallbacks or nodes
meta section

open Term in
/-- `m` unrelated hypotheses `g : ℝ → ℝ`, `g'`, `hg : HasFwdFDeriv ℝ g g'`, then `k`. -/
partial def withUnrelated (m : Nat) (k : TermElabM α) : TermElabM α := do
  if m == 0 then return ← k
  let R ← mkArrow (mkConst ``Real) (mkConst ``Real)
  let R' ← mkArrow (mkConst ``Real) (← mkArrow (mkConst ``Real)
    (← mkAppM ``Prod #[mkConst ``Real, mkConst ``Real]))
  withLocalDeclD (.mkSimple s!"g{m}") R fun g =>
  withLocalDeclD (.mkSimple s!"g{m}'") R' fun g' => do
  let T ← mkAppM ``HasFwdFDeriv #[mkConst ``Real, g, g']
  withLocalDeclD (.mkSimple s!"hg{m}") T fun _ =>
    withUnrelated (m - 1) k

open Term in
/-- The counters of the forward engine on `fun x => f x + f x` with the hypothesis about `f` and
`m` unrelated ones in the context. -/
def localCounters (m : Nat) : TermElabM (Nat × Nat × Nat × Nat) := do
  let R ← mkArrow (mkConst ``Real) (mkConst ``Real)
  let R' ← mkArrow (mkConst ``Real) (← mkArrow (mkConst ``Real)
    (← mkAppM ``Prod #[mkConst ``Real, mkConst ``Real]))
  withLocalDeclD `f R fun f => withLocalDeclD `f' R' fun f' => do
  let T ← mkAppM ``HasFwdFDeriv #[mkConst ``Real, f, f']
  withLocalDeclD `hf T fun _ =>
  withUnrelated m do
    let e ← elabTerm (← `(HasFwdFDeriv ℝ (fun x : ℝ => $(mkIdent `f) x + $(mkIdent `f) x))) none
    let r ← DataSynth.synthFwd (← instantiateMVars e)
    return (r.stats.templates, r.stats.instSyntheses, r.stats.isDefEqFallbacks, r.stats.nodes)

#eval show Term.TermElabM Unit from do
  let c0 ← localCounters 0
  let c40 ← localCounters 40
  unless c0 == c40 do throwError "unrelated hypotheses change the counters: {c0} against {c40}"
  unless c0.1 > 0 do throwError "the hypothesis was not used: {c0}"

end
