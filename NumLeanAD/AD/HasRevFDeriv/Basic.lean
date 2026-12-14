/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import NumLeanAD.Mathlib.AdjointSpace.Adjoint
public import NumLeanAD.Meta.Notation.LetPrime
public import NumLeanAD.Analysis.IsContinuousLinearMap
public import NumLeanAD.Mathlib.Data.Fin.Foldl
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import NumLeanAD.Meta.Tactic.DataSynth.Rule
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# `HasRevFDeriv`, `HasRevFDerivUpdate`

The two reverse-mode relations, `revFDeriv` and `revFDerivUpdate`, and the conversions between
the relations and the functions.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint adjoint)

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [Inner K Z] [AdjointSpace K Z]

/-- `let y := v; f y` as an application: what the reverse engine matches a `let` under a binder as,
where a node has no let levels (`Fwd.lean`, `visit`), so that its two rules, `letIn_rule` and
`letIn_const_rule`, are ordinary rules. -/
@[inline] def letIn {α : Sort*} {β : Sort*} (v : α) (f : α → β) : β := f v

/-! `[AdjointSpace K X] [AdjointSpace K Y]` are arguments of the relations, `revFDeriv` and `revFDerivUpdate` although
only the inner products occur in them: they are the laws under which the adjoint is unique, every rule needs them, and
the engine takes the instances of a domain from the arguments of the goal (`domainInsts`, `Fwd.lean`). -/

variable (K)
@[data_synth out f' in f]
structure HasRevFDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
    (f : X → Y) (f' : X → Y×(Y→X)) where
  val : ∀ x, (f' x).1 = f x
  deriv : ∃ df : X → X →L[K] Y,
      (∀ x, HasFDerivAt f (df x) x)
      ∧
      (∀ x, HasAdjoint K (df x) (f' x).2)

@[data_synth out f' in f]
structure HasRevFDerivUpdate
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
    (f : X → Y) (f' : X → Y×(Y→X→X)) where
  val : ∀ x, (f' x).1 = f x
  deriv : ∃ df : X → X →L[K] Y,
    (∀ x, HasFDerivAt f (df x) x)
    ∧
    ∃ df' : X → Y →L[K] X,
      (∀ x, HasAdjoint K (df x) (df' x))
      ∧
      (∀ x dy dx, (f' x).2 dy dx = dx + df' x dy)
variable {K}

variable (K) in
/-- The value and the pullback: `revFDeriv K f x = (f x, (fderiv K f x)†)`. -/
noncomputable
def revFDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
    (f : X → Y) (x : X) : Y×(Y→X) := (f x, adjoint K (fun dx => fderiv K f x dx))

----------------------------------------------------------------------------------------------------
-- API for constructing and deconstructing HasRevFDeriv(Update)  -----------------------------------
----------------------------------------------------------------------------------------------------

theorem hasRevFDeriv_from_hasRevFDeriv {f : X → Y}
    {f'} (deriv : HasRevFDeriv K f f')
    {f''} (simp : f'' = f') :
    HasRevFDeriv K f f'' := by rw[simp]; exact deriv

theorem hasRevFDerivUpdate_from_hasRevFDerivUpdate {f : X → Y}
    {f'} (deriv : HasRevFDerivUpdate K f f')
    {f''} (simp : f'' = f') :
    HasRevFDerivUpdate K f f'' := by rw[simp]; exact deriv

theorem revFDeriv_from_hasRevFDeriv {f : X → Y} {f'}
    (hf : HasRevFDeriv K f f') : revFDeriv K f = f' := by
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  funext x
  rw [revFDeriv, (hfd x).fderiv]
  exact Prod.ext (hfv x).symm (hfa x).adjoint

variable (K) in
/-- The value and the accumulating pullback: `revFDerivUpdate K f x = (f x, fun dy dx => dx +
(fderiv K f x)† dy)`, the function `HasRevFDerivUpdate` characterizes; `revFDerivUpdate_simproc`
rewrites it to the engine's program, whose pullback accumulates into `dx` in place (E17). -/
noncomputable
def revFDerivUpdate
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
    (f : X → Y) (x : X) : Y×(Y→X→X) :=
  (f x, fun dy dx => dx + adjoint K (fun dx => fderiv K f x dx) dy)

theorem revFDerivUpdate_from_hasRevFDerivUpdate {f : X → Y} {f'}
    (hf : HasRevFDerivUpdate K f f') : revFDerivUpdate K f = f' := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  funext x
  rw [revFDerivUpdate, (hfd x).fderiv]
  refine Prod.ext (hfv x).symm ?_
  funext dy dx
  rw [hfu x dy dx, show adjoint K (fun dx => df x dx) = df' x from (hfa x).adjoint]

set_option linter.unusedVariables false in
@[data_synth]
theorem HasRevFDeriv.toHasRevFDerivUpdate {f : X → Y} {f' : X → Y×(Y→X)}
    (h : HasRevFDeriv K f f') :
    HasRevFDerivUpdate K f
      (fun x =>
        let' (y,df') := f' x
        (y, fun dy dx => dx + df' dy)) := by
  obtain ⟨hfv, df, hfd, hfa⟩ := h
  exact ⟨hfv, df, hfd, fun x => (hfa x).clm, fun x => hfa x, fun x dy dx => rfl⟩

set_option linter.unusedVariables false in
@[data_synth]
theorem HasRevFDerivUpdate.toHasRevFDeriv {f : X → Y} {f' : X → Y×(Y→X→X)}
    (h : HasRevFDerivUpdate K f f') :
    HasRevFDeriv K f
      (fun x =>
        let' (y,df') := f' x
        (y, fun dy => df' dy 0)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := h
  refine ⟨hfv, df, hfd, fun x => HasAdjoint.congr_adj _ _ _ (hfa x) ?_⟩
  funext dy
  simp only [hfu, zero_add]

end NumLeanAD
