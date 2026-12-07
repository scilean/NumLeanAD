/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import NumLeanAD.Meta.Notation.LetPrime
public import NumLeanAD.Analysis.IsContinuousLinearMap
public import NumLeanAD.Meta.Tactic.DataSynth.Rule
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# `HasFwdFDeriv`

The forward-mode relation, `fwdFDeriv`, and the conversions between them.
-/

@[expose] public section

namespace NumLeanAD

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z]

variable (K) in
@[data_synth out f' in f]
structure HasFwdFDeriv (f : X → Y) (f' : X → X → Y×Y) where
  val : ∀ x dx, (f' x dx).1 = f x
  deriv : ∃ df : X → X →L[K] Y,
      (∀ x, HasFDerivAt f (df x) x)
      ∧
      (∀ x dx, df x dx = (f' x dx).2)

----------------------------------------------------------------------------------------------------
-- API for constructing and deconstructing HasFwdFDeriv -----------------------------------
----------------------------------------------------------------------------------------------------

theorem hasFwdFDeriv_from_hasFDerivAt {f : X → Y}
    {df : X → X →L[K] Y} (deriv : ∀ x, HasFDerivAt (𝕜:=K) f (df x) x)
    {f' : X → X → Y×Y} (simp : ∀ x dx, f' x dx = (f x, df x dx)) :
    HasFwdFDeriv K f f' := by
  constructor
  case val =>
    simp[simp]
  case deriv =>
    apply Exists.intro df
    simp_all

theorem hasFwdFDeriv_from_hasFwdFDeriv {f : X → Y}
    {f'} (deriv : HasFwdFDeriv K f f')
    {f''} (simp : f'' = f') :
    HasFwdFDeriv K f f'' := by rw[simp]; exact deriv

variable (K) in
/-- The value and the directional derivative: `fwdFDeriv K f x dx = (f x, fderiv K f x dx)`. -/
noncomputable
def fwdFDeriv (f : X → Y) (x dx : X) : Y×Y := (f x, fderiv K f x dx)

theorem fwdFDeriv_from_hasFwdFDeriv {f : X → Y} {f'}
    (hf : HasFwdFDeriv K f f') : fwdFDeriv K f = f' := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  funext x dx
  rw [fwdFDeriv, (hfd x).fderiv, hfd', ← hfv x dx]

end NumLeanAD
