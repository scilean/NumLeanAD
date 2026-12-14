/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Basic
public import NumLeanAD.Rules.NumLean.Scalar
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The derivative rules of the scalar functions `ROps.exp`, `ROps.log`, `ROps.sqrt`

A lawful real scalar `R` is `ℝ` through `toReal`, and every scalar function is the real one read
through it (`LawfulROps.exp_eq_ofReal`, …); `Scalar.hasDerivAt_of_toReal` (`Rules/Scalar.lean`)
transports Mathlib's `HasDerivAt` of the real function to `R`. `exp` is a `simple` rule; `log` and
`sqrt` are `fn` rules (`fun x => ROps.log (f x)`) with the domain `f x ≠ 0` as a side condition,
Mathlib's own hypothesis of `Real.hasDerivAt_log`/`Real.hasDerivAt_sqrt` (discharged by the caller;
an undischarged one fails the rule, as `HDiv.hDiv`'s). The pullback through a scalar function
of derivative `c` is `dy ↦ df (dy * c)`; at a real scalar `conj c = c`, so the rules write `dy * c`.
-/

@[expose] public section

-- The proofs put `rclikeOfOps R` in scope with `letI`, as the statements do.
set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint)

open NumLean (ROps ToReal LawfulROps)
open NumLean.ToReal (toReal)

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]

/-! ### Scalar facts -/

/-- `HasDerivAt` at `R` as the engine's `HasFDerivAt` with `smulRight`. -/
theorem hasFDerivAt_of_hasDerivAt {f : R → R} {f' : R} {x : R}
    (h : letI := rclikeOfOps R; HasDerivAt f f' x) :
    letI := rclikeOfOps R
    HasFDerivAt f ((ContinuousLinearMap.id R R).smulRight f') x := h

/-- The adjoint of `dx ↦ dx * c` on the scalar is `dy ↦ dy * c`. -/
theorem hasAdjoint_mul_right (c : R) :
    letI := rclikeOfOps R
    HasAdjoint R (fun dx : R => dx * c) (fun dy => dy * c) := by
  letI := rclikeOfOps R
  constructor
  intro dx dy
  simp only [RCLike.inner_apply, conj_eq_self]
  ring

theorem toReal_ne_zero {x : R} (hx : x ≠ 0) : toReal x ≠ 0 := fun h =>
  hx (LawfulROps.toReal_injective (h.trans (map_zero (LawfulROps.toRealHom (R := R))).symm))

theorem toReal_sqrt' (x : R) : toReal (ROps.sqrt x) = Real.sqrt (toReal x) :=
  LawfulROps.toReal_sqrt x

/-- `HasDerivAt ROps.sqrt (1 / (2 * √x)) x` for `x ≠ 0`. -/
theorem Scalar.hasDerivAt_sqrt (x : R) (hx : toReal x ≠ 0) :
    letI := rclikeOfOps R; HasDerivAt ROps.sqrt (1 / (2 * ROps.sqrt x)) x := by
  letI := rclikeOfOps R
  have h := Scalar.hasDerivAt_of_toReal LawfulROps.sqrt_eq_ofReal (Real.hasDerivAt_sqrt hx)
  convert h using 1
  apply LawfulROps.toReal_injective
  rw [LawfulROps.toReal_ofReal, LawfulROps.toReal_div, LawfulROps.toReal_mul, toReal_sqrt',
    LawfulROps.toReal_one_eq,
    show toReal (2 : R) = 2 from map_ofNat (LawfulROps.toRealHom (R := R)) 2]

/-! ### The rules through one scalar function: `fun x => h (f x)` with `h' (f x) = c x` -/

section Rules

variable {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
/-- The `HasRevFDeriv` rule of `fun x => h (f x)` from the derivative `c x` of `h` at `f x`:
`df (dy * c x)`. -/
theorem hasRevFDeriv_comp_scalar :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (h : R → R) (c : X → R) (f : X → R) {f'}
      (hf : HasRevFDeriv R f f') (hh : ∀ x, HasDerivAt h (c x) (f x)),
    HasRevFDeriv R (fun x => h (f x))
      (fun x => let' (y, df) := f' x; (h y, fun dy => df (dy * c x))) := by
  letI := rclikeOfOps R
  intro _ _ _ h c f f' hf hh
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  refine ⟨fun x => by simp only [hfv], fun x => c x • df x, fun x => ?_, fun x => ?_⟩
  · exact (hh x).comp_hasFDerivAt x (hfd x)
  · have hA := HasAdjoint.comp (hasAdjoint_mul_right (c x)) (hfa x)
    have e : (fun dx => df x dx * c x) = ⇑(c x • df x) := by
      funext dx
      simp only [smul_apply, smul_eq_mul, mul_comm]
    rw [e] at hA
    refine HasAdjoint.congr_adj _ _ _ hA ?_
    funext dy
    simp only

set_option linter.unusedVariables false in
/-- The `HasRevFDerivUpdate` rule of `fun x => h (f x)`. -/
theorem hasRevFDerivUpdate_comp_scalar :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (h : R → R) (c : X → R) (f : X → R) {f'}
      (hf : HasRevFDerivUpdate R f f') (hh : ∀ x, HasDerivAt h (c x) (f x)),
    HasRevFDerivUpdate R (fun x => h (f x))
      (fun x => let' (y, df) := f' x; (h y, fun dy dx => df (dy * c x) dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ h c f f' hf hh
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  refine ⟨fun x => by simp only [hfv], fun x => c x • df x, fun x => ?_,
    fun x => (df' x).comp ((ContinuousLinearMap.id R R).smulRight (c x)), fun x => ?_, ?_⟩
  · exact (hh x).comp_hasFDerivAt x (hfd x)
  · have hA := HasAdjoint.comp (hasAdjoint_mul_right (c x)) (hfa x)
    have e : (fun dx => df x dx * c x) = ⇑(c x • df x) := by
      funext dx
      simp only [smul_apply, smul_eq_mul, mul_comm]
    rw [e] at hA
    refine HasAdjoint.congr_adj _ _ _ hA ?_
    funext dy
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
  · intro x dy dx
    simp only [hfu, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]

set_option linter.unusedVariables false in
/-- The `HasFwdFDeriv` rule of `fun x => h (f x)`. -/
theorem hasFwdFDeriv_comp_scalar :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (h : R → R) (c : X → R) (f : X → R) {f'}
      (hf : HasFwdFDeriv R f f') (hh : ∀ x, HasDerivAt h (c x) (f x)),
    HasFwdFDeriv R (fun x => h (f x))
      (fun x dx => let' (y, dy) := f' x dx; (h y, dy * c x)) := by
  letI := rclikeOfOps R
  intro _ h c f f' hf hh
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  refine hasFwdFDeriv_from_hasFDerivAt (df := fun x => c x • df x)
    (fun x => (hh x).comp_hasFDerivAt x (hfd x)) (fun x dx => ?_)
  simp only [hfv, ← hfd', Function.comp, smul_apply, smul_eq_mul, mul_comm]

/-! ### `exp` (a `simple` rule) -/

@[data_synth]
theorem ROps.exp.arg_x.HasFwdFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun x : R => ROps.exp x) (fun x dx => let y := ROps.exp x; (y, dx * y)) := by
  letI := rclikeOfOps R
  exact hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (ContinuousLinearMap.id R R).smulRight (ROps.exp x))
    (fun x => hasFDerivAt_of_hasDerivAt (Scalar.hasDerivAt_exp x)) (fun x dx => rfl)

@[data_synth]
theorem ROps.exp.arg_x.HasRevFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R => ROps.exp x)
      (fun x => let y := ROps.exp x; (y, fun dy => dy * y)) := by
  letI := rclikeOfOps R
  exact ⟨fun x => rfl, fun x => (ContinuousLinearMap.id R R).smulRight (ROps.exp x),
    fun x => hasFDerivAt_of_hasDerivAt (Scalar.hasDerivAt_exp x), fun x => hasAdjoint_mul_right _⟩

@[data_synth]
theorem ROps.exp.arg_x.HasRevFDerivUpdate_simple_rule :
    letI := rclikeOfOps R
    HasRevFDerivUpdate R (fun x : R => ROps.exp x)
      (fun x => let y := ROps.exp x; (y, fun dy dx => dx + dy * y)) := by
  letI := rclikeOfOps R
  exact ⟨fun x => rfl, fun x => (ContinuousLinearMap.id R R).smulRight (ROps.exp x),
    fun x => hasFDerivAt_of_hasDerivAt (Scalar.hasDerivAt_exp x),
    fun x => (ContinuousLinearMap.id R R).smulRight (ROps.exp x),
    fun x => hasAdjoint_mul_right _, fun x dy dx => rfl⟩

/-! ### `log`: `fun x => ROps.log (f x)` with `f x ≠ 0` -/

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.log.arg_x.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → R) {f'} (hf : HasFwdFDeriv R f f') (hx : ∀ x, f x ≠ 0),
    HasFwdFDeriv R (fun x => ROps.log (f x))
      (fun x dx => let' (y, dy) := f' x dx; (ROps.log y, dy * y⁻¹)) := by
  letI := rclikeOfOps R
  intro _ f f' hf hx
  refine hasFwdFDeriv_from_hasFwdFDeriv
    (hasFwdFDeriv_comp_scalar ROps.log (fun x => (f x)⁻¹) f hf
      fun x => Scalar.hasDerivAt_log (f x) (toReal_ne_zero (hx x))) ?_
  funext x dx
  simp only [hf.1]

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.log.arg_x.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R) {f'} (hf : HasRevFDeriv R f f')
      (hx : ∀ x, f x ≠ 0),
    HasRevFDeriv R (fun x => ROps.log (f x))
      (fun x => let' (y, df) := f' x; (ROps.log y, fun dy => df (dy * y⁻¹))) := by
  letI := rclikeOfOps R
  intro _ _ _ f f' hf hx
  refine hasRevFDeriv_from_hasRevFDeriv
    (hasRevFDeriv_comp_scalar ROps.log (fun x => (f x)⁻¹) f hf
      fun x => Scalar.hasDerivAt_log (f x) (toReal_ne_zero (hx x))) ?_
  funext x
  simp only [hf.1]

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.log.arg_x.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R) {f'}
      (hf : HasRevFDerivUpdate R f f') (hx : ∀ x, f x ≠ 0),
    HasRevFDerivUpdate R (fun x => ROps.log (f x))
      (fun x => let' (y, df) := f' x; (ROps.log y, fun dy dx => df (dy * y⁻¹) dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ f f' hf hx
  refine hasRevFDerivUpdate_from_hasRevFDerivUpdate
    (hasRevFDerivUpdate_comp_scalar ROps.log (fun x => (f x)⁻¹) f hf
      fun x => Scalar.hasDerivAt_log (f x) (toReal_ne_zero (hx x))) ?_
  funext x
  simp only [hf.1]

/-! ### `sqrt`: `fun x => ROps.sqrt (f x)` with `f x ≠ 0` -/

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.sqrt.arg_x.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → R) {f'} (hf : HasFwdFDeriv R f f') (hx : ∀ x, f x ≠ 0),
    HasFwdFDeriv R (fun x => ROps.sqrt (f x))
      (fun x dx => let' (y, dy) := f' x dx; let s := ROps.sqrt y; (s, dy * (1 / (2 * s)))) := by
  letI := rclikeOfOps R
  intro _ f f' hf hx
  refine hasFwdFDeriv_from_hasFwdFDeriv
    (hasFwdFDeriv_comp_scalar ROps.sqrt (fun x => 1 / (2 * ROps.sqrt (f x))) f hf
      fun x => Scalar.hasDerivAt_sqrt (f x) (toReal_ne_zero (hx x))) ?_
  funext x dx
  simp only [hf.1]

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.sqrt.arg_x.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R) {f'} (hf : HasRevFDeriv R f f')
      (hx : ∀ x, f x ≠ 0),
    HasRevFDeriv R (fun x => ROps.sqrt (f x))
      (fun x => let' (y, df) := f' x; let s := ROps.sqrt y;
        (s, fun dy => df (dy * (1 / (2 * s))))) := by
  letI := rclikeOfOps R
  intro _ _ _ f f' hf hx
  refine hasRevFDeriv_from_hasRevFDeriv
    (hasRevFDeriv_comp_scalar ROps.sqrt (fun x => 1 / (2 * ROps.sqrt (f x))) f hf
      fun x => Scalar.hasDerivAt_sqrt (f x) (toReal_ne_zero (hx x))) ?_
  funext x
  simp only [hf.1]

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.sqrt.arg_x.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R) {f'}
      (hf : HasRevFDerivUpdate R f f') (hx : ∀ x, f x ≠ 0),
    HasRevFDerivUpdate R (fun x => ROps.sqrt (f x))
      (fun x => let' (y, df) := f' x; let s := ROps.sqrt y;
        (s, fun dy dx => df (dy * (1 / (2 * s))) dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ f f' hf hx
  refine hasRevFDerivUpdate_from_hasRevFDerivUpdate
    (hasRevFDerivUpdate_comp_scalar ROps.sqrt (fun x => 1 / (2 * ROps.sqrt (f x))) f hf
      fun x => Scalar.hasDerivAt_sqrt (f x) (toReal_ne_zero (hx x))) ?_
  funext x
  simp only [hf.1]

end Rules

end NumLeanAD
