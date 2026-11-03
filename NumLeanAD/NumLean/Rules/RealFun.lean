module

public import NumLeanAD.NumLean.Basic
public import NumLeanAD.NumLean.Rules.Scalar
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
meta import NumLeanAD.Tactic.DataSynth.Attr

/-!
# The derivative rules of the scalar functions `ROps.exp`, `ROps.log`, `ROps.sqrt`

A lawful real scalar `R` is `ℝ` through `toReal`, a ring isomorphism (`LawfulROps.toRealHom`,
`requiv`) that is an isometry for the norm of `rclikeOfOps R` (`norm_eq_abs_toReal`), and
every scalar function is the real one read through it (`LawfulROps.exp_eq_ofReal`, …). One
transport lemma, `hasDerivAt_ofReal_comp`, turns Mathlib's `HasDerivAt` of the real function into
the derivative at `R`, and each rule is that lemma with the function's real derivative. `exp` is a
`simple` rule; `log` and `sqrt` carry their domain, `f x ≠ 0`, as a side condition (discharged by
the caller or left to the engine's `sorry` fallback, as `HDiv.hDiv`'s).
-/

@[expose] public section

-- The proofs put `rclikeOfOps R` in scope with `letI`, as the statements do.
set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (ROps ToReal LawfulROps toReal)
open NumLean.LawfulROps (toReal_ofReal ofReal_toReal toReal_sub toReal_mul)

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]

/-! ### `toReal` is an isometric ring isomorphism -/

theorem norm_eq_abs_toReal (x : R) : letI := rclikeOfOps R; ‖x‖ = |toReal x| := by
  letI := rclikeOfOps R
  change toReal (NumLean.RNorm.rnorm x) = |toReal x|
  conv_lhs => rw [← ofReal_toReal x]
  rw [LawfulROps.rnorm_ofReal, Real.norm_eq_abs]

theorem dist_toReal (x y : R) : letI := rclikeOfOps R; dist (toReal x) (toReal y) = dist x y := by
  letI := rclikeOfOps R
  rw [Real.dist_eq, ← toReal_sub, ← norm_eq_abs_toReal (R := R), dist_eq_norm]

theorem continuous_toReal : letI := rclikeOfOps R; Continuous (toReal : R → ℝ) := by
  letI := rclikeOfOps R
  refine Metric.continuous_iff.2 fun b ε hε => ⟨ε, hε, fun a ha => ?_⟩
  rwa [dist_toReal]

theorem toReal_ofReal_mul (a : ℝ) (y : R) : toReal ((ToReal.ofReal a : R) * y) = a * toReal y := by
  rw [toReal_mul, toReal_ofReal]

/-- The transport: the derivative at `R` of a real function read through `toReal`. -/
theorem hasDerivAt_ofReal_comp {g : ℝ → ℝ} {g' : ℝ} (x : R) (hg : HasDerivAt g g' (toReal x)) :
    letI := rclikeOfOps R
    HasDerivAt (fun y : R => (ToReal.ofReal (g (toReal y)) : R)) (ToReal.ofReal g') x := by
  letI := rclikeOfOps R
  rw [hasDerivAt_iff_isLittleO] at hg ⊢
  have ht : Filter.Tendsto (toReal : R → ℝ) (nhds x) (nhds (toReal x)) :=
    continuous_toReal.continuousAt
  have h := (hg.comp_tendsto ht).norm_norm
  rw [← Asymptotics.isLittleO_norm_norm]
  refine h.congr (fun y => ?_) (fun y => ?_)
  · simp only [Function.comp, smul_eq_mul, Real.norm_eq_abs]
    rw [norm_eq_abs_toReal (R := R), toReal_sub, toReal_sub, toReal_ofReal, toReal_ofReal,
      toReal_mul, toReal_sub, toReal_ofReal]
  · simp only [Function.comp, Real.norm_eq_abs]
    rw [norm_eq_abs_toReal (R := R), toReal_sub]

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

/-! ### `exp` -/

theorem hasDerivAt_exp (x : R) :
    letI := rclikeOfOps R; HasDerivAt (fun y : R => ROps.exp y) (ROps.exp x) x := by
  letI := rclikeOfOps R
  have h := hasDerivAt_ofReal_comp (R := R) x (Real.hasDerivAt_exp (toReal x))
  simp only [← LawfulROps.exp_eq_ofReal] at h
  exact h

@[data_synth]
theorem ROps.exp.arg_x.HasFwdFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun x : R => ROps.exp x) (fun x dx => let y := ROps.exp x; (y, dx * y)) := by
  letI := rclikeOfOps R
  exact hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (ContinuousLinearMap.id R R).smulRight (ROps.exp x))
    (fun x => hasFDerivAt_of_hasDerivAt (hasDerivAt_exp x)) (fun x dx => rfl)

@[data_synth]
theorem ROps.exp.arg_x.HasRevFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R => ROps.exp x)
      (fun x => let y := ROps.exp x; (y, fun dy => dy * y)) := by
  letI := rclikeOfOps R
  exact ⟨fun x => rfl, fun x => (ContinuousLinearMap.id R R).smulRight (ROps.exp x),
    fun x => hasFDerivAt_of_hasDerivAt (hasDerivAt_exp x), fun x => hasAdjoint_mul_right _⟩

@[data_synth]
theorem ROps.exp.arg_x.HasRevFDerivUpdate_simple_rule :
    letI := rclikeOfOps R
    HasRevFDerivUpdate R (fun x : R => ROps.exp x)
      (fun x => let y := ROps.exp x; (y, fun dy dx => dx + dy * y)) := by
  letI := rclikeOfOps R
  exact ⟨fun x => rfl, fun x => (ContinuousLinearMap.id R R).smulRight (ROps.exp x),
    fun x => hasFDerivAt_of_hasDerivAt (hasDerivAt_exp x),
    fun x => (ContinuousLinearMap.id R R).smulRight (ROps.exp x),
    fun x => hasAdjoint_mul_right _, fun x dy dx => rfl⟩

end NumLeanAD
