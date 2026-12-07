/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Basic
public import NumLeanAD.Rules.NumLean.SimpAttr
meta import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Scalar normalization of a synthesized derivative

The engine's scalar rules (`HMul.hMul.arg_a0a1.*`, …) are stated over `[RCLike K]` and write
`conj y • dy` for the pullback through a product. At a NumLean real scalar `R` with
`letI := rclikeOfOps R`, `conj` is the identity (`LawfulROps.star_eq`) and `•` on `R` is `*`, and
neither `starRingEnd` nor `Mul.toSMul` has an operations-tier counterpart, so `assuming` could not
free the result of the lawful assumptions (`starRingEnd R` needs `CommSemiring R`). The `ops_simp`
set rewrites them away inside `rewrite_by`: `simp only [revFDeriv_simproc, ops_simp]`. It also
drops the `0 + dx` of the first update of an accumulator and the `x * 1`, `1 • v` of the seed
`dy = 1`.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (ROps ToReal LawfulROps)
open NumLean.ToReal (toReal)

-- The proofs put `rclikeOfOps R` in scope with `letI`, as the statements do.
set_option linter.style.haveILetI false

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]

/-- Conjugation is the identity on a NumLean real scalar. -/
@[ops_simp]
theorem conj_eq_self (c : R) : letI := rclikeOfOps R; (starRingEnd R) c = c :=
  LawfulROps.star_eq c

attribute [ops_simp] smul_eq_mul mul_one one_mul zero_add add_zero one_smul

-- `1 • x` on a tensor at the lawful tier: NumLean's law, whose `•` is the tensor's own (Mathlib's
-- `one_smul` is stated for a `MulAction`)
attribute [ops_simp] NumLean.LawfulModuleOps.one_smul

-- `0 + a`, `a + 0` at NumLean's own `+` and `0` (a zero from a NumLean-tier lemma such as
-- `Tensor.Lemmas.dot_zero_right`, which Mathlib's `zero_add` does not match under instance transparency)
attribute [data_synth_simp, ops_simp] NumLean.LawfulAddMonoidOps.zero_add
  NumLean.LawfulAddMonoidOps.add_zero

-- the double reversal of an index in a reversed loop's body (the tape rule of `for_all_fast`)
attribute [ops_simp] Fin.rev_rev

/-! ### Scalar derivatives at a lawful real scalar, transported along `toReal`

(From the linear rules branch; `hasDerivAt_of_toReal` is the transport every scalar rule of
`Rules/RealFun.lean` goes through.) -/

namespace Scalar

/-- `RCLike.re` of `rclikeOfOps R` is `toReal`. -/
theorem re_eq_toReal (y : R) : letI := rclikeOfOps R; RCLike.re y = toReal y :=
  LawfulROps.re_eq y

/-- `RCLike.ofReal` of `rclikeOfOps R` is `ToReal.ofReal`. -/
theorem ofReal_eq (r : ℝ) : letI := rclikeOfOps R; ((r : ℝ) : R) = ToReal.ofReal r :=
  LawfulROps.algebraMap_eq (ToReal.ofReal r)

/-- A real scalar is its real part. -/
theorem ofReal_re (y : R) : letI := rclikeOfOps R; ((RCLike.re y : ℝ) : R) = y := by
  letI := rclikeOfOps R
  have h := RCLike.re_add_im y
  have him : RCLike.im y = 0 := LawfulROps.im_eq_zero y
  rw [him, RCLike.ofReal_zero, zero_mul, add_zero] at h
  exact h

/-- The `R`-derivative of `f = ofReal ∘ g ∘ toReal` from the `ℝ`-derivative of `g`. -/
theorem hasDerivAt_of_toReal {f : R → R} {g : ℝ → ℝ}
    (hfg : ∀ y, f y = ToReal.ofReal (g (toReal y))) {g' : ℝ} {x : R}
    (hg : HasDerivAt g g' (toReal x)) :
    letI := rclikeOfOps R
    HasDerivAt f (ToReal.ofReal g') x := by
  letI := rclikeOfOps R
  have hf : f = fun y => ((g (RCLike.re y) : ℝ) : R) := by
    funext y
    rw [hfg, ofReal_eq, re_eq_toReal]
  rw [hasDerivAt_iff_hasFDerivAt, hf]
  have hre : HasFDerivAt (fun y : R => RCLike.re y) (RCLike.reCLM (K := R)) x :=
    RCLike.reCLM.hasFDerivAt
  have hg' : HasDerivAt g g' (RCLike.re x) := by rw [re_eq_toReal]; exact hg
  have h := (RCLike.ofRealCLM (K := R)).hasFDerivAt.comp x (hg'.comp_hasFDerivAt x hre)
  refine hasFDerivAt_of_restrictScalars (𝕜 := ℝ) h ?_
  ext y
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply, smul_apply,
    RCLike.reCLM_apply, RCLike.ofRealCLM_apply, smul_eq_mul, ofReal_eq,
    ContinuousLinearMap.toSpanSingleton_apply]
  have hm : (ToReal.ofReal (g' * toReal y) : R) = ToReal.ofReal g' * ToReal.ofReal (toReal y) :=
    map_mul (LawfulROps.ofRealHom (R := R)) _ _
  rw [re_eq_toReal, hm, LawfulROps.ofReal_toReal, mul_comm]

theorem toReal_exp (y : R) : toReal (ROps.exp y) = Real.exp (toReal y) := by
  rw [LawfulROps.exp_eq_ofReal, LawfulROps.toReal_ofReal]

theorem toReal_log (y : R) : toReal (ROps.log y) = Real.log (toReal y) := by
  rw [LawfulROps.log_eq_ofReal, LawfulROps.toReal_ofReal]

theorem hasDerivAt_exp (x : R) : letI := rclikeOfOps R; HasDerivAt ROps.exp (ROps.exp x) x := by
  letI := rclikeOfOps R
  rw [LawfulROps.exp_eq_ofReal x]
  exact hasDerivAt_of_toReal LawfulROps.exp_eq_ofReal (Real.hasDerivAt_exp _)

theorem hasDerivAt_log (x : R) (hx : toReal x ≠ 0) :
    letI := rclikeOfOps R; HasDerivAt ROps.log x⁻¹ x := by
  letI := rclikeOfOps R
  have h := hasDerivAt_of_toReal LawfulROps.log_eq_ofReal (Real.hasDerivAt_log hx)
  convert h using 1
  apply LawfulROps.toReal_injective
  rw [LawfulROps.toReal_ofReal]
  exact map_inv₀ (LawfulROps.toRealHom (R := R)) x

end Scalar


end NumLeanAD
