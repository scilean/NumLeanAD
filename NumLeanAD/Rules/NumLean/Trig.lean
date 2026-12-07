/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Basic
public import NumLeanAD.Rules.NumLean.Scalar
public import NumLeanAD.Rules.NumLean.RealFun
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The derivative rules of `ROps.sin`, `ROps.cos`, `ROps.tanh`

The three are total, so each is a `simple` rule in the shape of `ROps.exp`'s (`Rules/RealFun.lean`):
the derivative is transported from Mathlib's along `toReal` (`Scalar.hasDerivAt_of_toReal`,
`LawfulROps.sin_eq_ofReal`, …) and the pullback through a scalar function of derivative `c` is
`dy ↦ dy * c`. The derivatives are `ROps.cos x`, `-ROps.sin x` and `1 - t * t` with
`t := ROps.tanh x` (Mathlib has no `Real.hasDerivAt_tanh`; `Real.hasDerivAt_tanh'` below derives it
from the quotient `sinh / cosh` and `Real.cosh_pos`); every output is a program over `ROps`.
The GradBench primals `ba`, `ht` (`sin`, `cos`) and `lstm` (`tanh`) spell them `ROps.sin x`, ….
-/

@[expose] public section

-- The proofs put `rclikeOfOps R` in scope with `letI`, as the statements do.
set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (ROps ToReal LawfulROps)
open NumLean.ToReal (toReal)

/-! ### `Real.tanh` -/

/-- `tanh' = 1 - tanh²` (the quotient rule on `sinh / cosh` and `cosh² - sinh² = 1`). -/
theorem Real.hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  convert h using 1
  · funext y
    exact Real.tanh_eq_sinh_div_cosh y
  · rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hc)]
    ring

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]

/-! ### Scalar derivatives at `R` -/

theorem toReal_sin (y : R) : toReal (ROps.sin y) = Real.sin (toReal y) := by
  rw [LawfulROps.sin_eq_ofReal, LawfulROps.toReal_ofReal]

theorem toReal_tanh (y : R) : toReal (ROps.tanh y) = Real.tanh (toReal y) := by
  rw [LawfulROps.tanh_eq_ofReal, LawfulROps.toReal_ofReal]

/-- `HasDerivAt ROps.sin (ROps.cos x) x`. -/
theorem Scalar.hasDerivAt_sin (x : R) :
    letI := rclikeOfOps R; HasDerivAt ROps.sin (ROps.cos x) x := by
  letI := rclikeOfOps R
  rw [LawfulROps.cos_eq_ofReal x]
  exact Scalar.hasDerivAt_of_toReal LawfulROps.sin_eq_ofReal (Real.hasDerivAt_sin _)

/-- `HasDerivAt ROps.cos (-ROps.sin x) x`. -/
theorem Scalar.hasDerivAt_cos (x : R) :
    letI := rclikeOfOps R; HasDerivAt ROps.cos (-ROps.sin x) x := by
  letI := rclikeOfOps R
  have h := Scalar.hasDerivAt_of_toReal LawfulROps.cos_eq_ofReal (Real.hasDerivAt_cos (toReal x))
  convert h using 1
  apply LawfulROps.toReal_injective
  rw [LawfulROps.toReal_ofReal, ← toReal_sin]
  exact map_neg (LawfulROps.toRealHom (R := R)) _

/-- `HasDerivAt ROps.tanh (1 - tanh x * tanh x) x`. -/
theorem Scalar.hasDerivAt_tanh (x : R) :
    letI := rclikeOfOps R; HasDerivAt ROps.tanh (1 - ROps.tanh x * ROps.tanh x) x := by
  letI := rclikeOfOps R
  have h := Scalar.hasDerivAt_of_toReal LawfulROps.tanh_eq_ofReal (Real.hasDerivAt_tanh' (toReal x))
  convert h using 1
  apply LawfulROps.toReal_injective
  rw [LawfulROps.toReal_ofReal, LawfulROps.toReal_sub, LawfulROps.toReal_one_eq,
    LawfulROps.toReal_mul, toReal_tanh, sq]

/-! ### `sin` -/

@[data_synth]
theorem ROps.sin.arg_x.HasFwdFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun x : R => ROps.sin x) (fun x dx => (ROps.sin x, dx * ROps.cos x)) := by
  letI := rclikeOfOps R
  exact hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (ContinuousLinearMap.id R R).smulRight (ROps.cos x))
    (fun x => hasFDerivAt_of_hasDerivAt (Scalar.hasDerivAt_sin x)) (fun x dx => rfl)

@[data_synth]
theorem ROps.sin.arg_x.HasRevFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R => ROps.sin x)
      (fun x => (ROps.sin x, fun dy => dy * ROps.cos x)) := by
  letI := rclikeOfOps R
  exact ⟨fun x => rfl, fun x => (ContinuousLinearMap.id R R).smulRight (ROps.cos x),
    fun x => hasFDerivAt_of_hasDerivAt (Scalar.hasDerivAt_sin x), fun x => hasAdjoint_mul_right _⟩

@[data_synth]
theorem ROps.sin.arg_x.HasRevFDerivUpdate_simple_rule :
    letI := rclikeOfOps R
    HasRevFDerivUpdate R (fun x : R => ROps.sin x)
      (fun x => (ROps.sin x, fun dy dx => dx + dy * ROps.cos x)) := by
  letI := rclikeOfOps R
  exact ⟨fun x => rfl, fun x => (ContinuousLinearMap.id R R).smulRight (ROps.cos x),
    fun x => hasFDerivAt_of_hasDerivAt (Scalar.hasDerivAt_sin x),
    fun x => (ContinuousLinearMap.id R R).smulRight (ROps.cos x),
    fun x => hasAdjoint_mul_right _, fun x dy dx => rfl⟩

/-! ### `cos` -/

@[data_synth]
theorem ROps.cos.arg_x.HasFwdFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun x : R => ROps.cos x) (fun x dx => (ROps.cos x, dx * -ROps.sin x)) := by
  letI := rclikeOfOps R
  exact hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (ContinuousLinearMap.id R R).smulRight (-ROps.sin x))
    (fun x => hasFDerivAt_of_hasDerivAt (Scalar.hasDerivAt_cos x)) (fun x dx => rfl)

@[data_synth]
theorem ROps.cos.arg_x.HasRevFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R => ROps.cos x)
      (fun x => (ROps.cos x, fun dy => dy * -ROps.sin x)) := by
  letI := rclikeOfOps R
  exact ⟨fun x => rfl, fun x => (ContinuousLinearMap.id R R).smulRight (-ROps.sin x),
    fun x => hasFDerivAt_of_hasDerivAt (Scalar.hasDerivAt_cos x), fun x => hasAdjoint_mul_right _⟩

@[data_synth]
theorem ROps.cos.arg_x.HasRevFDerivUpdate_simple_rule :
    letI := rclikeOfOps R
    HasRevFDerivUpdate R (fun x : R => ROps.cos x)
      (fun x => (ROps.cos x, fun dy dx => dx + dy * -ROps.sin x)) := by
  letI := rclikeOfOps R
  exact ⟨fun x => rfl, fun x => (ContinuousLinearMap.id R R).smulRight (-ROps.sin x),
    fun x => hasFDerivAt_of_hasDerivAt (Scalar.hasDerivAt_cos x),
    fun x => (ContinuousLinearMap.id R R).smulRight (-ROps.sin x),
    fun x => hasAdjoint_mul_right _, fun x dy dx => rfl⟩

/-! ### `tanh` -/

@[data_synth]
theorem ROps.tanh.arg_x.HasFwdFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun x : R => ROps.tanh x)
      (fun x dx => let t := ROps.tanh x; (t, dx * (1 - t * t))) := by
  letI := rclikeOfOps R
  exact hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (ContinuousLinearMap.id R R).smulRight (1 - ROps.tanh x * ROps.tanh x))
    (fun x => hasFDerivAt_of_hasDerivAt (Scalar.hasDerivAt_tanh x)) (fun x dx => rfl)

@[data_synth]
theorem ROps.tanh.arg_x.HasRevFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R => ROps.tanh x)
      (fun x => let t := ROps.tanh x; (t, fun dy => dy * (1 - t * t))) := by
  letI := rclikeOfOps R
  exact ⟨fun x => rfl,
    fun x => (ContinuousLinearMap.id R R).smulRight (1 - ROps.tanh x * ROps.tanh x),
    fun x => hasFDerivAt_of_hasDerivAt (Scalar.hasDerivAt_tanh x), fun x => hasAdjoint_mul_right _⟩

@[data_synth]
theorem ROps.tanh.arg_x.HasRevFDerivUpdate_simple_rule :
    letI := rclikeOfOps R
    HasRevFDerivUpdate R (fun x : R => ROps.tanh x)
      (fun x => let t := ROps.tanh x; (t, fun dy dx => dx + dy * (1 - t * t))) := by
  letI := rclikeOfOps R
  exact ⟨fun x => rfl,
    fun x => (ContinuousLinearMap.id R R).smulRight (1 - ROps.tanh x * ROps.tanh x),
    fun x => hasFDerivAt_of_hasDerivAt (Scalar.hasDerivAt_tanh x),
    fun x => (ContinuousLinearMap.id R R).smulRight (1 - ROps.tanh x * ROps.tanh x),
    fun x => hasAdjoint_mul_right _, fun x dy dx => rfl⟩

end NumLeanAD
