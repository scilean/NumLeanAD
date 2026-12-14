/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Scalar
public import NumLeanAD.Rules.NumLean.LogSumExp
public import NumLeanAD.Rules.NumLean.Norm
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Finset
public meta import Lean

/-!
# `scalar_ne_zero`: a side condition `f x ≠ 0` that holds by positivity

The `log`, `sqrt` and division rules leave `∀ x, f x ≠ 0` to the discharger; at a lawful real
scalar `R` the engine's default (`intros; first | assumption | norm_num`) proves only numerals.
`scalar_ne_zero` reads the scalar through `toReal` (`ne_zero_of_toReal_pos`), pushes `toReal`
through `+ − * / ^`, `exp`, `sqrt`, `sumExp`, `‖x‖₂²`, numerals and decimals, and closes `0 < …` with
Mathlib's `positivity`; so `1 + exp (−x) ≠ 0` and `sumExp y + 2 ≠ 0` are discharged, as in
`autodiff sigmoid in x (disch := scalar_ne_zero)` (`Benchmarks/NumLeanADGradBench/Lstm.lean`).

`‖x‖₂²` is that of a tensor or of a scalar; the squared norm of a `SmallTensor` vector or of a pair is not read.
-/

@[expose] public section

-- The proofs put `rclikeOfOps R` in scope with `letI`.
set_option linter.style.haveILetI false

namespace NumLeanAD.Scalar

open NumLean (ROps ToReal LawfulROps)
open NumLean.ToReal (toReal)

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]

/-- `x ≠ 0` when its real value is positive. -/
theorem ne_zero_of_toReal_pos {x : R} (h : 0 < toReal x) : x ≠ 0 := fun hx => by
  rw [hx, NumLean.LawfulRCOps.toReal_zero (K := R)] at h
  exact lt_irrefl _ h

/-! The transport lemmas restated with the file's instance binders: the class fields
(`LawfulRCOps.toReal_add`) carry their `ToReal` through the class and do not fire as `simp`
lemmas against a context's own `[ToReal R]`. -/

theorem toReal_add (x y : R) : toReal (x + y) = toReal x + toReal y :=
  NumLean.LawfulRCOps.toReal_add (K := R) x y

theorem toReal_neg (x : R) : toReal (-x) = -toReal x :=
  NumLean.LawfulRCOps.toReal_neg (K := R) x

theorem toReal_mul (x y : R) : toReal (x * y) = toReal x * toReal y := LawfulROps.toReal_mul x y

theorem toReal_sub (x y : R) : toReal (x - y) = toReal x - toReal y := LawfulROps.toReal_sub x y

theorem toReal_div (x y : R) : toReal (x / y) = toReal x / toReal y := LawfulROps.toReal_div x y

theorem toReal_pow (x : R) (n : ℕ) : toReal (x ^ n) = toReal x ^ n := LawfulROps.toReal_pow x n

theorem toReal_rnormSq (x : R) : toReal ‖x‖₂² = toReal x ^ 2 := by
  rw [rnormSq_eq_mul, toReal_mul, sq]

theorem toReal_one : toReal (1 : R) = 1 := LawfulROps.toReal_one_eq

theorem toReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    toReal (no_index (OfNat.ofNat n) : R) = OfNat.ofNat n := by
  letI := rclikeOfOps R
  exact map_ofNat (LawfulROps.toRealHom (R := R)) n

/-- A decimal is the real decimal, which `positivity` reads (NumLean's lemma gives `scientificValue`). -/
theorem toReal_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    toReal (OfScientific.ofScientific m s e : R) = (OfScientific.ofScientific m s e : ℝ) := by
  rw [NumLean.LawfulFieldOps.ofScientific_def]
  letI := rclikeOfOps R
  exact (map_nnratCast (LawfulROps.toRealHom (R := R)) _).trans (NNRat.cast_ofScientific ..)

theorem toReal_sqrt (x : R) : toReal (ROps.sqrt x) = √(toReal x) := LawfulROps.toReal_sqrt x

theorem toReal_natCast (n : ℕ) : toReal (n : R) = n := by
  letI := rclikeOfOps R
  exact map_natCast (LawfulROps.toRealHom (R := R)) n

end NumLeanAD.Scalar

/-- `‖x‖₂²` of a tensor is a sum of squares. Stated under the separate lawful classes: the discharger of `autodiff`
runs in a context without `LawfulRealModelOps R`. -/
theorem NumLeanAD.Tensor.toReal_rnormSq {R Rs : Type} [NumLean.RealModelOps R Rs] [NumLean.ToReal R]
    [NumLean.LawfulROps R] [NumLean.LawfulTensorRingOps Rs R] {I : Type} {nI : ℕ} [NumLean.IndexType I nI] [Fintype I]
    (x : NumLean.Tensor R I) :
    NumLean.ToReal.toReal ‖x‖₂² = ∑ i : I, NumLean.ToReal.toReal x[i] ^ 2 := by
  letI := rclikeOfOps R
  have e : ‖x‖₂² = ∑ i : I, x[i] * x[i] := (RNormInner.rnormSq_eq_inner x).trans (Tensor.inner_eq_sum x x)
  rw [e, toReal_sum]
  simp only [Scalar.toReal_mul, sq]

public meta section

/-- `scalar_ne_zero`: prove `f x ≠ 0` at a real scalar `R` by showing `0 < f x` with `positivity`.

The rules of `/`, `log` and `sqrt` leave goals like `∀ x, 1 + ROps.exp (-x) ≠ 0`. At a generic
scalar `R` (`[RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]`) Mathlib's `positivity` does
not apply directly; the tactic moves the goal to `ℝ` through `toReal` (exact for `+ - * / ^`, `exp`,
`sqrt`, numerals, decimals, `Tensor.sumExp` and the `‖x‖₂²` of a tensor or a scalar, not of a `SmallTensor` vector or a
pair) and runs `positivity` there. `@[autodiff]` always tries it, so such
side conditions need no `(disch := …)`. -/
macro "scalar_ne_zero" : tactic =>
  `(tactic| (intros
             refine NumLeanAD.Scalar.ne_zero_of_toReal_pos ?_
             simp only [NumLeanAD.Scalar.toReal_add, NumLeanAD.Scalar.toReal_neg,
               NumLeanAD.Scalar.toReal_mul, NumLeanAD.Scalar.toReal_sub,
               NumLeanAD.Scalar.toReal_div, NumLeanAD.Scalar.toReal_exp,
               NumLeanAD.Scalar.toReal_one, NumLeanAD.Scalar.toReal_ofNat,
               NumLeanAD.Scalar.toReal_natCast, NumLeanAD.Scalar.toReal_ofScientific,
               NumLeanAD.Scalar.toReal_pow, NumLeanAD.Scalar.toReal_sqrt,
               NumLeanAD.Scalar.toReal_rnormSq, NumLeanAD.Tensor.toReal_rnormSq,
               NumLeanAD.Tensor.toReal_sumExp]
             positivity))
