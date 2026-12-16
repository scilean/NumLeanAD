/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.MatVecMul
public import NumLeanAD.Rules.NumLean.Scalar
public import NumLeanAD.Rules.NumLean.GetElem
public import NumLean.Tensor.Operations
public import NumLean.Tensor.OperationsLemmas
public import NumLean.Kernel.SoftmaxLemmas
public import NumLean.Mathlib.Data.Fin.Foldl
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The derivative rules of `Tensor.sumExp` and `Tensor.logSumExp`

`x.sumExp = ∑ i, exp x[i]` (`sumExp_eq_sum`: the left fold is the sum) has the derivative
`dx ↦ ⟪exp x, dx⟫` with `exp x := Tensor.ofFn fun i => exp x[i]` (NumLean has no elementwise
`exp`). `x.logSumExp` is `m + log (∑ i, exp (x[i] - m))` with
`m = x.maxEntry`, which is not differentiable, but `logSumExp x = log (∑ i, exp x[i])`
(`logSumExp_eq_log_sum`, proved here from `LawfulROps`), one smooth function with the derivative
`dx ↦ ⟪softmax x, dx⟫` (`softmax_eq`: the max shift cancels in `softmax` too).

The scalar facts at a lawful real scalar `R` come from `Rules/Scalar.lean`: `ROps.exp` and
`ROps.log` are `ofReal ∘ Real.exp ∘ toReal` (`LawfulROps.exp_eq_ofReal`, `log_eq_ofReal`), and
`Scalar.hasDerivAt_of_toReal` transports a derivative along `toReal : R → ℝ` (`RCLike.re` of
`rclikeOfOps R`, an `ℝ`-linear isometry with inverse `ofReal`); `Scalar.hasDerivAt_exp` and
`Scalar.hasDerivAt_log` are the two instances used here, shared with the scalar rules of
`Rules/RealFun.lean`.

The rules are `fn` rules for `fun w => (f w).sumExp` and `fun w => (f w).logSumExp` with a
premise on `f`, at a generic lawful real scalar `R` and `letI := rclikeOfOps R`.
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint)

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType SmallTensorOps)
open NumLean.KernelLang (KernelOps)
open NumLean.ToReal (toReal)

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-! ### Gradients of scalar functions of a tensor, composed -/

namespace Tensor

variable {I : Type} {nI : ℕ} [IndexType I nI] {n : ℕ}

/-- `⟪y, ·⟫ = y.dot ·` as a continuous linear map, `innerSL R y`. -/
theorem innerSL_apply_dot (y v : Tensor R I) :
    letI := rclikeOfOps R; innerSL R y v = y.dot v := rfl

section Comp

variable {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
/-- The forward rule of `w ↦ F (f w)` for a scalar `F` with the gradient `grad`:
`HasFDerivAt F ⟪grad x, ·⟫ x`. -/
theorem hasFwdFDeriv_comp_grad {F : R^[n] → R} {grad : R^[n] → R^[n]} :
    letI := rclikeOfOps R
    ∀ (hF : ∀ x, HasFDerivAt F (innerSL R (grad x)) x)
      [NormedSpace R X] (f : X → R^[n]) {f'} (hf : HasFwdFDeriv R f f'),
    HasFwdFDeriv R (fun w => F (f w))
      (fun w dw =>
        let' (x, dx) := f' w dw
        (F x, (grad x).dot dx)) := by
  letI := rclikeOfOps R
  intro hF _ f f' hf
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun w => (innerSL R (grad (f w))).comp (df w))
  · intro w
    exact (hF (f w)).comp w (hfd w)
  · intro w dw
    simp only [hfv, ← hfd', ContinuousLinearMap.comp_apply, innerSL_apply_dot]

set_option linter.unusedVariables false in
/-- The reverse rule of `w ↦ F (f w)` for a scalar `F` with the gradient `grad`. -/
theorem hasRevFDeriv_comp_grad {F : R^[n] → R} {grad : R^[n] → R^[n]} :
    letI := rclikeOfOps R
    ∀ (hF : ∀ x, HasFDerivAt F (innerSL R (grad x)) x)
      [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R^[n]) {f'}
      (hf : HasRevFDeriv R f f'),
    HasRevFDeriv R (fun w => F (f w))
      (fun w =>
        let' (x, df) := f' w
        (F x, fun dr => df (dr • grad x))) := by
  letI := rclikeOfOps R
  intro hF _ _ _ f f' hf
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  refine ⟨fun w => ?_, fun w => (innerSL R (grad (f w))).comp (df w), fun w => ?_, fun w => ?_⟩
  · simp only [hfv]
  · exact (hF (f w)).comp w (hfd w)
  · have h := HasAdjoint.comp (Tensor.hasAdjoint_dot_right (grad (f w))) (hfa w)
    have e : (fun dw => ((innerSL R (grad (f w))).comp (df w)) dw) =
        fun dw => (grad (f w)).dot (df w dw) := by
      funext dw
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_dot]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dr
    simp only [hfv]

set_option linter.unusedVariables false in
/-- The reverse update rule of `w ↦ F (f w)` for a scalar `F` with the gradient `grad`. -/
theorem hasRevFDerivUpdate_comp_grad {F : R^[n] → R} {grad : R^[n] → R^[n]} :
    letI := rclikeOfOps R
    ∀ (hF : ∀ x, HasFDerivAt F (innerSL R (grad x)) x)
      [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R^[n]) {f'}
      (hf : HasRevFDerivUpdate R f f'),
    HasRevFDerivUpdate R (fun w => F (f w))
      (fun w =>
        let' (x, df) := f' w
        (F x, fun dr dw => df (dr • grad x) dw)) := by
  letI := rclikeOfOps R
  intro hF _ _ _ f f' hf
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  refine ⟨fun w => ?_, fun w => (innerSL R (grad (f w))).comp (df w), fun w => ?_,
    fun w => (df' w).comp ((ContinuousLinearMap.id R R).smulRight (grad (f w))),
    fun w => ?_, ?_⟩
  · simp only [hfv]
  · exact (hF (f w)).comp w (hfd w)
  · have h := HasAdjoint.comp (Tensor.hasAdjoint_dot_right (grad (f w))) (hfa w)
    have e : (fun dw => ((innerSL R (grad (f w))).comp (df w)) dw) =
        fun dw => (grad (f w)).dot (df w dw) := by
      funext dw
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_dot]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dr
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
  · intro w dr dw
    simp only [hfv, hfu, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]

end Comp

/-! ### `sumExp` -/

omit [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- The left fold `sumExp` is the sum. -/
theorem sumExp_eq_sum (x : R^[n]) :
    letI := rclikeOfOps R; x.sumExp = ∑ i : Fin n, ROps.exp x[i] := by
  letI := rclikeOfOps R
  exact Fin.foldl_add_eq_sum n fun i => ROps.exp x[i]

omit [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
theorem toReal_sum {ι : Type*} (s : Finset ι) (g : ι → R) :
    letI := rclikeOfOps R; toReal (∑ i ∈ s, g i) = ∑ i ∈ s, toReal (g i) := by
  letI := rclikeOfOps R
  exact map_sum (LawfulROps.toRealHom (R := R)) g s

omit [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
theorem toReal_sumExp (x : R^[n]) : toReal x.sumExp = ∑ i : Fin n, Real.exp (toReal x[i]) := by
  letI := rclikeOfOps R
  rw [sumExp_eq_sum, toReal_sum]
  simp only [Scalar.toReal_exp]

omit [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
theorem sumExp_pos (x : R^[n + 1]) : 0 < toReal x.sumExp := by
  rw [toReal_sumExp]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem hasFDerivAt_sum_exp (x : R^[n]) :
    letI := rclikeOfOps R
    HasFDerivAt (fun x : R^[n] => ∑ i : Fin n, ROps.exp x[i])
      (∑ i : Fin n, ROps.exp x[i] • getElemCLM (R := R) (Rs := Rs) i) x := by
  letI := rclikeOfOps R
  have h := HasFDerivAt.sum (u := Finset.univ) fun i _ =>
    (Scalar.hasDerivAt_exp x[i]).comp_hasFDerivAt x (hasFDerivAt_getElem (R := R) (Rs := Rs) i x)
  have e : (fun x : R^[n] => ∑ i : Fin n, ROps.exp x[i]) =
      ∑ i : Fin n, (ROps.exp ∘ fun x : R^[n] => x[i]) := by
    funext y
    simp only [Finset.sum_apply, Function.comp_apply]
  rw [e]
  exact h

theorem sum_exp_deriv_apply (x dx : R^[n]) :
    letI := rclikeOfOps R
    (∑ i : Fin n, ROps.exp x[i] • getElemCLM (R := R) (Rs := Rs) i) dx =
      (Tensor.ofFn fun i => ROps.exp x[i]).dot dx := by
  letI := rclikeOfOps R
  rw [← innerSL_apply_dot, innerSL_apply_apply, inner_eq_sum]
  simp only [sum_apply, smul_apply, getElemCLM_apply, NumLean.Tensor.Lemmas.getElem_ofFn,
    smul_eq_mul]

/-- `sumExp` has the gradient `exp x = ofFn fun i => exp x[i]`. -/
theorem hasFDerivAt_sumExp (x : R^[n]) :
    letI := rclikeOfOps R
    HasFDerivAt (fun x : R^[n] => x.sumExp) (innerSL R (Tensor.ofFn fun i => ROps.exp x[i])) x := by
  letI := rclikeOfOps R
  have e : (fun x : R^[n] => x.sumExp) = fun x => ∑ i : Fin n, ROps.exp x[i] := funext sumExp_eq_sum
  rw [e]
  refine (hasFDerivAt_sum_exp x).congr_fderiv ?_
  ext dx
  rw [sum_exp_deriv_apply, innerSL_apply_dot]

/-! ### `logSumExp` and `softmax` -/

variable {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [SmallTensorOps R Rt] [KernelOps R]

omit [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- The shifted sum `sumExpSub` (one `mapSum`) is the sum. -/
theorem sumExpSub_eq_sum (x : R^[n + 1]) (m : R) :
    letI := rclikeOfOps R; x.sumExpSub m = ∑ i : Fin (n + 1), ROps.exp (x[i] - m) := by
  letI := rclikeOfOps R
  rw [NumLean.Tensor.Lemmas.sumExpSub_eq_foldl]
  exact Fin.foldl_add_eq_sum (n + 1) fun i => ROps.exp (x[i] - m)

omit [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- The max shift cancels: `logSumExp x = log (sumExp x)`. -/
theorem logSumExp_eq_log_sumExp (x : R^[n + 1]) : x.logSumExp = ROps.log x.sumExp := by
  letI := rclikeOfOps R
  apply LawfulROps.toReal_injective
  have hpos : 0 < ∑ i : Fin (n + 1), Real.exp (toReal x[i]) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  show toReal (x.maxEntry + ROps.log (x.sumExpSub x.maxEntry)) = toReal (ROps.log x.sumExp)
  rw [NumLean.LawfulRCOps.toReal_add (K := R), Scalar.toReal_log, Scalar.toReal_log,
    sumExpSub_eq_sum, toReal_sum, toReal_sumExp]
  simp only [Scalar.toReal_exp, LawfulROps.toReal_sub, Real.exp_sub, div_eq_mul_inv,
    ← Finset.sum_mul]
  rw [Real.log_mul hpos.ne' (inv_ne_zero (Real.exp_pos _).ne'), Real.log_inv, Real.log_exp]
  ring

omit [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- The max shift cancels: `softmax x = ofFn fun i => exp x[i] / sumExp x`. -/
theorem softmax_eq (x : R^[n + 1]) :
    x.softmax = Tensor.ofFn fun i => ROps.exp x[i] / x.sumExp := by
  letI := rclikeOfOps R
  ext i
  rw [NumLean.Tensor.Lemmas.getElem_softmax, NumLean.Tensor.Lemmas.getElem_ofFn]
  apply LawfulROps.toReal_injective
  rw [LawfulROps.toReal_div, LawfulROps.toReal_div, Scalar.toReal_exp, Scalar.toReal_exp,
    sumExpSub_eq_sum, toReal_sum, toReal_sumExp, LawfulROps.toReal_sub]
  simp only [Scalar.toReal_exp, LawfulROps.toReal_sub, Real.exp_sub, div_eq_mul_inv,
    ← Finset.sum_mul]
  have hm := (Real.exp_pos (toReal x.maxEntry)).ne'
  have hS : (∑ i : Fin (n + 1), Real.exp (toReal x[i])) ≠ 0 :=
    (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  field_simp

/-- `logSumExp` has the gradient `softmax`. -/
theorem hasFDerivAt_logSumExp (x : R^[n + 1]) :
    letI := rclikeOfOps R
    HasFDerivAt (fun x : R^[n + 1] => x.logSumExp) (innerSL R x.softmax) x := by
  letI := rclikeOfOps R
  have e : (fun x : R^[n + 1] => x.logSumExp) =
      fun x => ROps.log (∑ i : Fin (n + 1), ROps.exp x[i]) :=
    funext fun x => by rw [logSumExp_eq_log_sumExp, sumExp_eq_sum]
  rw [e]
  have hS : toReal (∑ i : Fin (n + 1), ROps.exp x[i]) ≠ 0 := by
    rw [← sumExp_eq_sum]; exact (sumExp_pos x).ne'
  refine ((Scalar.hasDerivAt_log _ hS).comp_hasFDerivAt x (hasFDerivAt_sum_exp x)).congr_fderiv ?_
  ext dx
  rw [smul_apply, sum_exp_deriv_apply, innerSL_apply_dot, softmax_eq, sumExp_eq_sum]
  rw [← innerSL_apply_dot, innerSL_apply_apply, inner_eq_sum, ← innerSL_apply_dot,
    innerSL_apply_apply, inner_eq_sum]
  simp only [NumLean.Tensor.Lemmas.getElem_ofFn, smul_eq_mul, Finset.mul_sum, div_eq_inv_mul, mul_assoc]

end Tensor

/-! ### The rules -/

section Rules

variable {X : Type*} [NormedAddCommGroup X] {n : ℕ}

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.sumExp.arg_x.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → R^[n]) {f'} (hf : HasFwdFDeriv R f f'),
    HasFwdFDeriv R (fun w => (f w).sumExp)
      (fun w dw =>
        let' (x, dx) := f' w dw
        (x.sumExp, (Tensor.ofFn fun i => ROps.exp x[i]).dot dx)) :=
  Tensor.hasFwdFDeriv_comp_grad (R := R) (Rs := Rs) Tensor.hasFDerivAt_sumExp

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.sumExp.arg_x.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R^[n]) {f'}
      (hf : HasRevFDeriv R f f'),
    HasRevFDeriv R (fun w => (f w).sumExp)
      (fun w =>
        let' (x, df) := f' w
        (x.sumExp, fun dr => df (dr • Tensor.ofFn fun i => ROps.exp x[i]))) :=
  Tensor.hasRevFDeriv_comp_grad (R := R) (Rs := Rs) Tensor.hasFDerivAt_sumExp

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.sumExp.arg_x.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R^[n]) {f'}
      (hf : HasRevFDerivUpdate R f f'),
    HasRevFDerivUpdate R (fun w => (f w).sumExp)
      (fun w =>
        let' (x, df) := f' w
        (x.sumExp, fun dr dw => df (dr • Tensor.ofFn fun i => ROps.exp x[i]) dw)) :=
  Tensor.hasRevFDerivUpdate_comp_grad (R := R) (Rs := Rs) Tensor.hasFDerivAt_sumExp

variable {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [SmallTensorOps R Rt] [KernelOps R]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.logSumExp.arg_x.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → R^[n + 1]) {f'} (hf : HasFwdFDeriv R f f'),
    HasFwdFDeriv R (fun w => (f w).logSumExp)
      (fun w dw =>
        let' (x, dx) := f' w dw
        (x.logSumExp, x.softmax.dot dx)) :=
  Tensor.hasFwdFDeriv_comp_grad (R := R) (Rs := Rs) Tensor.hasFDerivAt_logSumExp

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.logSumExp.arg_x.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R^[n + 1]) {f'}
      (hf : HasRevFDeriv R f f'),
    HasRevFDeriv R (fun w => (f w).logSumExp)
      (fun w =>
        let' (x, df) := f' w
        (x.logSumExp, fun dr => df (dr • x.softmax))) :=
  Tensor.hasRevFDeriv_comp_grad (R := R) (Rs := Rs) Tensor.hasFDerivAt_logSumExp

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.logSumExp.arg_x.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R^[n + 1]) {f'}
      (hf : HasRevFDerivUpdate R f f'),
    HasRevFDerivUpdate R (fun w => (f w).logSumExp)
      (fun w =>
        let' (x, df) := f' w
        (x.logSumExp, fun dr dw => df (dr • x.softmax) dw)) :=
  Tensor.hasRevFDerivUpdate_comp_grad (R := R) (Rs := Rs) Tensor.hasFDerivAt_logSumExp

end Rules

end NumLeanAD
