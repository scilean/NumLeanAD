/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Dot
public import NumLeanAD.Rules.NumLean.RealFun
public import NumLeanAD.Rules.NumLean.VecFwd
public import NumLeanAD.Rules.NumLean.SmallTensor.Rules
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
meta import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr

/-!
# The derivative rules of the norms `‖x‖₂²` and `‖x‖₂`

`‖x‖₂²` is NumLean's `RNorm.rnormSq x` and `‖x‖₂` its `RNorm.rnorm x`. At a lawful real scalar `R`
they are `⟪x, x⟫` and `√⟪x, x⟫`, so

* `‖x‖₂²` is differentiable everywhere, with the derivative `dx ↦ 2 ⟪x, dx⟫` and its adjoint
  `dr ↦ (2 dr) • x`;
* `‖x‖₂` is differentiable where `x ≠ 0`, with the derivative `dx ↦ ⟪x, dx⟫ / ‖x‖₂` and its adjoint
  `dr ↦ (dr / ‖x‖₂) • x`. The condition is the side condition `∀ x, f x ≠ 0` of the rule, over the whole
  domain of `f`, as for `log`, `sqrt` and `/` (`Domain.lean`). Plain `‖x‖₂` and `‖x - b‖₂` never satisfy it, since they
  vanish at `0` and at `b`; use `ROps.sqrt (‖x‖₂² + ε)`, whose condition `∀ x, ‖x‖₂² + ε ≠ 0` holds for `ε > 0`.

In both the argument is used once: the pullback scales `x` once, where the rule of `x.dot x` scales it
twice and adds.

The reverse rules are stated for every space `Y` with `[RNormInner R Y]`, the statement that the norms of `Y`
are those of its inner product: tensors, `SmallTensor` vectors, the scalar `R` and products of these. The forward
rules have the inner product in their output, so they are stated per space (`dot` for tensors and `SmallTensor`
vectors, `*` for the scalar); the vectorized ones for tensors and the scalar.
-/

@[expose] public section

-- The proofs put `rclikeOfOps R` in scope with `letI`, as the statements do.
set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint RNorm )
open NumLean (Tensor SmallTensor SmallTensorOps ArrayType HasDefaultFlatRepr ROps RCOps ToReal LawfulROps
  TensorRingOps LawfulTensorRingOps IndexType)
open NumLean.Tensor (Rank Shape)
open NumLean.ToReal (toReal)
open scoped NumLean

/-! ### The inner product of an `AdjointSpace` over a real scalar is bilinear -/

/-- Over a scalar whose conjugation is the identity the inner product of an `AdjointSpace` is a bounded
bilinear map (`NumLean.AdjointSpace.isBoundedBilinearMap_inner` is the statement over `ℝ`). -/
theorem isBoundedBilinearMap_inner_of_conj {K : Type*} [RCLike K] (hK : ∀ c : K, (starRingEnd K) c = c)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y] :
    IsBoundedBilinearMap K (fun p : Y × Y => inner K p.1 p.2) where
  add_left := AdjointSpace.inner_add_left
  smul_left := fun c x y => by rw [AdjointSpace.inner_smul_left, hK, smul_eq_mul]
  add_right := AdjointSpace.inner_add_right
  smul_right := fun c x y => by rw [AdjointSpace.inner_smul_right, smul_eq_mul]
  bound := by
    open scoped NumLean.AdjointSpace in
    obtain ⟨c, d, hc, hd, h⟩ := AdjointSpace.inner_top_equiv_norm (𝕜 := K) (E := Y)
    have hn : ∀ x : Y, NumLean.norm₂ K x ≤ √d * ‖x‖ := by
      intro x
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt hd.le, NumLean.norm₂_sq_eq_re_inner (𝕜 := K)]
      simpa using (h x).2
    refine ⟨d, hd, fun x y => ?_⟩
    calc ‖(inner K x y : K)‖ ≤ NumLean.norm₂ K x * NumLean.norm₂ K y :=
          norm_inner_le_norm (𝕜 := K) (E := WithLp 2 Y) (WithLp.toLp 2 x) (WithLp.toLp 2 y)
      _ ≤ (√d * ‖x‖) * (√d * ‖y‖) :=
        mul_le_mul (hn x) (hn y) (Real.sqrt_nonneg _) (by positivity)
      _ = d * ‖x‖ * ‖y‖ := by
        rw [show (√d * ‖x‖) * (√d * ‖y‖) = (√d * √d) * ‖x‖ * ‖y‖ by ring, Real.mul_self_sqrt hd.le]

/-! ### The norms of the inner product -/

/-- The computable norms of `Y` are those of its inner product, at a real scalar `R`: `‖y‖₂² = ⟪y, y⟫` and
`‖y‖₂ = √‖y‖₂²`. (`NumLean.LawfulRNormInner` says it of norms with values in `ℝ`.) -/
class RNormInner (R : Type*) (Y : Type*) [ROps R] [RNorm Y R] [Inner R Y] : Prop where
  rnormSq_eq_inner : ∀ y : Y, ‖y‖₂² = inner R y y
  rnorm_eq_sqrt : ∀ y : Y, ‖y‖₂ = ROps.sqrt ‖y‖₂²

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {I : Type} {nI : ℕ} [IndexType I nI]

/-- The norms of a tensor. -/
instance instRNormInnerTensor : RNormInner R (Tensor R I) where
  rnormSq_eq_inner _ := LawfulROps.toReal_injective (LawfulROps.re_eq _)
  rnorm_eq_sqrt _ := rfl

/-- The norms of a `SmallTensor` vector. -/
instance instRNormInnerSmallTensor {R : Type} [ROps R] {Ss : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Ss] {n : ℕ} : RNormInner R (SmallTensor R h(n)) where
  rnormSq_eq_inner _ := rfl
  rnorm_eq_sqrt _ := rfl

/-- `‖x‖₂²` of a scalar is its square. -/
theorem Scalar.rnormSq_eq_mul (x : R) : ‖x‖₂² = x * x := by
  apply LawfulROps.toReal_injective
  rw [NumLean.LawfulRCOps.rnormSq_eq_def, LawfulROps.re_eq, LawfulROps.im_eq_zero, LawfulROps.toReal_mul]
  ring

/-- The inner product of the scalar with itself. -/
theorem Scalar.inner_eq_mul (x y : R) : letI := rclikeOfOps R; inner R x y = x * y := by
  letI := rclikeOfOps R
  rw [RCLike.inner_apply, conj_eq_self, mul_comm]

/-- The norms of the scalar. -/
instance instRNormInnerScalar : letI := rclikeOfOps R; RNormInner R R := by
  letI := rclikeOfOps R
  refine ⟨fun x => by rw [Scalar.rnormSq_eq_mul, Scalar.inner_eq_mul], fun x => ?_⟩
  apply LawfulROps.toReal_injective
  rw [LawfulROps.toReal_sqrt, Scalar.rnormSq_eq_mul, LawfulROps.toReal_mul, Real.sqrt_mul_self_eq_abs]
  conv_lhs => rw [← LawfulROps.ofReal_toReal x]
  exact LawfulROps.rnorm_ofReal _

/-- The norms of a product. -/
instance instRNormInnerProd {R : Type} [ROps R] {A B : Type} [RNorm A R] [RNorm B R] [Inner R A] [Inner R B]
    [RNormInner R A] [RNormInner R B] : RNormInner R (A × B) where
  rnormSq_eq_inner y := by
    rw [NumLean.rnormSq_prod_def, RNormInner.rnormSq_eq_inner, RNormInner.rnormSq_eq_inner]
    rfl
  rnorm_eq_sqrt _ := rfl

/-! ### The derivatives of the norms -/

section Generic

variable {Y : Type*} [NormedAddCommGroup Y] [RNorm Y R]

/-- The derivative of `‖·‖₂²` at `y` is `2 ⟪y, ·⟫`. -/
theorem exists_hasFDerivAt_rnormSq :
    letI := rclikeOfOps R
    ∀ [NormedSpace R Y] [Inner R Y] [AdjointSpace R Y] [RNormInner R Y] (y : Y),
      ∃ L : Y →L[R] R, HasFDerivAt (fun y : Y => ‖y‖₂²) L y ∧ ∀ dy, L dy = 2 * inner R y dy := by
  letI := rclikeOfOps R
  intro _ _ _ _ y
  have hB := isBoundedBilinearMap_inner_of_conj (K := R) (Y := Y) conj_eq_self
  refine ⟨(hB.deriv (y, y)).comp ((ContinuousLinearMap.id R Y).prod (ContinuousLinearMap.id R Y)), ?_, ?_⟩
  · simp only [RNormInner.rnormSq_eq_inner (R := R)]
    exact (hB.hasFDerivAt (y, y)).comp (f := fun y : Y => (y, y)) y
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_id y))
  · intro dy
    rw [ContinuousLinearMap.comp_apply, hB.deriv_apply]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
    rw [← AdjointSpace.inner_conj_symm dy y, conj_eq_self, two_mul]

/-- The derivative of `‖·‖₂` at `y ≠ 0` is `⟪y, ·⟫ / ‖y‖₂`. -/
theorem exists_hasFDerivAt_rnorm :
    letI := rclikeOfOps R
    ∀ [NormedSpace R Y] [Inner R Y] [AdjointSpace R Y] [RNormInner R Y] (y : Y), y ≠ 0 →
      ∃ L : Y →L[R] R, HasFDerivAt (fun y : Y => ‖y‖₂) L y ∧ ∀ dy, L dy = inner R y dy / ‖y‖₂ := by
  letI := rclikeOfOps R
  intro _ _ _ _ y hy
  obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_rnormSq (R := R) y
  have h0 : ‖y‖₂² ≠ (0 : R) := fun h => hy <|
    AdjointSpace.inner_self_eq_zero.1 ((RNormInner.rnormSq_eq_inner y).symm.trans h)
  refine ⟨(1 / (2 * ROps.sqrt ‖y‖₂²) : R) • L, ?_, fun dy => ?_⟩
  · simp only [RNormInner.rnorm_eq_sqrt (R := R)]
    exact (Scalar.hasDerivAt_sqrt _ (toReal_ne_zero h0)).comp_hasFDerivAt y hL
  · rw [smul_apply, hL', RNormInner.rnorm_eq_sqrt (R := R), smul_eq_mul]
    have h2 : (2 : R) ≠ 0 := two_ne_zero
    rw [← mul_assoc, one_div_mul_eq_div, mul_comm 2, div_mul_cancel_right₀ h2, inv_mul_eq_div]

omit [RNorm Y R] in
/-- The adjoint of `dy ↦ c ⟪y, dy⟫` is `dr ↦ (c dr) • y`. -/
theorem hasAdjoint_mul_inner (c : R) (y : Y) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R Y] [Inner R Y] [AdjointSpace R Y],
      HasAdjoint R (fun dy : Y => c * inner R y dy) (fun dr => (c * dr) • y) := by
  letI := rclikeOfOps R
  intro _ _ _
  constructor
  intro dy dr
  rw [AdjointSpace.inner_smul_left, conj_eq_self, RCLike.inner_apply, conj_eq_self]
  ring

/-! ### The rules of `h (f x)` for a function `h` with the gradient `c x • f x` at `f x` -/

variable {X : Type*} [NormedAddCommGroup X]

omit [RNorm Y R] in
set_option linter.unusedVariables false in
theorem hasRevFDeriv_comp_radial (h : Y → R) (c : X → R) (f : X → Y) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R Y] [Inner R Y] [AdjointSpace R Y] [NormedSpace R X] [Inner R X] [AdjointSpace R X] {f'}
      (hf : HasRevFDeriv R f f')
      (hh : ∀ x, ∃ L : Y →L[R] R, HasFDerivAt h L (f x) ∧ ∀ dy, L dy = c x * inner R (f x) dy),
    HasRevFDeriv R (fun x => h (f x))
      (fun x => let' (y, df) := f' x; (h y, fun dr => df ((c x * dr) • y))) := by
  letI := rclikeOfOps R
  intro _ _ _ _ _ _ f' hf hh
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  choose L hL hL' using hh
  refine ⟨fun x => by simp only [hfv], fun x => (L x).comp (df x),
    fun x => (hL x).comp x (hfd x), fun x => ?_⟩
  have hA := HasAdjoint.comp (hasAdjoint_mul_inner (c x) (f x)) (hfa x)
  have e : (fun dx => c x * inner R (f x) (df x dx)) = ⇑((L x).comp (df x)) := by
    funext dx
    rw [ContinuousLinearMap.comp_apply, hL']
  rw [e] at hA
  refine HasAdjoint.congr_adj _ _ _ hA ?_
  funext dr
  simp only [hfv]

omit [RNorm Y R] in
set_option linter.unusedVariables false in
theorem hasRevFDerivUpdate_comp_radial (h : Y → R) (c : X → R) (f : X → Y) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R Y] [Inner R Y] [AdjointSpace R Y] [NormedSpace R X] [Inner R X] [AdjointSpace R X] {f'}
      (hf : HasRevFDerivUpdate R f f')
      (hh : ∀ x, ∃ L : Y →L[R] R, HasFDerivAt h L (f x) ∧ ∀ dy, L dy = c x * inner R (f x) dy),
    HasRevFDerivUpdate R (fun x => h (f x))
      (fun x => let' (y, df) := f' x; (h y, fun dr dx => df ((c x * dr) • y) dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ _ _ _ f' hf hh
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  choose L hL hL' using hh
  refine ⟨fun x => by simp only [hfv], fun x => (L x).comp (df x), fun x => (hL x).comp x (hfd x),
    fun x => (df' x).comp ((c x • ContinuousLinearMap.id R R).smulRight (f x)), fun x => ?_, ?_⟩
  · have hA := HasAdjoint.comp (hasAdjoint_mul_inner (c x) (f x)) (hfa x)
    have e : (fun dx => c x * inner R (f x) (df x dx)) = ⇑((L x).comp (df x)) := by
      funext dx
      rw [ContinuousLinearMap.comp_apply, hL']
    rw [e] at hA
    refine HasAdjoint.congr_adj _ _ _ hA ?_
    funext dr
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
  · intro x dr dx
    simp only [hfv, hfu, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]

omit [RNorm Y R] in
set_option linter.unusedVariables false in
theorem hasFwdFDeriv_comp_radial (h : Y → R) (c : X → R) (f : X → Y) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R Y] [Inner R Y] [AdjointSpace R Y] [NormedSpace R X] {f'} (hf : HasFwdFDeriv R f f')
      (hh : ∀ x, ∃ L : Y →L[R] R, HasFDerivAt h L (f x) ∧ ∀ dy, L dy = c x * inner R (f x) dy),
    HasFwdFDeriv R (fun x => h (f x))
      (fun x dx => let' (y, dy) := f' x dx; (h y, c x * inner R y dy)) := by
  letI := rclikeOfOps R
  intro _ _ _ _ f' hf hh
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  choose L hL hL' using hh
  refine hasFwdFDeriv_from_hasFDerivAt (df := fun x => (L x).comp (df x))
    (fun x => (hL x).comp x (hfd x)) (fun x dx => ?_)
  simp only [hfv, ← hfd', ContinuousLinearMap.comp_apply, hL', Function.comp_apply]

/-! ### `‖f x‖₂²`, reverse mode -/

set_option linter.unusedVariables false in
/-- The pullback of `‖f x‖₂²`: `dr ↦ df ((2 dr) • y)`, the argument scaled once. -/
@[data_synth]
theorem RNorm.rnormSq.arg_x.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R Y] [Inner R Y] [AdjointSpace R Y] [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      [RNormInner R Y] (f : X → Y) {f'} (hf : HasRevFDeriv R f f'),
    HasRevFDeriv R (fun x => ‖f x‖₂²)
      (fun x => let' (y, df) := f' x; (‖y‖₂², fun dr => df ((2 * dr) • y))) := by
  letI := rclikeOfOps R
  intro _ _ _ _ _ _ _ f f' hf
  exact hasRevFDeriv_comp_radial _ (fun _ => 2) f hf fun x => exists_hasFDerivAt_rnormSq (f x)

set_option linter.unusedVariables false in
@[data_synth]
theorem RNorm.rnormSq.arg_x.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R Y] [Inner R Y] [AdjointSpace R Y] [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      [RNormInner R Y] (f : X → Y) {f'} (hf : HasRevFDerivUpdate R f f'),
    HasRevFDerivUpdate R (fun x => ‖f x‖₂²)
      (fun x => let' (y, df) := f' x; (‖y‖₂², fun dr dx => df ((2 * dr) • y) dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ _ _ _ _ f f' hf
  exact hasRevFDerivUpdate_comp_radial _ (fun _ => 2) f hf fun x => exists_hasFDerivAt_rnormSq (f x)

/-! ### `‖f x‖₂` with `f x ≠ 0`, reverse mode -/

/-- The derivative of `‖·‖₂` in the form of the rules: `c = ‖y‖₂⁻¹`. -/
theorem exists_hasFDerivAt_rnorm' :
    letI := rclikeOfOps R
    ∀ [NormedSpace R Y] [Inner R Y] [AdjointSpace R Y] [RNormInner R Y] (y : Y), y ≠ 0 →
      ∃ L : Y →L[R] R, HasFDerivAt (fun y : Y => ‖y‖₂) L y ∧ ∀ dy, L dy = ‖y‖₂⁻¹ * inner R y dy := by
  letI := rclikeOfOps R
  intro _ _ _ _ y hy
  obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_rnorm (R := R) y hy
  exact ⟨L, hL, fun dy => by rw [hL', div_eq_inv_mul]⟩

set_option linter.unusedVariables false in
/-- The pullback of `‖f x‖₂`: `dr ↦ df ((dr / ‖y‖₂) • y)`. -/
@[data_synth]
theorem RNorm.rnorm.arg_x.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R Y] [Inner R Y] [AdjointSpace R Y] [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      [RNormInner R Y] (f : X → Y) {f'} (hf : HasRevFDeriv R f f') (hx : ∀ x, f x ≠ 0),
    HasRevFDeriv R (fun x => ‖f x‖₂)
      (fun x => let' (y, df) := f' x; let s := ‖y‖₂; (s, fun dr => df ((dr / s) • y))) := by
  letI := rclikeOfOps R
  intro _ _ _ _ _ _ _ f f' hf hx
  refine hasRevFDeriv_from_hasRevFDeriv (hasRevFDeriv_comp_radial _ (fun x => ‖f x‖₂⁻¹) f hf
    fun x => exists_hasFDerivAt_rnorm' (f x) (hx x)) ?_
  funext x
  simp only [hf.1, div_eq_inv_mul]

set_option linter.unusedVariables false in
@[data_synth]
theorem RNorm.rnorm.arg_x.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R Y] [Inner R Y] [AdjointSpace R Y] [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      [RNormInner R Y] (f : X → Y) {f'} (hf : HasRevFDerivUpdate R f f') (hx : ∀ x, f x ≠ 0),
    HasRevFDerivUpdate R (fun x => ‖f x‖₂)
      (fun x => let' (y, df) := f' x; let s := ‖y‖₂; (s, fun dr dx => df ((dr / s) • y) dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ _ _ _ _ f f' hf hx
  refine hasRevFDerivUpdate_from_hasRevFDerivUpdate (hasRevFDerivUpdate_comp_radial _ (fun x => ‖f x‖₂⁻¹) f hf
    fun x => exists_hasFDerivAt_rnorm' (f x) (hx x)) ?_
  funext x
  simp only [hf.1, div_eq_inv_mul]

end Generic

/-! ### Forward mode: tensors, `SmallTensor` vectors, the scalar -/

section Fwd

variable {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.rnormSq.arg_x.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → Tensor R I) {f'} (hf : HasFwdFDeriv R f f'),
    HasFwdFDeriv R (fun x => ‖f x‖₂²)
      (fun x dx => let' (y, dy) := f' x dx; (‖y‖₂², 2 * y.dot dy)) := by
  letI := rclikeOfOps R
  intro _ f f' hf
  exact hasFwdFDeriv_comp_radial _ (fun _ => 2) f hf fun x => exists_hasFDerivAt_rnormSq (f x)

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.rnorm.arg_x.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → Tensor R I) {f'} (hf : HasFwdFDeriv R f f') (hx : ∀ x, f x ≠ 0),
    HasFwdFDeriv R (fun x => ‖f x‖₂)
      (fun x dx => let' (y, dy) := f' x dx; let s := ‖y‖₂; (s, y.dot dy / s)) := by
  letI := rclikeOfOps R
  intro _ f f' hf hx
  refine hasFwdFDeriv_from_hasFwdFDeriv (hasFwdFDeriv_comp_radial _ (fun x => ‖f x‖₂⁻¹) f hf
    fun x => exists_hasFDerivAt_rnorm' (f x) (hx x)) ?_
  funext x dx
  simp only [hf.1, div_eq_inv_mul]
  rfl

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.rnormSq.arg_x.HasFwdFDeriv_rule {R : Type} [ROps R] [ToReal R] [LawfulROps R]
    {Ss : {r : Rank} → Shape r → Type} [SmallTensorOps R Ss] {n : ℕ} :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → SmallTensor R h(n)) {f'} (hf : HasFwdFDeriv R f f'),
    HasFwdFDeriv R (fun x => ‖f x‖₂²)
      (fun x dx => let' (y, dy) := f' x dx; (‖y‖₂², 2 * y.dot dy)) := by
  letI := rclikeOfOps R
  intro _ f f' hf
  exact hasFwdFDeriv_comp_radial _ (fun _ => 2) f hf fun x => exists_hasFDerivAt_rnormSq (f x)

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.rnorm.arg_x.HasFwdFDeriv_rule {R : Type} [ROps R] [ToReal R] [LawfulROps R]
    {Ss : {r : Rank} → Shape r → Type} [SmallTensorOps R Ss] {n : ℕ} :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → SmallTensor R h(n)) {f'} (hf : HasFwdFDeriv R f f') (hx : ∀ x, f x ≠ 0),
    HasFwdFDeriv R (fun x => ‖f x‖₂)
      (fun x dx => let' (y, dy) := f' x dx; let s := ‖y‖₂; (s, y.dot dy / s)) := by
  letI := rclikeOfOps R
  intro _ f f' hf hx
  refine hasFwdFDeriv_from_hasFwdFDeriv (hasFwdFDeriv_comp_radial _ (fun x => ‖f x‖₂⁻¹) f hf
    fun x => exists_hasFDerivAt_rnorm' (f x) (hx x)) ?_
  funext x dx
  simp only [hf.1, div_eq_inv_mul]
  rfl

set_option linter.unusedVariables false in
@[data_synth]
theorem Scalar.rnormSq.arg_x.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → R) {f'} (hf : HasFwdFDeriv R f f'),
    HasFwdFDeriv R (fun x => ‖f x‖₂²)
      (fun x dx => let' (y, dy) := f' x dx; (‖y‖₂², 2 * (y * dy))) := by
  letI := rclikeOfOps R
  intro _ f f' hf
  refine hasFwdFDeriv_from_hasFwdFDeriv
    (hasFwdFDeriv_comp_radial _ (fun _ => 2) f hf fun x => exists_hasFDerivAt_rnormSq (f x)) ?_
  funext x dx
  simp only [Scalar.inner_eq_mul]

set_option linter.unusedVariables false in
@[data_synth]
theorem Scalar.rnorm.arg_x.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → R) {f'} (hf : HasFwdFDeriv R f f') (hx : ∀ x, f x ≠ 0),
    HasFwdFDeriv R (fun x => ‖f x‖₂)
      (fun x dx => let' (y, dy) := f' x dx; let s := ‖y‖₂; (s, y * dy / s)) := by
  letI := rclikeOfOps R
  intro _ f f' hf hx
  refine hasFwdFDeriv_from_hasFwdFDeriv (hasFwdFDeriv_comp_radial _ (fun x => ‖f x‖₂⁻¹) f hf
    fun x => exists_hasFDerivAt_rnorm' (f x) (hx x)) ?_
  funext x dx
  simp only [hf.1, Scalar.inner_eq_mul, div_eq_inv_mul]

end Fwd

/-! ### Vectorized forward mode: tensors and the scalar -/

section VecFwd

variable {M : Type} {nM : ℕ} [IndexType M nM] {X : Type*} [NormedAddCommGroup X]

/-- The columns of `c • (y *ᵥ dY)` are `c ⟪y, dY_m⟫`. -/
theorem col_smul_vecMatMul (c : R) (y : Tensor R I) (dY : Tensor R (I × M)) (m : M) :
    letI := rclikeOfOps R
    VecTangent.col R (c • (y *ᵥ dY : Tensor R M)) m = c * y.dot (VecTangent.col R dY m) := by
  letI := rclikeOfOps R
  let := IndexType.fintype I
  have e (u v : Tensor R I) : u.dot v = ∑ i : I, u[i] * v[i] := Tensor.inner_eq_sum u v
  rw [e]
  simp only [col_scalar, col_tensor, NumLean.Tensor.Lemmas.getElem_smul,
    NumLean.Tensor.Lemmas.getElem_vecMatMul, NumLean.Tensor.Lemmas.getElem_ofFn, smul_eq_mul]

set_option linter.unusedVariables false in
/-- `‖f x‖₂²`: the batch `2 • (y *ᵥ dY)`. -/
@[data_synth]
theorem Tensor.rnormSq.arg_x.HasVecFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI] [VecTangent R M X XI] (f : X → Tensor R I)
      {f' : X → XI → Tensor R I × Tensor R (I × M)} (hf : HasVecFwdFDeriv R M f f'),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R M) (fun x => ‖f x‖₂²)
      (fun x dX => let' (y, dY) := f' x dX; (‖y‖₂², (2 : R) • (y *ᵥ dY : Tensor R M))) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ f f' hf
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  choose L hL hL' using fun x => exists_hasFDerivAt_rnormSq (R := R) (f x)
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R M)
    (df := fun x => (L x).comp (df x)) (fun x => (hL x).comp x (hfd x)) (fun x dX => ?_) (fun x dX m => ?_)
  · simp only [hfv, Function.comp_apply]
  · rw [ContinuousLinearMap.comp_apply, hL', hfc]
    simp only [col_smul_vecMatMul, hfv]
    rfl

set_option linter.unusedVariables false in
/-- `‖f x‖₂` with `f x ≠ 0`: the batch `‖y‖₂⁻¹ • (y *ᵥ dY)`. -/
@[data_synth]
theorem Tensor.rnorm.arg_x.HasVecFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI] [VecTangent R M X XI] (f : X → Tensor R I)
      {f' : X → XI → Tensor R I × Tensor R (I × M)} (hf : HasVecFwdFDeriv R M f f') (hx : ∀ x, f x ≠ 0),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R M) (fun x => ‖f x‖₂)
      (fun x dX => let' (y, dY) := f' x dX; let s := ‖y‖₂; (s, s⁻¹ • (y *ᵥ dY : Tensor R M))) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ f f' hf hx
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  choose L hL hL' using fun x => exists_hasFDerivAt_rnorm' (R := R) (f x) (hx x)
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R M)
    (df := fun x => (L x).comp (df x)) (fun x => (hL x).comp x (hfd x)) (fun x dX => ?_) (fun x dX m => ?_)
  · simp only [hfv, Function.comp_apply]
  · rw [ContinuousLinearMap.comp_apply, hL', hfc]
    simp only [col_smul_vecMatMul, hfv]
    rfl

set_option linter.unusedVariables false in
/-- `‖f x‖₂²` of a scalar: the batch `(2 y) • dY`. -/
@[data_synth]
theorem Scalar.rnormSq.arg_x.HasVecFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI] [VecTangent R M X XI] (f : X → R)
      {f' : X → XI → R × Tensor R M} (hf : HasVecFwdFDeriv R M f f'),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R M) (fun x => ‖f x‖₂²)
      (fun x dX => let' (y, dY) := f' x dX; (‖y‖₂², (2 * y) • dY)) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ f f' hf
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  choose L hL hL' using fun x => exists_hasFDerivAt_rnormSq (R := R) (f x)
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R M)
    (df := fun x => (L x).comp (df x)) (fun x => (hL x).comp x (hfd x)) (fun x dX => ?_) (fun x dX m => ?_)
  · simp only [hfv, Function.comp_apply]
  · rw [ContinuousLinearMap.comp_apply, hL', hfc, Scalar.inner_eq_mul, ← mul_assoc]
    simp only [col_scalar, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul, hfv]

set_option linter.unusedVariables false in
/-- `‖f x‖₂` of a scalar `f x ≠ 0`: the batch `(y / ‖y‖₂) • dY`. -/
@[data_synth]
theorem Scalar.rnorm.arg_x.HasVecFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI] [VecTangent R M X XI] (f : X → R)
      {f' : X → XI → R × Tensor R M} (hf : HasVecFwdFDeriv R M f f') (hx : ∀ x, f x ≠ 0),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R M) (fun x => ‖f x‖₂)
      (fun x dX => let' (y, dY) := f' x dX; let s := ‖y‖₂; (s, (y / s) • dY)) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ f f' hf hx
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  choose L hL hL' using fun x => exists_hasFDerivAt_rnorm' (R := R) (f x) (hx x)
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R M)
    (df := fun x => (L x).comp (df x)) (fun x => (hL x).comp x (hfd x)) (fun x dX => ?_) (fun x dX m => ?_)
  · simp only [hfv, Function.comp_apply]
  · rw [ContinuousLinearMap.comp_apply, hL', hfc, Scalar.inner_eq_mul, ← mul_assoc]
    simp only [col_scalar, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul, hfv, div_eq_inv_mul]

end VecFwd

end NumLeanAD
