/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.MatVecMul
public import NumLean
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# Tensor arithmetic at a real scalar: `•`, `axpy`, `reindex`, `reshape`

The generic rules of `+`, `-` and unary `-` (`AD/HasRevFDeriv.lean`) apply to `R^[I]` as they
are and their outputs normalize to the Ops tier (`TensorOpsRuleTest`). The generic `•` rule does
not: its pullback is `conj c • dy` and `⟪x, dy⟫` with `starRingEnd R` and `inner R` of the lawful
instances, which no Ops-tier program contains. So `•` on a tensor at a real scalar has its own
rules here, at a higher priority than the generic ones, with the pullback `(c • dy, x.dot dy)`
(`conj c = c`, `conj ⟪dy, x⟫ = x.dot dy`).

`Axpy.axpy a x y = a • x + y` (`LawfulAxpy.axpy_eq`) gets rules of its own, since a program calls
the fused kernel: in all three arguments (derivative `axpy a dx (axpy da x dy)`, pullback
`(x.dot dz, a • dz, dz)`), and in `x` and `y` with `a` constant (derivative `axpy a dx dy`,
pullback `(a • dy, dy)`), tried first. A constant scalar `c : R` cannot be a function argument
(the engine synthesizes `NormedAddCommGroup R` for the constant's rule, which exists only through
`rclikeOfOps R`), so `•` also has rules with the scalar constant (`arg_a1`), tried first. The `•` rules are
`HSMul.hSMul.arg_*.<Relation>_tensor_rule`: the generic rules of `AD/HasRevFDeriv.lean` hold
`HSMul.hSMul.arg_a0a1.<Relation>_rule` in the same namespace, and a qualifier before `_rule` is how
`_comp_rule` and `_simple_rule` name a variant of a relation's rule elsewhere.

`Tensor.reindex x h : Tensor R J` (and `Tensor.reshape x shape h`, which is `reindex` with the
index type read off the shape) keeps the storage and changes the index type, so it is linear,
`‖·‖`-preserving and its own adjoint up to the inverse reindexing: the pullback is
`dy.reindex h.symm`. The rules are stated over `reindex` and repeated for `reshape` (the engine
matches heads syntactically).
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint)

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType)
open ComplexConjugate

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
  {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

namespace Tensor

/-- `dot` is symmetric at a real scalar. -/
theorem dot_comm (x y : Tensor R I) : x.dot y = y.dot x := by
  letI := rclikeOfOps R
  calc x.dot y = conj (x.dot y) := (conj_eq_self _).symm
    _ = y.dot x := AdjointSpace.inner_conj_symm (𝕜 := R) (E := Tensor R I) y x

set_option linter.unusedVariables false in
/-- The adjoint of `dw ↦ c • g dw` at a real scalar: `dy ↦ g' (c • dy)` (no `conj`). -/
theorem hasAdjoint_smul_left' {X : Type*} [NormedAddCommGroup X] :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (c : R) {g : X → Tensor R I} {g'}
      (hg : HasAdjoint R g g'),
    HasAdjoint R (fun dw => c • g dw) (fun dy => g' (c • dy)) := by
  letI := rclikeOfOps R
  intro _ _ _ c g g' hg
  refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.smul_left c hg) ?_
  funext dy
  rw [conj_eq_self, ← hg.map_smul]

set_option linter.unusedVariables false in
/-- The adjoint of `dw ↦ f dw • x` at a real scalar: `dy ↦ f' (x.dot dy)` (no `conj`, no
`inner`). -/
theorem hasAdjoint_smul_right' {X : Type*} [NormedAddCommGroup X] :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (x : Tensor R I) {f : X → R} {f'}
      (hf : HasAdjoint R f f'),
    HasAdjoint R (fun dw => f dw • x) (fun dy => f' (x.dot dy)) := by
  letI := rclikeOfOps R
  intro _ _ _ x f f' hf
  refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.smul_right x hf) ?_
  funext dy
  exact congrArg f' ((conj_eq_self _).trans (dot_comm dy x))

/-! ### `reindex` is linear, isometric and self-adjoint up to the inverse -/

/-- `reindex` as a linear map. -/
noncomputable def reindexₗ (h : nI = nJ) :
    letI := rclikeOfOps R
    Tensor R I →ₗ[R] Tensor R J :=
  letI := rclikeOfOps R
  { toFun := fun x => x.reindex (J := J) h
    map_add' := fun x y => by
      subst h
      apply NumLean.Tensor.Lemmas.data_ext
      intro k hk
      exact (NumLean.Tensor.Lemmas.get_data_add x y k
          (NumLean.Tensor.Lemmas.lt_size_data (x + y) hk)).trans
        (NumLean.Tensor.Lemmas.get_data_add (x.reindex rfl) (y.reindex rfl) k
          (NumLean.Tensor.Lemmas.lt_size_data (x.reindex rfl + y.reindex rfl) hk)).symm
    map_smul' := fun c x => by
      subst h
      apply NumLean.Tensor.Lemmas.data_ext
      intro k hk
      exact (NumLean.Tensor.Lemmas.get_data_smul c x k
          (NumLean.Tensor.Lemmas.lt_size_data (c • x) hk)).trans
        (NumLean.Tensor.Lemmas.get_data_smul c (x.reindex rfl) k
          (NumLean.Tensor.Lemmas.lt_size_data (c • x.reindex rfl) hk)).symm }

/-- `reindex` as a continuous linear map (finite dimension). -/
noncomputable def reindexL (h : nI = nJ) :
    letI := rclikeOfOps R
    Tensor R I →L[R] Tensor R J :=
  letI := rclikeOfOps R
  haveI := finiteDimensional (R := R) (Rs := Rs) (I := I)
  LinearMap.toContinuousLinearMap (reindexₗ (R := R) (Rs := Rs) h)

@[simp]
theorem reindexL_apply (h : nI = nJ) (x : Tensor R I) :
    letI := rclikeOfOps R
    reindexL (R := R) (Rs := Rs) h x = x.reindex (J := J) h := rfl

theorem hasFDerivAt_reindex (h : nI = nJ) (x : Tensor R I) :
    letI := rclikeOfOps R
    HasFDerivAt (fun x : Tensor R I => x.reindex (J := J) h)
      (reindexL (R := R) (Rs := Rs) h) x := by
  letI := rclikeOfOps R
  exact (reindexL (R := R) (Rs := Rs) h).hasFDerivAt

/-- The adjoint of `reindex h` is `reindex h.symm`: the storage is the same. -/
theorem hasAdjoint_reindex (h : nI = nJ) :
    letI := rclikeOfOps R
    HasAdjoint R (fun x : Tensor R I => x.reindex (J := J) h)
      (fun y : Tensor R J => y.reindex (J := I) h.symm) := by
  letI := rclikeOfOps R
  constructor
  intro x y
  change (y.reindex (J := I) h.symm).dot x = y.dot (x.reindex (J := J) h)
  rw [NumLean.Tensor.Lemmas.dot_eq_sum_data, NumLean.Tensor.Lemmas.dot_eq_sum_data]
  subst h
  rfl

end Tensor

/-! ### The rules -/

section Rules

variable {X : Type*} [NormedAddCommGroup X]

/-! #### `•` at a real scalar: the pullback without `conj` and `inner` -/

set_option linter.unusedVariables false in
@[data_synth 1100]
theorem HSMul.hSMul.arg_a0a1.HasFwdFDeriv_tensor_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → R) (g : X → Tensor R I) {f' g'}
      (hf : HasFwdFDeriv R f f') (hg : HasFwdFDeriv R g g'),
    HasFwdFDeriv R (fun w => f w • g w)
      (fun w dw =>
        let' (c, dc) := f' w dw
        let' (x, dx) := g' w dw
        (c • x, c • dx + dc • x)) := by
  letI := rclikeOfOps R
  intro _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun w => f w • dg w + (df w).smulRight (g w))
  · intro w
    exact (hfd w).smul (hgd w)
  · intro w dw
    simp only [hfv, hgv, ← hfd', ← hgd', add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]

set_option linter.unusedVariables false in
@[data_synth 1100]
theorem HSMul.hSMul.arg_a0a1.HasRevFDeriv_tensor_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R) (g : X → Tensor R I) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDeriv R g g'),
    HasRevFDeriv R (fun w => f w • g w)
      (fun w =>
        let' (c, df) := f' w
        let' (x, dg) := g' w
        (c • x, fun dy =>
          let ds := x.dot dy
          let dx := dg (c • dy)
          let dw := df ds dx
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  refine ⟨fun w => ?_, fun w => f w • dg w + (df w).smulRight (g w), fun w => (hfd w).smul (hgd w),
    fun w => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.add (Tensor.hasAdjoint_smul_left' (f w) (hga w))
        (Tensor.hasAdjoint_smul_right' (g w) (hfa w))) ?_
    funext dy
    simp only [hfv, hgv, hfu]

set_option linter.unusedVariables false in
@[data_synth 1100]
theorem HSMul.hSMul.arg_a0a1.HasRevFDerivUpdate_tensor_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R) (g : X → Tensor R I) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDerivUpdate R g g'),
    HasRevFDerivUpdate R (fun w => f w • g w)
      (fun w =>
        let' (c, df) := f' w
        let' (x, dg) := g' w
        (c • x, fun dy dw =>
          let ds := x.dot dy
          let dw := dg (c • dy) dw
          let dw := df ds dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have h : ∀ w, HasAdjoint R (f w • dg w + (df w).smulRight (g w))
      (fun dy => dg' w (f w • dy) + df' w ((g w).dot dy)) := fun w =>
    HasAdjoint.add (Tensor.hasAdjoint_smul_left' (f w) (hga w))
      (Tensor.hasAdjoint_smul_right' (g w) (hfa w))
  refine ⟨fun w => ?_, fun w => f w • dg w + (df w).smulRight (g w), fun w => (hfd w).smul (hgd w),
    fun w => (h w).clm, fun w => h w, fun w dy dw => ?_⟩
  · simp only [hfv, hgv]
  · simp only [hfv, hgv, hfu, hgu, HasAdjoint.clm_apply, add_assoc]

set_option linter.unusedVariables false in
@[data_synth 1100]
theorem HSMul.hSMul.arg_a1.HasFwdFDeriv_tensor_rule (c : R) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (g : X → Tensor R I) {g'} (hg : HasFwdFDeriv R g g'),
    HasFwdFDeriv R (fun w => c • g w)
      (fun w dw =>
        let' (x, dx) := g' w dw
        (c • x, c • dx)) := by
  letI := rclikeOfOps R
  intro _ g g' hg
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun w => c • dg w)
  · intro w
    exact (hgd w).const_smul c
  · intro w dw
    simp only [hgv, ← hgd', smul_apply]

set_option linter.unusedVariables false in
@[data_synth 1100]
theorem HSMul.hSMul.arg_a1.HasRevFDeriv_tensor_rule (c : R) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (g : X → Tensor R I) {g'}
      (hg : HasRevFDeriv R g g'),
    HasRevFDeriv R (fun w => c • g w)
      (fun w =>
        let' (x, dg) := g' w
        (c • x, fun dy => dg (c • dy))) := by
  letI := rclikeOfOps R
  intro _ _ _ g g' hg
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  refine ⟨fun w => ?_, fun w => c • dg w, fun w => (hgd w).const_smul c, fun w => ?_⟩
  · simp only [hgv]
  · refine HasAdjoint.congr_adj _ _ _ (Tensor.hasAdjoint_smul_left' c (hga w)) ?_
    funext dy
    rfl

set_option linter.unusedVariables false in
@[data_synth 1100]
theorem HSMul.hSMul.arg_a1.HasRevFDerivUpdate_tensor_rule (c : R) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (g : X → Tensor R I) {g'}
      (hg : HasRevFDerivUpdate R g g'),
    HasRevFDerivUpdate R (fun w => c • g w)
      (fun w =>
        let' (x, dg) := g' w
        (c • x, fun dy dw => dg (c • dy) dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ g g' hg
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have h : ∀ w, HasAdjoint R (c • dg w) (fun dy => dg' w (c • dy)) := fun w =>
    Tensor.hasAdjoint_smul_left' c (hga w)
  refine ⟨fun w => ?_, fun w => c • dg w, fun w => (hgd w).const_smul c, fun w => (h w).clm,
    fun w => h w, fun w dy dw => ?_⟩
  · simp only [hgv]
  · simp only [hgu, HasAdjoint.clm_apply]

/-! #### `axpy a x y = a • x + y` -/

set_option linter.unusedVariables false in
@[data_synth]
theorem Axpy.axpy.arg_a0a1a2.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → R) (g k : X → Tensor R I) {f' g' k'}
      (hf : HasFwdFDeriv R f f') (hg : HasFwdFDeriv R g g') (hk : HasFwdFDeriv R k k'),
    HasFwdFDeriv R (fun w => NumLean.Axpy.axpy (f w) (g w) (k w))
      (fun w dw =>
        let' (a, da) := f' w dw
        let' (x, dx) := g' w dw
        let' (y, dy) := k' w dw
        (NumLean.Axpy.axpy a x y, NumLean.Axpy.axpy a dx (NumLean.Axpy.axpy da x dy))) := by
  letI := rclikeOfOps R
  intro _ f g k f' g' k' hf hg hk
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  obtain ⟨hkv, dk, hkd, hkd'⟩ := hk
  have e : (fun w => NumLean.Axpy.axpy (f w) (g w) (k w)) = fun w => f w • g w + k w :=
    funext fun w => NumLean.LawfulAxpy.axpy_eq _ _ _
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun w => f w • dg w + (df w).smulRight (g w) + dk w)
  · intro w
    rw [e]
    exact ((hfd w).smul (hgd w)).add (hkd w)
  · intro w dw
    simp only [hfv, hgv, hkv, ← hfd', ← hgd', ← hkd', add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, NumLean.LawfulAxpy.axpy_eq, add_assoc]

set_option linter.unusedVariables false in
@[data_synth]
theorem Axpy.axpy.arg_a0a1a2.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R) (g k : X → Tensor R I) {f' g' k'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDerivUpdate R g g') (hk : HasRevFDeriv R k k'),
    HasRevFDeriv R (fun w => NumLean.Axpy.axpy (f w) (g w) (k w))
      (fun w =>
        let' (a, df) := f' w
        let' (x, dg) := g' w
        let' (y, dk) := k' w
        (NumLean.Axpy.axpy a x y, fun dz =>
          let ds := x.dot dz
          let dw := dk dz
          let dw := dg (a • dz) dw
          let dw := df ds dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g k f' g' k' hf hg hk
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  obtain ⟨hkv, dk, hkd, hka⟩ := hk
  have e : (fun w => NumLean.Axpy.axpy (f w) (g w) (k w)) = fun w => f w • g w + k w :=
    funext fun w => NumLean.LawfulAxpy.axpy_eq _ _ _
  refine ⟨fun w => ?_, fun w => f w • dg w + (df w).smulRight (g w) + dk w, fun w => ?_,
    fun w => ?_⟩
  · simp only [hfv, hgv, hkv]
  · rw [e]
    exact ((hfd w).smul (hgd w)).add (hkd w)
  · refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.add (HasAdjoint.add (Tensor.hasAdjoint_smul_left' (f w) (hga w))
        (Tensor.hasAdjoint_smul_right' (g w) (hfa w))) (hka w)) ?_
    funext dz
    simp only [hfv, hgv, hfu, hgu]
    abel

set_option linter.unusedVariables false in
@[data_synth]
theorem Axpy.axpy.arg_a0a1a2.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → R) (g k : X → Tensor R I) {f' g' k'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDerivUpdate R g g')
      (hk : HasRevFDerivUpdate R k k'),
    HasRevFDerivUpdate R (fun w => NumLean.Axpy.axpy (f w) (g w) (k w))
      (fun w =>
        let' (a, df) := f' w
        let' (x, dg) := g' w
        let' (y, dk) := k' w
        (NumLean.Axpy.axpy a x y, fun dz dw =>
          let ds := x.dot dz
          let dw := dk dz dw
          let dw := dg (a • dz) dw
          let dw := df ds dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g k f' g' k' hf hg hk
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  obtain ⟨hkv, dk, hkd, dk', hka, hku⟩ := hk
  have e : (fun w => NumLean.Axpy.axpy (f w) (g w) (k w)) = fun w => f w • g w + k w :=
    funext fun w => NumLean.LawfulAxpy.axpy_eq _ _ _
  have h : ∀ w, HasAdjoint R (f w • dg w + (df w).smulRight (g w) + dk w)
      (fun dz => dg' w (f w • dz) + df' w ((g w).dot dz) + dk' w dz) := fun w =>
    HasAdjoint.add (HasAdjoint.add (Tensor.hasAdjoint_smul_left' (f w) (hga w))
      (Tensor.hasAdjoint_smul_right' (g w) (hfa w))) (hka w)
  refine ⟨fun w => ?_, fun w => f w • dg w + (df w).smulRight (g w) + dk w, fun w => ?_,
    fun w => (h w).clm, fun w => h w, fun w dz dw => ?_⟩
  · simp only [hfv, hgv, hkv]
  · rw [e]
    exact ((hfd w).smul (hgd w)).add (hkd w)
  · simp only [hfv, hgv, hfu, hgu, hku, HasAdjoint.clm_apply]
    abel

set_option linter.unusedVariables false in
@[data_synth 1100]
theorem Axpy.axpy.arg_a1a2.HasFwdFDeriv_rule (a : R) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (g k : X → Tensor R I) {g' k'}
      (hg : HasFwdFDeriv R g g') (hk : HasFwdFDeriv R k k'),
    HasFwdFDeriv R (fun w => NumLean.Axpy.axpy a (g w) (k w))
      (fun w dw =>
        let' (x, dx) := g' w dw
        let' (y, dy) := k' w dw
        (NumLean.Axpy.axpy a x y, NumLean.Axpy.axpy a dx dy)) := by
  letI := rclikeOfOps R
  intro _ g k g' k' hg hk
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  obtain ⟨hkv, dk, hkd, hkd'⟩ := hk
  have e : (fun w => NumLean.Axpy.axpy a (g w) (k w)) = fun w => a • g w + k w :=
    funext fun w => NumLean.LawfulAxpy.axpy_eq _ _ _
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun w => a • dg w + dk w)
  · intro w
    rw [e]
    exact ((hgd w).const_smul a).add (hkd w)
  · intro w dw
    simp only [hgv, hkv, ← hgd', ← hkd', add_apply, smul_apply, NumLean.LawfulAxpy.axpy_eq]

set_option linter.unusedVariables false in
@[data_synth 1100]
theorem Axpy.axpy.arg_a1a2.HasRevFDeriv_rule (a : R) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (g k : X → Tensor R I) {g' k'}
      (hg : HasRevFDerivUpdate R g g') (hk : HasRevFDeriv R k k'),
    HasRevFDeriv R (fun w => NumLean.Axpy.axpy a (g w) (k w))
      (fun w =>
        let' (x, dg) := g' w
        let' (y, dk) := k' w
        (NumLean.Axpy.axpy a x y, fun dy =>
          let dw := dk dy
          let dw := dg (a • dy) dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ g k g' k' hg hk
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  obtain ⟨hkv, dk, hkd, hka⟩ := hk
  have e : (fun w => NumLean.Axpy.axpy a (g w) (k w)) = fun w => a • g w + k w :=
    funext fun w => NumLean.LawfulAxpy.axpy_eq _ _ _
  refine ⟨fun w => ?_, fun w => a • dg w + dk w, fun w => ?_, fun w => ?_⟩
  · simp only [hgv, hkv]
  · rw [e]
    exact ((hgd w).const_smul a).add (hkd w)
  · refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.add (Tensor.hasAdjoint_smul_left' a (hga w)) (hka w)) ?_
    funext dy
    simp only [hgu, add_comm]

set_option linter.unusedVariables false in
@[data_synth 1100]
theorem Axpy.axpy.arg_a1a2.HasRevFDerivUpdate_rule (a : R) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (g k : X → Tensor R I) {g' k'}
      (hg : HasRevFDerivUpdate R g g') (hk : HasRevFDerivUpdate R k k'),
    HasRevFDerivUpdate R (fun w => NumLean.Axpy.axpy a (g w) (k w))
      (fun w =>
        let' (x, dg) := g' w
        let' (y, dk) := k' w
        (NumLean.Axpy.axpy a x y, fun dy dw =>
          let dw := dk dy dw
          let dw := dg (a • dy) dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ g k g' k' hg hk
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  obtain ⟨hkv, dk, hkd, dk', hka, hku⟩ := hk
  have e : (fun w => NumLean.Axpy.axpy a (g w) (k w)) = fun w => a • g w + k w :=
    funext fun w => NumLean.LawfulAxpy.axpy_eq _ _ _
  have h : ∀ w, HasAdjoint R (a • dg w + dk w) (fun dy => dg' w (a • dy) + dk' w dy) := fun w =>
    HasAdjoint.add (Tensor.hasAdjoint_smul_left' a (hga w)) (hka w)
  refine ⟨fun w => ?_, fun w => a • dg w + dk w, fun w => ?_, fun w => (h w).clm, fun w => h w,
    fun w dy dw => ?_⟩
  · simp only [hgv, hkv]
  · rw [e]
    exact ((hgd w).const_smul a).add (hkd w)
  · simp only [hgu, hku, HasAdjoint.clm_apply]
    abel

section Reshape

variable {L : Type} [IndexType L nI]

/-! #### `reindex` and `reshape`

The rules are stated for `L` with the same cardinality variable `nI` as `I`: a rule's output cannot
mention a `Prop` argument of the body (the engine matches it as a side condition and never reads
it), so the inverse reindexing of the pullback is `rfl`, which is a proof of `nI = nI` only. The
shapes `R^[n * m] ↔ R^[n, m]` are of this form; `R^[6] → R^[2, 3]` is not (`6` and `2 * 3`). -/

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.reindex.arg_x.HasFwdFDeriv_rule (h : nI = nI) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → Tensor R I) {f'} (hf : HasFwdFDeriv R f f'),
    HasFwdFDeriv R (fun w => (f w).reindex (J := L) h)
      (fun w dw =>
        let' (x, dx) := f' w dw
        (x.reindex (J := L) h, dx.reindex (J := L) h)) := by
  letI := rclikeOfOps R
  intro _ f f' hf
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun w => (Tensor.reindexL (R := R) (Rs := Rs) h).comp (df w))
  · intro w
    exact (Tensor.hasFDerivAt_reindex h (f w)).comp w (hfd w)
  · intro w dw
    simp only [hfv, ← hfd', ContinuousLinearMap.comp_apply, Tensor.reindexL_apply]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.reindex.arg_x.HasRevFDeriv_rule (h : nI = nI) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → Tensor R I) {f'}
      (hf : HasRevFDeriv R f f'),
    HasRevFDeriv R (fun w => (f w).reindex (J := L) h)
      (fun w =>
        let' (x, df) := f' w
        (x.reindex (J := L) h, fun dy => df (dy.reindex (J := I) rfl))) := by
  letI := rclikeOfOps R
  intro _ _ _ f f' hf
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  refine ⟨fun w => ?_, fun w => (Tensor.reindexL (R := R) (Rs := Rs) h).comp (df w),
    fun w => (Tensor.hasFDerivAt_reindex h (f w)).comp w (hfd w), fun w => ?_⟩
  · simp only [hfv]
  · have e : (fun dw => ((Tensor.reindexL (R := R) (Rs := Rs) h).comp (df w)) dw) =
        fun dw => (df w dw).reindex (J := L) h := rfl
    refine HasAdjoint.congr_adj _ _ _
      (e ▸ HasAdjoint.comp (Tensor.hasAdjoint_reindex (R := R) (Rs := Rs) h) (hfa w)) ?_
    funext dy
    rfl

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.reindex.arg_x.HasRevFDerivUpdate_rule (h : nI = nI) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → Tensor R I) {f'}
      (hf : HasRevFDerivUpdate R f f'),
    HasRevFDerivUpdate R (fun w => (f w).reindex (J := L) h)
      (fun w =>
        let' (x, df) := f' w
        (x.reindex (J := L) h, fun dy dw => df (dy.reindex (J := I) rfl) dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f f' hf
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  have hr : ∀ w, HasAdjoint R ((Tensor.reindexL (R := R) (Rs := Rs) h).comp (df w))
      (fun dy : Tensor R L => df' w (dy.reindex (J := I) rfl)) := fun w =>
    HasAdjoint.comp (Tensor.hasAdjoint_reindex (R := R) (Rs := Rs) h) (hfa w)
  refine ⟨fun w => ?_, fun w => (Tensor.reindexL (R := R) (Rs := Rs) h).comp (df w),
    fun w => (Tensor.hasFDerivAt_reindex h (f w)).comp w (hfd w), fun w => (hr w).clm,
    fun w => hr w, fun w dy dw => ?_⟩
  · simp only [hfv]
  · simp only [hfu, HasAdjoint.clm_apply]

variable {r : NumLean.Tensor.Rank} (shape : NumLean.Tensor.Shape r)
  [NumLean.Tensor.IndexTypeOfShape shape L]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.reshape.arg_x.HasFwdFDeriv_rule (h : nI = nI) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → Tensor R I) {f'} (hf : HasFwdFDeriv R f f'),
    HasFwdFDeriv R (fun w => (f w).reshape shape h)
      (fun w dw =>
        let' (x, dx) := f' w dw
        (x.reshape shape h, dx.reshape shape h)) :=
  Tensor.reindex.arg_x.HasFwdFDeriv_rule (R := R) (Rs := Rs) (L := L) h

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.reshape.arg_x.HasRevFDeriv_rule (h : nI = nI) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → Tensor R I) {f'}
      (hf : HasRevFDeriv R f f'),
    HasRevFDeriv R (fun w => (f w).reshape shape h)
      (fun w =>
        let' (x, df) := f' w
        (x.reshape shape h, fun dy => df (dy.reindex (J := I) rfl))) :=
  Tensor.reindex.arg_x.HasRevFDeriv_rule (R := R) (Rs := Rs) (L := L) h

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.reshape.arg_x.HasRevFDerivUpdate_rule (h : nI = nI) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → Tensor R I) {f'}
      (hf : HasRevFDerivUpdate R f f'),
    HasRevFDerivUpdate R (fun w => (f w).reshape shape h)
      (fun w =>
        let' (x, df) := f' w
        (x.reshape shape h, fun dy dw => df (dy.reindex (J := I) rfl) dw)) :=
  Tensor.reindex.arg_x.HasRevFDerivUpdate_rule (R := R) (Rs := Rs) (L := L) h

end Reshape

end Rules

end NumLeanAD
