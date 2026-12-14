/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.MatVecMul
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
meta import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr

/-!
# The derivative rules of `Tensor.vecMatMul`

`x *ᵥ A` (`vecMatMul`, `(x *ᵥ A)[j] = ∑ i, x[i] * A[i, j]`) is `R`-bilinear in `(x, A)` and bounded
by finite dimension, as `matVecMul` (`Rules/MatVecMul.lean`), with the derivative
`(dx, dA) ↦ dx *ᵥ A + x *ᵥ dA`. Its adjoint is `dy ↦ (A *ᵥ dy, x ⊗ dy)`: the pullback to `x` is the
kernel `matVecMul`; the pullback to `A` is the outer product `x ⊗ dy`, an `ofFn` for want of a
kernel (a NumLean gap). The rules have the shape of `Tensor.vecMatMul.arg_a0a1.*`.
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint)

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType)
open scoped NumLean

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
  {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

namespace Tensor

/-! ### `vecMatMul` is bounded bilinear, and its adjoints -/

/-- `(x, A) ↦ x *ᵥ A` as a bilinear map. -/
noncomputable def vecMatMulₗ :
    letI := rclikeOfOps R
    Tensor R I →ₗ[R] Tensor R (I × J) →ₗ[R] Tensor R J :=
  letI := rclikeOfOps R
  LinearMap.mk₂ R (fun x A => x *ᵥ A)
    (fun x y A => by
      let := IndexType.fintype I
      ext j
      simp only [NumLean.Tensor.Lemmas.getElem_vecMatMul, NumLean.Tensor.Lemmas.getElem_add, add_mul,
        Finset.sum_add_distrib])
    (fun c x A => by
      let := IndexType.fintype I
      ext j
      simp only [NumLean.Tensor.Lemmas.getElem_vecMatMul, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul,
        Finset.mul_sum, mul_assoc])
    (fun x A B => by
      let := IndexType.fintype I
      ext j
      simp only [NumLean.Tensor.Lemmas.getElem_vecMatMul, NumLean.Tensor.Lemmas.getElem_add, mul_add,
        Finset.sum_add_distrib])
    (fun c x A => by
      let := IndexType.fintype I
      ext j
      simp only [NumLean.Tensor.Lemmas.getElem_vecMatMul, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul,
        Finset.mul_sum, mul_left_comm])

/-- `(x, A) ↦ x *ᵥ A` is a bounded bilinear map: `vecMatMulₗ` out of finite-dimensional tensors
(`LinearMap.isBoundedBilinearMap_of_finiteDimensional`). -/
theorem isBoundedBilinearMap_vecMatMul :
    letI := rclikeOfOps R
    IsBoundedBilinearMap R (fun p : Tensor R I × Tensor R (I × J) => p.1 *ᵥ p.2) := by
  letI := rclikeOfOps R
  haveI := finiteDimensional (R := R) (Rs := Rs) (I := I)
  haveI := finiteDimensional (R := R) (Rs := Rs) (I := I × J)
  exact LinearMap.isBoundedBilinearMap_of_finiteDimensional
    (vecMatMulₗ (R := R) (Rs := Rs) (I := I) (J := J))

/-- The adjoint of `A ↦ x *ᵥ A` is the outer product `dy ↦ x ⊗ dy`. -/
theorem hasAdjoint_vecMatMul_right (x : Tensor R I) :
    letI := rclikeOfOps R
    HasAdjoint R (fun A : Tensor R (I × J) => x *ᵥ A)
      (fun dy => Tensor.ofFn fun ij : I × J => x[ij.1] * dy[ij.2]) := by
  letI := rclikeOfOps R
  let := IndexType.fintype I
  let := IndexType.fintype J
  constructor
  intro A dy
  simp only [inner_eq_sum, NumLean.Tensor.Lemmas.getElem_vecMatMul, NumLean.Tensor.Lemmas.getElem_ofFn,
    Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The adjoint of `x ↦ x *ᵥ A` is `dy ↦ A *ᵥ dy` (`matVecMul`). -/
theorem hasAdjoint_vecMatMul_left (A : Tensor R (I × J)) :
    letI := rclikeOfOps R
    HasAdjoint R (fun x : Tensor R I => x *ᵥ A) (fun dy => A *ᵥ dy) := by
  letI := rclikeOfOps R
  let := IndexType.fintype I
  let := IndexType.fintype J
  constructor
  intro x dy
  simp only [inner_eq_sum, NumLean.Tensor.Lemmas.getElem_vecMatMul, NumLean.Tensor.Lemmas.getElem_matVecMul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Zero operands (`@[data_synth_simp]`, see `matMul_zero_right`) -/

@[data_synth_simp]
theorem vecMatMul_zero_right (x : Tensor R I) : x *ᵥ (0 : Tensor R (I × J)) = 0 := by
  letI := rclikeOfOps R
  exact (vecMatMulₗ x).map_zero

@[data_synth_simp]
theorem vecMatMul_zero_left (A : Tensor R (I × J)) : (0 : Tensor R I) *ᵥ A = 0 := by
  letI := rclikeOfOps R
  exact LinearMap.map_zero₂ (vecMatMulₗ (J := J)) A

end Tensor

/-! ### The rules -/

section Rules

variable {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.vecMatMul.arg_a0a1.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → Tensor R I) (g : X → Tensor R (I × J)) {f' g'}
      (hf : HasFwdFDeriv R f f') (hg : HasFwdFDeriv R g g'),
    HasFwdFDeriv R (fun w => (f w) *ᵥ (g w))
      (fun w dw =>
        let' (x, dx) := f' w dw
        let' (A, dA) := g' w dw
        (x *ᵥ A, x *ᵥ dA + dx *ᵥ A)) := by
  letI := rclikeOfOps R
  intro _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_vecMatMul (R := R) (Rs := Rs) (I := I) (J := J)
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun w => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)))
  · intro w
    exact (hB.hasFDerivAt (f w, g w)).comp w ((hfd w).prodMk (hgd w))
  · intro w dw
    simp only [hfv, hgv, ← hfd', ← hgd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hB.deriv_apply]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.vecMatMul.arg_a0a1.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      (f : X → Tensor R I) (g : X → Tensor R (I × J)) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDeriv R g g'),
    HasRevFDeriv R (fun w => (f w) *ᵥ (g w))
      (fun w =>
        let' (x, df) := f' w
        let' (A, dg) := g' w
        (x *ᵥ A, fun dy =>
          let dA := Tensor.ofFn fun ij : I × J => x[ij.1] * dy[ij.2]
          let dx := A *ᵥ dy
          let dw := dg dA
          let dw := df dx dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_vecMatMul (R := R) (Rs := Rs) (I := I) (J := J)
  refine ⟨fun w => ?_, fun w => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)),
    fun w => ?_, fun w => ?_⟩
  · simp only [hfv, hgv]
  · exact (hB.hasFDerivAt (f w, g w)).comp w ((hfd w).prodMk (hgd w))
  · have h := HasAdjoint.add
      (HasAdjoint.comp (Tensor.hasAdjoint_vecMatMul_right (f w)) (hga w))
      (HasAdjoint.comp (Tensor.hasAdjoint_vecMatMul_left (g w)) (hfa w))
    have e : (fun dw => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)) dw) =
        fun dw => (f w) *ᵥ (dg w dw) + (df w dw) *ᵥ (g w) := by
      funext dw
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dy
    simp only [hfv, hgv, hfu]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.vecMatMul.arg_a0a1.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      (f : X → Tensor R I) (g : X → Tensor R (I × J)) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDerivUpdate R g g'),
    HasRevFDerivUpdate R (fun w => (f w) *ᵥ (g w))
      (fun w =>
        let' (x, df) := f' w
        let' (A, dg) := g' w
        (x *ᵥ A, fun dy dw =>
          let dA := Tensor.ofFn fun ij : I × J => x[ij.1] * dy[ij.2]
          let dx := A *ᵥ dy
          let dw := dg dA dw
          let dw := df dx dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_vecMatMul (R := R) (Rs := Rs) (I := I) (J := J)
  haveI := Tensor.finiteDimensional (R := R) (Rs := Rs) (I := J)
  have hr := fun w => Tensor.hasAdjoint_vecMatMul_right (R := R) (Rs := Rs) (J := J) (f w)
  have hl := fun w => Tensor.hasAdjoint_vecMatMul_left (R := R) (Rs := Rs) (g w)
  refine ⟨fun w => ?_, fun w => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)),
    fun w => ?_,
    fun w => (dg' w).comp (hr w).toContinuousLinearMap
      + (df' w).comp (hl w).toContinuousLinearMap,
    fun w => ?_, ?_⟩
  · simp only [hfv, hgv]
  · exact (hB.hasFDerivAt (f w, g w)).comp w ((hfd w).prodMk (hgd w))
  · have h := HasAdjoint.add
      (HasAdjoint.comp (hr w) (hga w))
      (HasAdjoint.comp (hl w) (hfa w))
    have e : (fun dw => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)) dw) =
        fun dw => (f w) *ᵥ (dg w dw) + (df w dw) *ᵥ (g w) := by
      funext dw
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dy
    simp only [add_apply, ContinuousLinearMap.comp_apply, HasAdjoint.toContinuousLinearMap_apply]
  · intro w dy dw
    simp only [hfv, hgv, hfu, hgu, add_assoc, add_apply, ContinuousLinearMap.comp_apply,
      HasAdjoint.toContinuousLinearMap_apply]

end Rules

end NumLeanAD
