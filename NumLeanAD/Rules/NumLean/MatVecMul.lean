/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Dot
public import NumLeanAD.Mathlib.Analysis.BoundedBilinear
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
meta import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr

/-!
# The derivative rules of `Tensor.matVecMul`

`A *ᵥ x` (`matVecMul`, `(A *ᵥ x)[i] = ∑ j, A[i, j] * x[j]`) is `R`-bilinear in `(A, x)`. At a
lawful real scalar `R` every tensor is finite-dimensional (`Tensor.finiteDimensional`, through
`linearEquivFun : Tensor R I ≃ₗ[R] (I → R)`), so the bilinear map is bounded
(`LinearMap.isBoundedBilinearMap_of_finiteDimensional`) with the derivative
`(dA, dx) ↦ A *ᵥ dx + dA *ᵥ x`. Its adjoint is `dy ↦ (dy ⊗ x, dy *ᵥ A)`: the pullback to `x` is the
kernel `vecMatMul`; the pullback to `A` is the outer product `dy ⊗ x`, for which NumLean has no
`Tensor`-level kernel (`tensorGer` exists only on flat buffers), so it
is `Tensor.ofFn fun ij => dy[ij.1] * x[ij.2]`.

The rules are `fn` rules in the shape of `Tensor.dot.arg_a0a1.*` (`Rules/Dot.lean`): one rule
per relation for `fun w => (f w) *ᵥ (g w)`, which the engine also applies when one argument is
constant (the constant's pullback is dropped as a dead `let`), stated at a generic lawful real
scalar `R` by its component classes and `letI := rclikeOfOps R`, over general index types
`I`, `J`.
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

/-! ### Finite dimension and the inner product by entries -/

/-- A tensor over a lawful real scalar is finite-dimensional: `linearEquivFun` to `I → R`. -/
theorem finiteDimensional : letI := rclikeOfOps R; FiniteDimensional R (Tensor R I) := by
  letI := rclikeOfOps R
  exact (NumLean.Tensor.linearEquivFun (K := R) (X := R) (I := I)).symm.finiteDimensional

/-- `⟪x, y⟫ = ∑ i, x[i] * y[i]` at a real scalar. -/
theorem inner_eq_sum [Fintype I] (x y : Tensor R I) :
    letI := rclikeOfOps R
    inner R x y = ∑ i : I, x[i] * y[i] := by
  letI := rclikeOfOps R
  rw [NumLean.Tensor.Lemmas.inner_eq_sum_star]
  simp only [LawfulROps.star_eq]

/-! ### `matVecMul` is bounded bilinear, and its adjoints -/

/-- `(A, x) ↦ A *ᵥ x` as a bilinear map. -/
noncomputable def matVecMulₗ :
    letI := rclikeOfOps R
    Tensor R (I × J) →ₗ[R] Tensor R J →ₗ[R] Tensor R I :=
  letI := rclikeOfOps R
  LinearMap.mk₂ R (fun A x => A *ᵥ x)
    (fun A B x => by
      let := IndexType.fintype J
      ext i
      simp only [NumLean.Tensor.Lemmas.getElem_matVecMul, NumLean.Tensor.Lemmas.getElem_add, add_mul,
        Finset.sum_add_distrib])
    (fun c A x => by
      let := IndexType.fintype J
      ext i
      simp only [NumLean.Tensor.Lemmas.getElem_matVecMul, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul,
        Finset.mul_sum, mul_assoc])
    (fun A x y => by
      let := IndexType.fintype J
      ext i
      simp only [NumLean.Tensor.Lemmas.getElem_matVecMul, NumLean.Tensor.Lemmas.getElem_add, mul_add,
        Finset.sum_add_distrib])
    (fun c A x => by
      let := IndexType.fintype J
      ext i
      simp only [NumLean.Tensor.Lemmas.getElem_matVecMul, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul,
        Finset.mul_sum, mul_left_comm])

/-- `(A, x) ↦ A *ᵥ x` is a bounded bilinear map: `matVecMulₗ` out of finite-dimensional tensors
(`LinearMap.isBoundedBilinearMap_of_finiteDimensional`). -/
theorem isBoundedBilinearMap_matVecMul :
    letI := rclikeOfOps R
    IsBoundedBilinearMap R (fun p : Tensor R (I × J) × Tensor R J => p.1 *ᵥ p.2) := by
  letI := rclikeOfOps R
  haveI := finiteDimensional (R := R) (Rs := Rs) (I := I × J)
  haveI := finiteDimensional (R := R) (Rs := Rs) (I := J)
  exact LinearMap.isBoundedBilinearMap_of_finiteDimensional
    (matVecMulₗ (R := R) (Rs := Rs) (I := I) (J := J))

/-- The adjoint of `x ↦ A *ᵥ x` is `dy ↦ dy *ᵥ A` (`vecMatMul`). -/
theorem hasAdjoint_matVecMul_right (A : Tensor R (I × J)) :
    letI := rclikeOfOps R
    HasAdjoint R (fun x : Tensor R J => A *ᵥ x) (fun dy => dy *ᵥ A) := by
  letI := rclikeOfOps R
  let := IndexType.fintype I
  let := IndexType.fintype J
  constructor
  intro x dy
  simp only [inner_eq_sum, NumLean.Tensor.Lemmas.getElem_vecMatMul, NumLean.Tensor.Lemmas.getElem_matVecMul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The adjoint of `A ↦ A *ᵥ x` is the outer product `dy ↦ dy ⊗ x`. -/
theorem hasAdjoint_matVecMul_left (x : Tensor R J) :
    letI := rclikeOfOps R
    HasAdjoint R (fun A : Tensor R (I × J) => A *ᵥ x)
      (fun dy => Tensor.ofFn fun ij : I × J => dy[ij.1] * x[ij.2]) := by
  letI := rclikeOfOps R
  let := IndexType.fintype I
  let := IndexType.fintype J
  constructor
  intro A dy
  simp only [inner_eq_sum, NumLean.Tensor.Lemmas.getElem_matVecMul, NumLean.Tensor.Lemmas.getElem_ofFn,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Zero operands (`@[data_synth_simp]`, see `matMul_zero_right`) -/

@[data_synth_simp]
theorem matVecMul_zero_right (A : Tensor R (I × J)) : A *ᵥ (0 : Tensor R J) = 0 := by
  letI := rclikeOfOps R
  exact (matVecMulₗ A).map_zero

@[data_synth_simp]
theorem matVecMul_zero_left (x : Tensor R J) : (0 : Tensor R (I × J)) *ᵥ x = 0 := by
  letI := rclikeOfOps R
  exact LinearMap.map_zero₂ (matVecMulₗ (I := I)) x

end Tensor

/-! ### The rules -/

section Rules

variable {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.matVecMul.arg_a0a1.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → Tensor R (I × J)) (g : X → Tensor R J) {f' g'}
      (hf : HasFwdFDeriv R f f') (hg : HasFwdFDeriv R g g'),
    HasFwdFDeriv R (fun w => (f w) *ᵥ (g w))
      (fun w dw =>
        let' (A, dA) := f' w dw
        let' (x, dx) := g' w dw
        (A *ᵥ x, A *ᵥ dx + dA *ᵥ x)) := by
  letI := rclikeOfOps R
  intro _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_matVecMul (R := R) (Rs := Rs) (I := I) (J := J)
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun w => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)))
  · intro w
    exact (hB.hasFDerivAt (f w, g w)).comp w ((hfd w).prodMk (hgd w))
  · intro w dw
    simp only [hfv, hgv, ← hfd', ← hgd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hB.deriv_apply]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.matVecMul.arg_a0a1.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      (f : X → Tensor R (I × J)) (g : X → Tensor R J) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDeriv R g g'),
    HasRevFDeriv R (fun w => (f w) *ᵥ (g w))
      (fun w =>
        let' (A, df) := f' w
        let' (x, dg) := g' w
        (A *ᵥ x, fun dy =>
          let dx := dy *ᵥ A
          let dA := Tensor.ofFn fun ij : I × J => dy[ij.1] * x[ij.2]
          let dw := dg dx
          let dw := df dA dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_matVecMul (R := R) (Rs := Rs) (I := I) (J := J)
  refine ⟨fun w => ?_, fun w => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)),
    fun w => ?_, fun w => ?_⟩
  · simp only [hfv, hgv]
  · exact (hB.hasFDerivAt (f w, g w)).comp w ((hfd w).prodMk (hgd w))
  · have h := HasAdjoint.add
      (HasAdjoint.comp (Tensor.hasAdjoint_matVecMul_right (f w)) (hga w))
      (HasAdjoint.comp (Tensor.hasAdjoint_matVecMul_left (g w)) (hfa w))
    have e : (fun dw => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)) dw) =
        fun dw => (f w) *ᵥ (dg w dw) + (df w dw) *ᵥ (g w) := by
      funext dw
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dy
    simp only [hfv, hgv, hfu]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.matVecMul.arg_a0a1.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      (f : X → Tensor R (I × J)) (g : X → Tensor R J) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDerivUpdate R g g'),
    HasRevFDerivUpdate R (fun w => (f w) *ᵥ (g w))
      (fun w =>
        let' (A, df) := f' w
        let' (x, dg) := g' w
        (A *ᵥ x, fun dy dw =>
          let dx := dy *ᵥ A
          let dA := Tensor.ofFn fun ij : I × J => dy[ij.1] * x[ij.2]
          let dw := dg dx dw
          let dw := df dA dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_matVecMul (R := R) (Rs := Rs) (I := I) (J := J)
  haveI := Tensor.finiteDimensional (R := R) (Rs := Rs) (I := I)
  have hr := fun w => Tensor.hasAdjoint_matVecMul_right (R := R) (Rs := Rs) (f w)
  have hl := fun w => Tensor.hasAdjoint_matVecMul_left (R := R) (Rs := Rs) (I := I) (g w)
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
