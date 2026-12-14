/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.MatMul
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
meta import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr

/-!
# The derivative rules of `Tensor.batchMatMul`

`batchMatMul A B` (slice `s` is `A[s] *ᵥ B[s]`, `(batchMatMul A B)[s, i, l] = ∑ j, A[s, i, j] * B[s, j, l]`)
is the batched matrix product, one launch of NumLean's matrix kernels for the whole batch. It is
`R`-bilinear in `(A, B)` and bounded by finite dimension, as `matMul` (`Rules/MatMul.lean`), with the
derivative `(dA, dB) ↦ batchMatMul A dB + batchMatMul dA B`. Its adjoint is
`dC ↦ (batchMatMul dC Bᵀ, batchMatMul Aᵀ dC)`, the transposes of every slice copies by `Tensor.ofFn`
(NumLean has no transpose). The rules have the shape of `Tensor.matMul.arg_a0a1.*` and are stated
over `R^[s, n, m]` and `R^[s, m, k]` for the reason given there (the rule compiler needs the index
types bare, E40).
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
  {S I J L : Type} {nS nI nJ nL : ℕ} [IndexType S nS] [IndexType I nI] [IndexType J nJ]
  [IndexType L nL]

namespace Tensor

/-! ### `batchMatMul` is bounded bilinear, and its adjoints -/

/-- `(A, B) ↦ batchMatMul A B` as a bilinear map. -/
noncomputable def batchMatMulₗ :
    letI := rclikeOfOps R
    Tensor R (S × I × J) →ₗ[R] Tensor R (S × J × L) →ₗ[R] Tensor R (S × I × L) :=
  letI := rclikeOfOps R
  LinearMap.mk₂ R (fun A B => Tensor.batchMatMul A B)
    (fun A A' B => by
      let := IndexType.fintype J
      ext ⟨s, i, l⟩
      simp only [NumLean.Tensor.Lemmas.getElem_batchMatMul, NumLean.Tensor.Lemmas.getElem_add,
        add_mul, Finset.sum_add_distrib])
    (fun c A B => by
      let := IndexType.fintype J
      ext ⟨s, i, l⟩
      simp only [NumLean.Tensor.Lemmas.getElem_batchMatMul, NumLean.Tensor.Lemmas.getElem_smul,
        smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun A B B' => by
      let := IndexType.fintype J
      ext ⟨s, i, l⟩
      simp only [NumLean.Tensor.Lemmas.getElem_batchMatMul, NumLean.Tensor.Lemmas.getElem_add,
        mul_add, Finset.sum_add_distrib])
    (fun c A B => by
      let := IndexType.fintype J
      ext ⟨s, i, l⟩
      simp only [NumLean.Tensor.Lemmas.getElem_batchMatMul, NumLean.Tensor.Lemmas.getElem_smul,
        smul_eq_mul, Finset.mul_sum, mul_left_comm])

/-- `(A, B) ↦ batchMatMul A B` is a bounded bilinear map: `batchMatMulₗ` out of finite-dimensional
tensors. -/
theorem isBoundedBilinearMap_batchMatMul :
    letI := rclikeOfOps R
    IsBoundedBilinearMap R
      (fun p : Tensor R (S × I × J) × Tensor R (S × J × L) => Tensor.batchMatMul p.1 p.2) := by
  letI := rclikeOfOps R
  haveI := finiteDimensional (R := R) (Rs := Rs) (I := S × I × J)
  haveI := finiteDimensional (R := R) (Rs := Rs) (I := S × J × L)
  exact LinearMap.isBoundedBilinearMap_of_finiteDimensional
    (batchMatMulₗ (R := R) (Rs := Rs) (S := S) (I := I) (J := J) (L := L))

/-- The adjoint of `B ↦ batchMatMul A B` is `dC ↦ batchMatMul Aᵀ dC`, `Aᵀ` transposed per slice. -/
theorem hasAdjoint_batchMatMul_right (A : Tensor R (S × I × J)) :
    letI := rclikeOfOps R
    HasAdjoint R (fun B : Tensor R (S × J × L) => Tensor.batchMatMul A B)
      (fun dC => Tensor.batchMatMul (Tensor.ofFn fun sji : S × J × I => A[sji.1, sji.2.2, sji.2.1])
        dC) := by
  letI := rclikeOfOps R
  let := IndexType.fintype S
  let := IndexType.fintype I
  let := IndexType.fintype J
  let := IndexType.fintype L
  constructor
  intro B dC
  simp only [inner_eq_sum, Fintype.sum_prod_type, NumLean.Tensor.Lemmas.getElem_batchMatMul,
    NumLean.Tensor.Lemmas.getElem_ofFn, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The adjoint of `A ↦ batchMatMul A B` is `dC ↦ batchMatMul dC Bᵀ`, `Bᵀ` transposed per slice. -/
theorem hasAdjoint_batchMatMul_left (B : Tensor R (S × J × L)) :
    letI := rclikeOfOps R
    HasAdjoint R (fun A : Tensor R (S × I × J) => Tensor.batchMatMul A B)
      (fun dC => Tensor.batchMatMul dC
        (Tensor.ofFn fun slj : S × L × J => B[slj.1, slj.2.2, slj.2.1])) := by
  letI := rclikeOfOps R
  let := IndexType.fintype S
  let := IndexType.fintype I
  let := IndexType.fintype J
  let := IndexType.fintype L
  constructor
  intro A dC
  simp only [inner_eq_sum, Fintype.sum_prod_type, NumLean.Tensor.Lemmas.getElem_batchMatMul,
    NumLean.Tensor.Lemmas.getElem_ofFn, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Zero operands (as `matMul_zero_right`, `matMul_zero_left`) -/

@[data_synth_simp]
theorem batchMatMul_zero_right (A : Tensor R (S × I × J)) :
    Tensor.batchMatMul A (0 : Tensor R (S × J × L)) = 0 := by
  letI := rclikeOfOps R
  exact (batchMatMulₗ (L := L) A).map_zero

@[data_synth_simp]
theorem batchMatMul_zero_left (B : Tensor R (S × J × L)) :
    Tensor.batchMatMul (0 : Tensor R (S × I × J)) B = 0 := by
  letI := rclikeOfOps R
  exact LinearMap.map_zero₂ (batchMatMulₗ (I := I)) B

end Tensor

/-! ### The rules -/

section Rules

variable {X : Type*} [NormedAddCommGroup X] {b n m k : ℕ}

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.batchMatMul.arg_a0a1.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → R^[b, n, m]) (g : X → R^[b, m, k]) {f' g'}
      (hf : HasFwdFDeriv R f f') (hg : HasFwdFDeriv R g g'),
    HasFwdFDeriv R (fun w => Tensor.batchMatMul (f w) (g w))
      (fun w dw =>
        let' (A, dA) := f' w dw
        let' (B, dB) := g' w dw
        (Tensor.batchMatMul A B, Tensor.batchMatMul A dB + Tensor.batchMatMul dA B)) := by
  letI := rclikeOfOps R
  intro _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_batchMatMul (R := R) (Rs := Rs) (S := Fin b) (I := Fin n)
    (J := Fin m) (L := Fin k)
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun w => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)))
  · intro w
    exact (hB.hasFDerivAt (f w, g w)).comp w ((hfd w).prodMk (hgd w))
  · intro w dw
    simp only [hfv, hgv, ← hfd', ← hgd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hB.deriv_apply]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.batchMatMul.arg_a0a1.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      (f : X → R^[b, n, m]) (g : X → R^[b, m, k]) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDeriv R g g'),
    HasRevFDeriv R (fun w => Tensor.batchMatMul (f w) (g w))
      (fun w =>
        let' (A, df) := f' w
        let' (B, dg) := g' w
        (Tensor.batchMatMul A B, fun dC =>
          let dB := Tensor.batchMatMul
            (Tensor.ofFn fun sji : Fin b × Fin m × Fin n => A[sji.1, sji.2.2, sji.2.1]) dC
          let dA := Tensor.batchMatMul dC
            (Tensor.ofFn fun slj : Fin b × Fin k × Fin m => B[slj.1, slj.2.2, slj.2.1])
          let dw := dg dB
          let dw := df dA dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_batchMatMul (R := R) (Rs := Rs) (S := Fin b) (I := Fin n)
    (J := Fin m) (L := Fin k)
  refine ⟨fun w => ?_, fun w => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)),
    fun w => ?_, fun w => ?_⟩
  · simp only [hfv, hgv]
  · exact (hB.hasFDerivAt (f w, g w)).comp w ((hfd w).prodMk (hgd w))
  · have h := HasAdjoint.add
      (HasAdjoint.comp (Tensor.hasAdjoint_batchMatMul_right (f w)) (hga w))
      (HasAdjoint.comp (Tensor.hasAdjoint_batchMatMul_left (g w)) (hfa w))
    have e : (fun dw => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)) dw) =
        fun dw => Tensor.batchMatMul (f w) (dg w dw) + Tensor.batchMatMul (df w dw) (g w) := by
      funext dw
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dC
    simp only [hfv, hgv, hfu]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.batchMatMul.arg_a0a1.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      (f : X → R^[b, n, m]) (g : X → R^[b, m, k]) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDerivUpdate R g g'),
    HasRevFDerivUpdate R (fun w => Tensor.batchMatMul (f w) (g w))
      (fun w =>
        let' (A, df) := f' w
        let' (B, dg) := g' w
        (Tensor.batchMatMul A B, fun dC dw =>
          let dB := Tensor.batchMatMul
            (Tensor.ofFn fun sji : Fin b × Fin m × Fin n => A[sji.1, sji.2.2, sji.2.1]) dC
          let dA := Tensor.batchMatMul dC
            (Tensor.ofFn fun slj : Fin b × Fin k × Fin m => B[slj.1, slj.2.2, slj.2.1])
          let dw := dg dB dw
          let dw := df dA dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_batchMatMul (R := R) (Rs := Rs) (S := Fin b) (I := Fin n)
    (J := Fin m) (L := Fin k)
  haveI := Tensor.finiteDimensional (R := R) (Rs := Rs) (I := Fin b × Fin n × Fin k)
  have hr := fun w => Tensor.hasAdjoint_batchMatMul_right (R := R) (Rs := Rs) (L := Fin k) (f w)
  have hl := fun w => Tensor.hasAdjoint_batchMatMul_left (R := R) (Rs := Rs) (I := Fin n) (g w)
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
        fun dw => Tensor.batchMatMul (f w) (dg w dw) + Tensor.batchMatMul (df w dw) (g w) := by
      funext dw
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dC
    simp only [add_apply, ContinuousLinearMap.comp_apply, HasAdjoint.toContinuousLinearMap_apply]
  · intro w dC dw
    simp only [hfv, hgv, hfu, hgu, add_assoc, add_apply, ContinuousLinearMap.comp_apply,
      HasAdjoint.toContinuousLinearMap_apply]

end Rules

end NumLeanAD
