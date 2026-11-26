module

public import NumLeanAD.Rules.NumLean.VecFwd
public import NumLean.Sparse.LinAlg
public import NumLean.Sparse.LinAlgLemmas
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
meta import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr

/-!
# The derivative rules of a sparse matrix times a dense one

`A *ᵥ B` for a sparse `A : SparseMatrix o R I J` (NumLean's CSR or CSC matrix, `NumLean/Sparse/`)
and a dense `B : R^[J, L]` (`SparseMatrix.matMul`, entry `(i, l)` the sum of `v * B[j, l]` over the
stored entries of row `i`, `getElem_matMul`). The rules take `A` as a constant, data of the program
(a mesh, the skinning weights of `ht`), and differentiate in `B`: `B ↦ A *ᵥ B` is linear
(`sparseMatMulL`, continuous in finite dimension), so the forward derivative is `A *ᵥ dB` and the
vectorized one `A *ᵥ` each tangent of the batch. Only the forward relations: the pullback would be
`Aᵀ *ᵥ dY`, a transpose of the pattern per call (`SparseMatrix.transpose`), not needed yet.
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType SparseMatrix)
open scoped NumLean
open VecTangent

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
  {I J L M : Type} {nI nJ nL nM : ℕ} [IndexType I nI] [IndexType J nJ] [IndexType L nL]
  [IndexType M nM] {o : SparseMatrix.Orientation}

namespace Tensor

/-- `B ↦ A *ᵥ B` for a sparse `A`, as a linear map. -/
noncomputable def sparseMatMulₗ (A : SparseMatrix o R I J) :
    letI := rclikeOfOps R
    Tensor R (J × L) →ₗ[R] Tensor R (I × L) :=
  letI := rclikeOfOps R
  { toFun := fun B => A *ᵥ B
    map_add' := fun B C => by
      let := IndexType.fintype J
      ext ⟨i, l⟩
      simp only [SparseMatrix.Lemmas.getElem_matMul, NumLean.Tensor.Lemmas.getElem_add, mul_add,
        Finset.sum_add_distrib]
    map_smul' := fun c B => by
      let := IndexType.fintype J
      ext ⟨i, l⟩
      simp only [SparseMatrix.Lemmas.getElem_matMul, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul,
        RingHom.id_apply, Finset.mul_sum, mul_left_comm] }

/-- `B ↦ A *ᵥ B` as a continuous linear map (finite dimension). -/
noncomputable def sparseMatMulL (A : SparseMatrix o R I J) :
    letI := rclikeOfOps R
    Tensor R (J × L) →L[R] Tensor R (I × L) :=
  letI := rclikeOfOps R
  haveI := finiteDimensional (R := R) (Rs := Rs) (I := J × L)
  LinearMap.toContinuousLinearMap (sparseMatMulₗ (R := R) (Rs := Rs) (L := L) A)

theorem sparseMatMulL_apply (A : SparseMatrix o R I J) (B : Tensor R (J × L)) :
    letI := rclikeOfOps R
    sparseMatMulL (R := R) (Rs := Rs) A B = A *ᵥ B := rfl

theorem hasFDerivAt_sparseMatMul (A : SparseMatrix o R I J) (B : Tensor R (J × L)) :
    letI := rclikeOfOps R
    HasFDerivAt (fun B : Tensor R (J × L) => A *ᵥ B) (sparseMatMulL (R := R) (Rs := Rs) A) B := by
  letI := rclikeOfOps R
  exact (sparseMatMulL (R := R) (Rs := Rs) (L := L) A).hasFDerivAt

/-- The zero law on emit: `A *ᵥ 0 = 0`. -/
@[data_synth_simp]
theorem sparseMatMul_zero_right (A : SparseMatrix o R I J) : A *ᵥ (0 : Tensor R (J × L)) = 0 := by
  letI := rclikeOfOps R
  exact (sparseMatMulₗ (R := R) (Rs := Rs) (L := L) A).map_zero

end Tensor

/-! ### The rules -/

section Rules

-- the columns are `Fin l`: the rule compiler sees an index type's `IndexType` instance only where
-- it is a variable of the pattern, and `IndexType L` of a generic `L` would occur only inside the
-- instance of `J × L` (a hole of the pattern)
variable {X : Type*} [NormedAddCommGroup X] {l : ℕ}

set_option linter.unusedVariables false in
/-- `A *ᵥ g x` with a constant sparse `A`: the tangent `A *ᵥ dB`. -/
@[data_synth]
theorem SparseMatrix.matMul.arg_B.HasFwdFDeriv_rule (A : SparseMatrix o R I J) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (g : X → Tensor R (J × Fin l)) {g'} (hg : HasFwdFDeriv R g g'),
    HasFwdFDeriv R (fun w => A *ᵥ g w)
      (fun w dw =>
        let' (B, dB) := g' w dw
        (A *ᵥ B, A *ᵥ dB)) := by
  letI := rclikeOfOps R
  intro _ g g' hg
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun w => (Tensor.sparseMatMulL (R := R) (Rs := Rs) A).comp (dg w))
  · intro w
    exact (Tensor.hasFDerivAt_sparseMatMul A (g w)).comp w (hgd w)
  · intro w dw
    simp only [hgv, ← hgd', ContinuousLinearMap.comp_apply, Tensor.sparseMatMulL_apply]

set_option linter.unusedVariables false in
/-- `A *ᵥ g x` with a constant sparse `A` in vectorized forward mode: `A *ᵥ` each tangent of the
batch, the columns assembled by `ofCols`. -/
@[data_synth]
theorem SparseMatrix.matMul.arg_B.HasVecFwdFDeriv_rule (A : SparseMatrix o R I J) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI]
      [VecTangent R M X XI] (g : X → Tensor R (J × Fin l))
      {g' : X → XI → Tensor R (J × Fin l) × Tensor R ((J × Fin l) × M)}
      (hg : HasVecFwdFDeriv R M g g'),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R ((I × Fin l) × M)) (fun w => A *ᵥ g w)
      (fun w dW =>
        let' (B, dB) := g' w dW
        (A *ᵥ B, ofCols (K := R) (X := Tensor R (I × Fin l)) fun q : M =>
          A *ᵥ col (K := R) (X := Tensor R (J × Fin l)) dB q)) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ g g' hg
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R ((I × Fin l) × M))
    (df := fun w => (Tensor.sparseMatMulL (R := R) (Rs := Rs) A).comp (dg w))
    (fun w => (Tensor.hasFDerivAt_sparseMatMul A (g w)).comp w (hgd w))
    (fun w dW => ?_) (fun w dW q => ?_)
  · show A *ᵥ (g' w dW).1 = A *ᵥ g w
    rw [hgv]
  · rw [col_ofCols, ContinuousLinearMap.comp_apply, hgc, Tensor.sparseMatMulL_apply]

end Rules

end NumLeanAD
