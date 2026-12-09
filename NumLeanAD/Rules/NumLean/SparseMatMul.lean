/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.VecFwd
public import NumLeanAD.Rules.NumLean.MatMul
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

/-- A tensor over `(A × B) × C` read as one over `A × (B × C)`: the same storage. -/
theorem getElem_reindex_assoc {A B C : Type} {nA nB nC : ℕ} [IndexType A nA] [IndexType B nB]
    [IndexType C nC] (x : Tensor R ((A × B) × C)) (h : nA * nB * nC = nA * (nB * nC))
    (a : A) (b : B) (c : C) :
    (x.reindex (J := A × (B × C)) h)[(a, (b, c))] = x[((a, b), c)] := by
  rw [NumLean.Tensor.Lemmas.getElem_reindex]
  congr 1
  conv => rhs; rw [← IndexType.fromFin_toFin ((a, b), c)]
  congr 1
  ext
  simp only [IndexType.toFin, Fin.val_cast]
  ring

/-- A tensor over `A × (B × C)` read as one over `(A × B) × C`. -/
theorem getElem_reindex_assoc' {A B C : Type} {nA nB nC : ℕ} [IndexType A nA] [IndexType B nB]
    [IndexType C nC] (x : Tensor R (A × (B × C))) (h : nA * (nB * nC) = nA * nB * nC)
    (a : A) (b : B) (c : C) :
    (x.reindex (J := (A × B) × C) h)[((a, b), c)] = x[(a, (b, c))] := by
  rw [NumLean.Tensor.Lemmas.getElem_reindex]
  congr 1
  conv => rhs; rw [← IndexType.fromFin_toFin (a, (b, c))]
  congr 1
  ext
  simp only [IndexType.toFin, Fin.val_cast]
  ring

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
/-- `A *ᵥ g x` with a constant sparse `A` in vectorized forward mode: the batch
`((J × Fin l) × M)` read as the matrix `J × (Fin l × M)` (the same storage), one product with
`l · nM` columns, read back as `((I × Fin l) × M)`. -/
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
        (A *ᵥ B, (A *ᵥ dB.reindex (J := J × (Fin l × M)) (Nat.mul_assoc _ _ _)).reindex
          (J := (I × Fin l) × M) (Nat.mul_assoc _ _ _).symm)) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ g g' hg
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R ((I × Fin l) × M))
    (df := fun w => (Tensor.sparseMatMulL (R := R) (Rs := Rs) A).comp (dg w))
    (fun w => (Tensor.hasFDerivAt_sparseMatMul A (g w)).comp w (hgd w))
    (fun w dW => ?_) (fun w dW q => ?_)
  · show A *ᵥ (g' w dW).1 = A *ᵥ g w
    rw [hgv]
  · rw [ContinuousLinearMap.comp_apply, hgc, Tensor.sparseMatMulL_apply]
    let := IndexType.fintype J
    ext ⟨i, c⟩
    simp only [col_tensor, NumLean.Tensor.Lemmas.getElem_ofFn, Tensor.getElem_reindex_assoc',
      SparseMatrix.Lemmas.getElem_matMul, Tensor.getElem_reindex_assoc]

set_option linter.unusedVariables false in
/-- `A *ᵥ g x` with a constant dense `A` in vectorized forward mode: one product with the batch
read as a matrix, as for a sparse `A` (`matMul` takes any column index type). Preferred to
`Tensor.matMul.arg_a0a1.HasVecFwdFDeriv_rule`, which makes one product per tangent. -/
@[data_synth 1100]
theorem Tensor.matMul.arg_a1.HasVecFwdFDeriv_rule {n m : ℕ} (A : R^[n, m]) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI]
      [VecTangent R M X XI] (g : X → R^[m, l])
      {g' : X → XI → R^[m, l] × Tensor R ((Fin m × Fin l) × M)}
      (hg : HasVecFwdFDeriv R M g g'),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R ((Fin n × Fin l) × M)) (fun w => A *ᵥ g w)
      (fun w dW =>
        let' (B, dB) := g' w dW
        (A *ᵥ B, (A *ᵥ dB.reindex (J := Fin m × (Fin l × M)) (Nat.mul_assoc _ _ _)).reindex
          (J := (Fin n × Fin l) × M) (Nat.mul_assoc _ _ _).symm)) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ g g' hg
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_matMul (R := R) (Rs := Rs) (I := Fin n) (J := Fin m)
    (L := Fin l)
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R ((Fin n × Fin l) × M))
    (df := fun w => (hB.deriv (A, g w)).comp ((0 : X →L[R] R^[n, m]).prod (dg w)))
    (fun w => (hB.hasFDerivAt (A, g w)).comp w ((hasFDerivAt_const A w).prodMk (hgd w)))
    (fun w dW => ?_) (fun w dW q => ?_)
  · show A *ᵥ (g' w dW).1 = A *ᵥ g w
    rw [hgv]
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply, hgc]
    ext ⟨i, c⟩
    simp only [col_tensor, NumLean.Tensor.Lemmas.getElem_ofFn, Tensor.getElem_reindex_assoc',
      NumLean.Tensor.Lemmas.getElem_matMul, Tensor.getElem_reindex_assoc,
      ContinuousLinearMap.zero_apply, Tensor.matMul_zero_left, NumLean.Tensor.Lemmas.getElem_add,
      NumLean.Tensor.Lemmas.getElem_zero, add_zero]

end Rules

end NumLeanAD
