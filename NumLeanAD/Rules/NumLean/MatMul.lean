/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.MatVecMul
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
meta import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr

/-!
# The derivative rules of `Tensor.matMul`

`A *ᵥ B` (`matMul`, `(A *ᵥ B)[i, l] = ∑ j, A[i, j] * B[j, l]`) is `R`-bilinear in `(A, B)` and
bounded by finite dimension, as `matVecMul` (`Rules/MatVecMul.lean`), with the derivative
`(dA, dB) ↦ A *ᵥ dB + dA *ᵥ B`. Its adjoint is `dC ↦ (dC *ᵥ Bᵀ, Aᵀ *ᵥ dC)`: two `matMul`s of a
transpose. NumLean has no `Tensor.transpose` (a NumLean gap), so the transposes are
copies by `Tensor.ofFn fun ji => A[ji.2, ji.1]`. The rules have the shape of
`Tensor.matVecMul.arg_a0a1.*`.

The facts are stated over general index types `I`, `J`, `L`; the rules over `R^[n, m]` and
`R^[m, k]`. Over `Tensor R (I × J)` and `Tensor R (J × L)` the rule compiler (`Rule.lean`,
`compileHead`) does not see the `IndexType` instances of `I`, `J`, `L`: each occurs only inside
`IndexType.instProd`, an instance argument of the types, which the matcher holes; `matVecMul`'s
rules are generic because `Tensor R J` and `Tensor R I` carry their instances bare.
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
  {I J L : Type} {nI nJ nL : ℕ} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

namespace Tensor

/-! ### `matMul` is bounded bilinear, and its adjoints -/

/-- `(A, B) ↦ A *ᵥ B` as a bilinear map. -/
noncomputable def matMulₗ :
    letI := rclikeOfOps R
    Tensor R (I × J) →ₗ[R] Tensor R (J × L) →ₗ[R] Tensor R (I × L) :=
  letI := rclikeOfOps R
  LinearMap.mk₂ R (fun A B => A *ᵥ B)
    (fun A A' B => by
      let := IndexType.fintype J
      ext ⟨i, l⟩
      simp only [NumLean.Tensor.Lemmas.getElem_matMul, NumLean.Tensor.Lemmas.getElem_add, add_mul,
        Finset.sum_add_distrib])
    (fun c A B => by
      let := IndexType.fintype J
      ext ⟨i, l⟩
      simp only [NumLean.Tensor.Lemmas.getElem_matMul, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul,
        Finset.mul_sum, mul_assoc])
    (fun A B B' => by
      let := IndexType.fintype J
      ext ⟨i, l⟩
      simp only [NumLean.Tensor.Lemmas.getElem_matMul, NumLean.Tensor.Lemmas.getElem_add, mul_add,
        Finset.sum_add_distrib])
    (fun c A B => by
      let := IndexType.fintype J
      ext ⟨i, l⟩
      simp only [NumLean.Tensor.Lemmas.getElem_matMul, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul,
        Finset.mul_sum, mul_left_comm])

/-- `(A, B) ↦ A *ᵥ B` is a bounded bilinear map: `matMulₗ` out of finite-dimensional tensors
(`LinearMap.isBoundedBilinearMap_of_finiteDimensional`). -/
theorem isBoundedBilinearMap_matMul :
    letI := rclikeOfOps R
    IsBoundedBilinearMap R (fun p : Tensor R (I × J) × Tensor R (J × L) => p.1 *ᵥ p.2) := by
  letI := rclikeOfOps R
  haveI := finiteDimensional (R := R) (Rs := Rs) (I := I × J)
  haveI := finiteDimensional (R := R) (Rs := Rs) (I := J × L)
  exact LinearMap.isBoundedBilinearMap_of_finiteDimensional
    (matMulₗ (R := R) (Rs := Rs) (I := I) (J := J) (L := L))

/-- The adjoint of `B ↦ A *ᵥ B` is `dC ↦ Aᵀ *ᵥ dC`. -/
theorem hasAdjoint_matMul_right (A : Tensor R (I × J)) :
    letI := rclikeOfOps R
    HasAdjoint R (fun B : Tensor R (J × L) => A *ᵥ B)
      (fun dC => (Tensor.ofFn fun ji : J × I => A[ji.2, ji.1]) *ᵥ dC) := by
  letI := rclikeOfOps R
  let := IndexType.fintype I
  let := IndexType.fintype J
  let := IndexType.fintype L
  constructor
  intro B dC
  simp only [inner_eq_sum, Fintype.sum_prod_type, NumLean.Tensor.Lemmas.getElem_matMul,
    NumLean.Tensor.Lemmas.getElem_ofFn, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The adjoint of `A ↦ A *ᵥ B` is `dC ↦ dC *ᵥ Bᵀ`. -/
theorem hasAdjoint_matMul_left (B : Tensor R (J × L)) :
    letI := rclikeOfOps R
    HasAdjoint R (fun A : Tensor R (I × J) => A *ᵥ B)
      (fun dC => dC *ᵥ (Tensor.ofFn fun lj : L × J => B[lj.2, lj.1])) := by
  letI := rclikeOfOps R
  let := IndexType.fintype I
  let := IndexType.fintype J
  let := IndexType.fintype L
  constructor
  intro A dC
  simp only [inner_eq_sum, Fintype.sum_prod_type, NumLean.Tensor.Lemmas.getElem_matMul,
    NumLean.Tensor.Lemmas.getElem_ofFn, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Zero operands

The tangent of a constant operand is `0`, so forward mode emits `A *ᵥ 0` and `0 *ᵥ B`; these are
`@[data_synth_simp]`, applied as the derivative is emitted. They hold at a lawful scalar only
(at `Float`, `0 * ∞` is `NaN`) and belong in NumLean's Lawful tier (a NumLean
gap). -/

@[data_synth_simp]
theorem matMul_zero_right (A : Tensor R (I × J)) : A *ᵥ (0 : Tensor R (J × L)) = 0 := by
  letI := rclikeOfOps R
  exact (matMulₗ (L := L) A).map_zero

@[data_synth_simp]
theorem matMul_zero_left (B : Tensor R (J × L)) : (0 : Tensor R (I × J)) *ᵥ B = 0 := by
  letI := rclikeOfOps R
  exact LinearMap.map_zero₂ (matMulₗ (I := I)) B

end Tensor

/-! ### The rules -/

section Rules

variable {X : Type*} [NormedAddCommGroup X] {n m k : ℕ}

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.matMul.arg_a0a1.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → R^[n, m]) (g : X → R^[m, k]) {f' g'}
      (hf : HasFwdFDeriv R f f') (hg : HasFwdFDeriv R g g'),
    HasFwdFDeriv R (fun w => (f w) *ᵥ (g w))
      (fun w dw =>
        let' (A, dA) := f' w dw
        let' (B, dB) := g' w dw
        (A *ᵥ B, A *ᵥ dB + dA *ᵥ B)) := by
  letI := rclikeOfOps R
  intro _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_matMul (R := R) (Rs := Rs) (I := Fin n) (J := Fin m)
    (L := Fin k)
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun w => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)))
  · intro w
    exact (hB.hasFDerivAt (f w, g w)).comp w ((hfd w).prodMk (hgd w))
  · intro w dw
    simp only [hfv, hgv, ← hfd', ← hgd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hB.deriv_apply]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.matMul.arg_a0a1.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      (f : X → R^[n, m]) (g : X → R^[m, k]) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDeriv R g g'),
    HasRevFDeriv R (fun w => (f w) *ᵥ (g w))
      (fun w =>
        let' (A, df) := f' w
        let' (B, dg) := g' w
        (A *ᵥ B, fun dC =>
          let dB := (Tensor.ofFn fun ji : Fin m × Fin n => A[ji.2, ji.1]) *ᵥ dC
          let dA := dC *ᵥ (Tensor.ofFn fun lj : Fin k × Fin m => B[lj.2, lj.1])
          let dw := dg dB
          let dw := df dA dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_matMul (R := R) (Rs := Rs) (I := Fin n) (J := Fin m)
    (L := Fin k)
  refine ⟨fun w => ?_, fun w => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)),
    fun w => ?_, fun w => ?_⟩
  · simp only [hfv, hgv]
  · exact (hB.hasFDerivAt (f w, g w)).comp w ((hfd w).prodMk (hgd w))
  · have h := HasAdjoint.add
      (HasAdjoint.comp (Tensor.hasAdjoint_matMul_right (f w)) (hga w))
      (HasAdjoint.comp (Tensor.hasAdjoint_matMul_left (g w)) (hfa w))
    have e : (fun dw => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)) dw) =
        fun dw => (f w) *ᵥ (dg w dw) + (df w dw) *ᵥ (g w) := by
      funext dw
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dC
    simp only [hfv, hgv, hfu]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.matMul.arg_a0a1.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      (f : X → R^[n, m]) (g : X → R^[m, k]) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDerivUpdate R g g'),
    HasRevFDerivUpdate R (fun w => (f w) *ᵥ (g w))
      (fun w =>
        let' (A, df) := f' w
        let' (B, dg) := g' w
        (A *ᵥ B, fun dC dw =>
          let dB := (Tensor.ofFn fun ji : Fin m × Fin n => A[ji.2, ji.1]) *ᵥ dC
          let dA := dC *ᵥ (Tensor.ofFn fun lj : Fin k × Fin m => B[lj.2, lj.1])
          let dw := dg dB dw
          let dw := df dA dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_matMul (R := R) (Rs := Rs) (I := Fin n) (J := Fin m)
    (L := Fin k)
  haveI := Tensor.finiteDimensional (R := R) (Rs := Rs) (I := Fin n × Fin k)
  have hr := fun w => Tensor.hasAdjoint_matMul_right (R := R) (Rs := Rs) (L := Fin k) (f w)
  have hl := fun w => Tensor.hasAdjoint_matMul_left (R := R) (Rs := Rs) (I := Fin n) (g w)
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
    funext dC
    simp only [add_apply, ContinuousLinearMap.comp_apply, HasAdjoint.toContinuousLinearMap_apply]
  · intro w dC dw
    simp only [hfv, hgv, hfu, hgu, add_assoc, add_apply, ContinuousLinearMap.comp_apply,
      HasAdjoint.toContinuousLinearMap_apply]

end Rules

section RulesBlockCols

/-! The same rules with the columns `Fin a × Fin b` (a block of `a` matrices of `b` columns side
by side, gmm's `x *ᵥ W`): the rule compiler needs the column index types bare (E40). -/

variable {X : Type*} [NormedAddCommGroup X] {n m a b : ℕ}

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.matMul.arg_a0a1.blockCols.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → R^[n, m]) (g : X → Tensor R (Fin m × (Fin a × Fin b))) {f' g'}
      (hf : HasFwdFDeriv R f f') (hg : HasFwdFDeriv R g g'),
    HasFwdFDeriv R (fun w => (f w) *ᵥ (g w))
      (fun w dw =>
        let' (A, dA) := f' w dw
        let' (B, dB) := g' w dw
        (A *ᵥ B, A *ᵥ dB + dA *ᵥ B)) := by
  letI := rclikeOfOps R
  intro _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_matMul (R := R) (Rs := Rs) (I := Fin n) (J := Fin m)
    (L := Fin a × Fin b)
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun w => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)))
  · intro w
    exact (hB.hasFDerivAt (f w, g w)).comp w ((hfd w).prodMk (hgd w))
  · intro w dw
    simp only [hfv, hgv, ← hfd', ← hgd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hB.deriv_apply]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.matMul.arg_a0a1.blockCols.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      (f : X → R^[n, m]) (g : X → Tensor R (Fin m × (Fin a × Fin b))) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDeriv R g g'),
    HasRevFDeriv R (fun w => (f w) *ᵥ (g w))
      (fun w =>
        let' (A, df) := f' w
        let' (B, dg) := g' w
        (A *ᵥ B, fun dC =>
          let dB := (Tensor.ofFn fun ji : Fin m × Fin n => A[ji.2, ji.1]) *ᵥ dC
          let dA := dC *ᵥ (Tensor.ofFn fun lj : (Fin a × Fin b) × Fin m => B[lj.2, lj.1])
          let dw := dg dB
          let dw := df dA dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_matMul (R := R) (Rs := Rs) (I := Fin n) (J := Fin m)
    (L := Fin a × Fin b)
  refine ⟨fun w => ?_, fun w => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)),
    fun w => ?_, fun w => ?_⟩
  · simp only [hfv, hgv]
  · exact (hB.hasFDerivAt (f w, g w)).comp w ((hfd w).prodMk (hgd w))
  · have h := HasAdjoint.add
      (HasAdjoint.comp (Tensor.hasAdjoint_matMul_right (f w)) (hga w))
      (HasAdjoint.comp (Tensor.hasAdjoint_matMul_left (g w)) (hfa w))
    have e : (fun dw => (hB.deriv (f w, g w)).comp ((df w).prod (dg w)) dw) =
        fun dw => (f w) *ᵥ (dg w dw) + (df w dw) *ᵥ (g w) := by
      funext dw
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dC
    simp only [hfv, hgv, hfu]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.matMul.arg_a0a1.blockCols.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X]
      (f : X → R^[n, m]) (g : X → Tensor R (Fin m × (Fin a × Fin b))) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDerivUpdate R g g'),
    HasRevFDerivUpdate R (fun w => (f w) *ᵥ (g w))
      (fun w =>
        let' (A, df) := f' w
        let' (B, dg) := g' w
        (A *ᵥ B, fun dC dw =>
          let dB := (Tensor.ofFn fun ji : Fin m × Fin n => A[ji.2, ji.1]) *ᵥ dC
          let dA := dC *ᵥ (Tensor.ofFn fun lj : (Fin a × Fin b) × Fin m => B[lj.2, lj.1])
          let dw := dg dB dw
          let dw := df dA dw
          dw)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_matMul (R := R) (Rs := Rs) (I := Fin n) (J := Fin m)
    (L := Fin a × Fin b)
  haveI := Tensor.finiteDimensional (R := R) (Rs := Rs) (I := Fin n × (Fin a × Fin b))
  have hr := fun w => Tensor.hasAdjoint_matMul_right (R := R) (Rs := Rs) (L := Fin a × Fin b) (f w)
  have hl := fun w => Tensor.hasAdjoint_matMul_left (R := R) (Rs := Rs) (I := Fin n) (g w)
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
    funext dC
    simp only [add_apply, ContinuousLinearMap.comp_apply, HasAdjoint.toContinuousLinearMap_apply]
  · intro w dC dw
    simp only [hfv, hgv, hfu, hgu, add_assoc, add_apply, ContinuousLinearMap.comp_apply,
      HasAdjoint.toContinuousLinearMap_apply]

end RulesBlockCols

end NumLeanAD
