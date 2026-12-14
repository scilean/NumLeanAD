/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.MatVecMul
public import NumLeanAD.Rules.NumLean.GetElem
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The derivative rules of `Tensor.set`

`(x, v) ↦ x.set i v` is linear: its derivative is itself, `(dx, dv) ↦ dx.set i dv`, and its adjoint
is `dy ↦ (dy.set i 0, dy[i])` (the entry `i` of the cotangent goes to the value, the rest to the
tensor). The rules are in the `fn` form with a premise on each of `x` and `v`, at a generic lawful
real scalar `R` (`letI := rclikeOfOps R`), forward, closure and accumulating.

A loop writing entries of a tensor with `set` (`for_all … acc := acc.set i (f …)`, an in-place write
when `acc` is unshared) then differentiates entry by entry: its pullback reads `dy[i]` and clears
the entry, `dy.set i 0`, in place when the cotangent is unshared, instead of a whole-tensor rewrite
by `ofFn` per write (lstm's `writeLayer`, `docs/performance/primals.md`, 2026-11-17, E10).
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint inner_prod_def)

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType)

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {I : Type} {nI : ℕ} [IndexType I nI]

namespace Tensor

omit [ROps R] [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
theorem getElem_set_self (x : Tensor R I) (i : I) (v : R) : (x.set i v)[i] = v := by
  rw [← NumLean.Tensor.Lemmas.setElem_eq_set _ _ _ trivial, NumLean.Tensor.Lemmas.getElem_set_eq]

omit [ROps R] [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
theorem getElem_set_of_ne (x : Tensor R I) {i j : I} (v : R) (h : j ≠ i) :
    (x.set i v)[j] = x[j] := by
  rw [← NumLean.Tensor.Lemmas.setElem_eq_set _ _ _ trivial]
  exact NumLean.Tensor.Lemmas.getElem_set_ne _ _ _ _ trivial trivial (Ne.symm h)

/-- `(x, v) ↦ x.set i v` as a linear map. -/
noncomputable def setLM (i : I) : letI := rclikeOfOps R; Tensor R I × R →ₗ[R] Tensor R I :=
  letI := rclikeOfOps R
  { toFun := fun p => p.1.set i p.2
    map_add' := fun p q => by
      apply NumLean.Tensor.Lemmas.ext
      intro j
      rw [NumLean.Tensor.Lemmas.getElem_add]
      by_cases h : j = i
      · subst h
        simp only [getElem_set_self, Prod.fst_add, Prod.snd_add]
      · simp only [getElem_set_of_ne _ _ h, Prod.fst_add, NumLean.Tensor.Lemmas.getElem_add]
    map_smul' := fun c p => by
      apply NumLean.Tensor.Lemmas.ext
      intro j
      rw [NumLean.Tensor.Lemmas.getElem_smul]
      by_cases h : j = i
      · subst h
        simp only [getElem_set_self, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      · simp only [getElem_set_of_ne _ _ h, Prod.smul_fst, RingHom.id_apply,
          NumLean.Tensor.Lemmas.getElem_smul] }

/-- `(x, v) ↦ x.set i v` as a continuous linear map (finite dimension). -/
noncomputable def setL (i : I) : letI := rclikeOfOps R; Tensor R I × R →L[R] Tensor R I :=
  letI := rclikeOfOps R
  haveI := finiteDimensional (R := R) (Rs := Rs) (I := I)
  LinearMap.toContinuousLinearMap (setLM (R := R) (Rs := Rs) i)

theorem setL_apply (i : I) (p : Tensor R I × R) :
    letI := rclikeOfOps R; setL (R := R) (Rs := Rs) i p = p.1.set i p.2 := by
  letI := rclikeOfOps R
  unfold setL
  rw [LinearMap.coe_toContinuousLinearMap']
  rfl

/-- The adjoint of `(x, v) ↦ x.set i v` is `dy ↦ (dy.set i 0, dy[i])`. -/
theorem hasAdjoint_set (i : I) :
    letI := rclikeOfOps R
    HasAdjoint R (fun p : Tensor R I × R => p.1.set i p.2) (fun dy => (dy.set i 0, dy[i])) := by
  let := IndexType.fintype I
  letI := rclikeOfOps R
  classical
  constructor
  intro p dy
  rw [inner_prod_def]
  dsimp only
  rw [inner_eq_sum, inner_eq_sum, RCLike.inner_apply, conj_eq_self,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    getElem_set_self, getElem_set_self, zero_mul, zero_add]
  have e : ∑ j ∈ Finset.univ.erase i, (dy.set i 0)[j] * p.1[j] =
      ∑ j ∈ Finset.univ.erase i, dy[j] * (p.1.set i p.2)[j] := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : j ≠ i := Finset.ne_of_mem_erase hj
    rw [getElem_set_of_ne _ _ h, getElem_set_of_ne _ _ h]
  rw [e, mul_comm]
  ring

end Tensor

/-! ### The rules -/

section Rules

variable {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.set.arg_xsv.HasFwdFDeriv_rule (i : I) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → Tensor R I) (g : X → R) {f' g'}
      (hf : HasFwdFDeriv R f f') (hg : HasFwdFDeriv R g g'),
    HasFwdFDeriv R (fun x => (f x).set i (g x))
      (fun x dx =>
        let' (y, dy) := f' x dx
        let' (v, dv) := g' x dx
        (y.set i v, dy.set i dv)) := by
  letI := rclikeOfOps R
  intro _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (Tensor.setL (R := R) (Rs := Rs) i).comp ((df x).prod (dg x)))
  · intro x
    have h := (Tensor.setL (R := R) (Rs := Rs) i).hasFDerivAt.comp x ((hfd x).prodMk (hgd x))
    simpa only [Function.comp_def, Tensor.setL_apply] using h
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, Tensor.setL_apply]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.set.arg_xsv.HasRevFDeriv_rule (i : I) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → Tensor R I) (g : X → R) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDeriv R g g'),
    HasRevFDeriv R (fun x => (f x).set i (g x))
      (fun x =>
        let' (y, df) := f' x
        let' (v, dg) := g' x
        (y.set i v, fun dz =>
          let dv := dz[i]
          let dy := dz.set i 0
          let dx := dg dv
          let dx := df dy dx
          dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  refine ⟨fun x => ?_, fun x => (Tensor.setL (R := R) (Rs := Rs) i).comp ((df x).prod (dg x)),
    fun x => ?_, fun x => ?_⟩
  · simp only [hfv, hgv]
  · have h := (Tensor.setL (R := R) (Rs := Rs) i).hasFDerivAt.comp x ((hfd x).prodMk (hgd x))
    simpa only [Function.comp_def, Tensor.setL_apply] using h
  · have h := HasAdjoint.comp (Tensor.hasAdjoint_set (R := R) (Rs := Rs) i)
      (HasAdjoint.prodMk (hfa x) (hga x))
    have e : (fun dx => ((Tensor.setL (R := R) (Rs := Rs) i).comp ((df x).prod (dg x))) dx) =
        fun dx => (fun p : Tensor R I × R => p.1.set i p.2) ((fun dx => (df x dx, dg x dx)) dx) := by
      funext dx
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, Tensor.setL_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dz
    simp only [hfu, add_comm]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.set.arg_xsv.HasRevFDerivUpdate_rule (i : I) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → Tensor R I) (g : X → R) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDerivUpdate R g g'),
    HasRevFDerivUpdate R (fun x => (f x).set i (g x))
      (fun x =>
        let' (y, df) := f' x
        let' (v, dg) := g' x
        (y.set i v, fun dz dx =>
          let dv := dz[i]
          let dy := dz.set i 0
          let dx := dg dv dx
          let dx := df dy dx
          dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have h : ∀ x, HasAdjoint R ((Tensor.setL (R := R) (Rs := Rs) i).comp ((df x).prod (dg x)))
      (fun dz => df' x (dz.set i 0) + dg' x dz[i]) := fun x => by
    have h := HasAdjoint.comp (Tensor.hasAdjoint_set (R := R) (Rs := Rs) i)
      (HasAdjoint.prodMk (hfa x) (hga x))
    have e : ⇑((Tensor.setL (R := R) (Rs := Rs) i).comp ((df x).prod (dg x))) =
        fun dx => (fun p : Tensor R I × R => p.1.set i p.2) ((fun dx => (df x dx, dg x dx)) dx) := by
      funext dx
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, Tensor.setL_apply]
    rw [e]
    exact h
  refine ⟨fun x => ?_, fun x => (Tensor.setL (R := R) (Rs := Rs) i).comp ((df x).prod (dg x)),
    fun x => ?_, fun x => (h x).clm, fun x => h x, fun x dz dx => ?_⟩
  · simp only [hfv, hgv]
  · have h := (Tensor.setL (R := R) (Rs := Rs) i).hasFDerivAt.comp x ((hfd x).prodMk (hgd x))
    simpa only [Function.comp_def, Tensor.setL_apply] using h
  · simp only [hfu, hgu, HasAdjoint.clm_apply]
    abel

end Rules

end NumLeanAD
