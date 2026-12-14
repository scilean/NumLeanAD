/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Basic
public import NumLeanAD.Rules.NumLean.SimpAttr
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The derivative rules of `x[i]`

`x ↦ x[i]` on `Tensor R I` is `R`-linear (`Tensor.linearEquivFun`) and continuous
(`Tensor.Lemmas.continuous_getElem`); its adjoint is the one-hot `dr ↦ (0 : Tensor R I).set i dr`
(`Tensor.Lemmas.inner_eq_sum_star`), and the update form writes one entry, `dx.set i (dx[i] + dr)`,
so that a sum of entries pulls back in time linear in the number of entries read, not in the size
of the tensor. The rules are `simple` rules (the shape `fun x => c … x …`, applied through the
`comp` rule, or at the component when the tensor is a component of the engine's variable, as in a
fold's packed pair) at a generic lawful real scalar `R` with `letI := rclikeOfOps R`, stated for the
direct `GetElem` instance of `Tensor` (an index `i : I`; `R^[n, m]` has `I = Fin n × Fin m`). A read
at an untyped index (`x[i, 0]`) is brought to it before the engine reads the function
(`Rules/NumLean/UntypedRead.lean`).
-/

@[expose] public section

-- The proofs put `rclikeOfOps R` in scope with `letI`, as the statements do.
set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (HasAdjoint)

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType)
open NumLean.Tensor.Lemmas (getElem_add getElem_smul getElem_zero getElem_set_eq
  getElem_set_ne setElem_eq_set continuous_getElem inner_eq_sum_star)

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {I : Type} {nI : ℕ} [IndexType I nI]

namespace Tensor

/-- `x ↦ x[i]` as a continuous linear map: `⟪eᵢ, ·⟫` with the unit one-hot `eᵢ` (`innerSL`; the
entries' lemmas would do, but the unifier spends its budget on the two `SMul` paths of
`Tensor R I`). -/
noncomputable def getElemCLM (i : I) : letI := rclikeOfOps R; Tensor R I →L[R] R :=
  letI := rclikeOfOps R
  innerSL R ((0 : Tensor R I).set i 1)

theorem getElemCLM_apply (i : I) (x : Tensor R I) :
    letI := rclikeOfOps R; getElemCLM (R := R) i x = x[i] := by
  let := IndexType.fintype I
  letI := rclikeOfOps R
  change inner R ((0 : Tensor R I).set i 1) x = x[i]
  rw [inner_eq_sum_star, Finset.sum_eq_single i]
  · rw [← setElem_eq_set _ _ _ trivial, getElem_set_eq, LawfulROps.star_eq, one_mul]
  · intro j _ hj
    rw [← setElem_eq_set _ _ _ trivial, getElem_set_ne _ _ _ _ trivial trivial (Ne.symm hj),
      getElem_zero, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem getElemCLM_coe (i : I) :
    letI := rclikeOfOps R; ⇑(getElemCLM (R := R) i) = fun x : Tensor R I => x[i] :=
  funext (getElemCLM_apply i)

theorem hasFDerivAt_getElem (i : I) (x : Tensor R I) :
    letI := rclikeOfOps R
    HasFDerivAt (𝕜 := R) (fun x : Tensor R I => x[i]) (getElemCLM (R := R) i) x := by
  letI := rclikeOfOps R
  have h := (getElemCLM (R := R) i).hasFDerivAt (x := x)
  rwa [getElemCLM_coe] at h

/-- The adjoint of `x ↦ x[i]` is the one-hot at `i`. -/
theorem hasAdjoint_getElem (i : I) :
    letI := rclikeOfOps R
    HasAdjoint R (fun x : Tensor R I => x[i]) (fun dr => (0 : Tensor R I).set i dr) := by
  let := IndexType.fintype I
  letI := rclikeOfOps R
  constructor
  intro x dr
  change inner R ((0 : Tensor R I).set i dr) x = inner R dr x[i]
  rw [inner_eq_sum_star, RCLike.inner_apply, Finset.sum_eq_single i]
  · rw [← setElem_eq_set _ _ _ trivial, getElem_set_eq, mul_comm]
    rfl
  · intro j _ hj
    rw [← setElem_eq_set _ _ _ trivial, getElem_set_ne _ _ _ _ trivial trivial (Ne.symm hj),
      getElem_zero, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The one-hot at `i` is `dr` times the unit one-hot. -/
theorem smul_set_zero_one (i : I) (dr : R) :
    letI := rclikeOfOps R
    dr • (0 : Tensor R I).set i 1 = (0 : Tensor R I).set i dr := by
  letI := rclikeOfOps R
  apply NumLean.Tensor.Lemmas.ext
  intro j
  rw [getElem_smul]
  by_cases h : j = i
  · subst h
    rw [← setElem_eq_set _ _ _ trivial, ← setElem_eq_set _ _ _ trivial, getElem_set_eq,
      getElem_set_eq, smul_eq_mul, mul_one]
  · rw [← setElem_eq_set _ _ _ trivial, ← setElem_eq_set _ _ _ trivial,
      getElem_set_ne _ _ _ _ trivial trivial (Ne.symm h),
      getElem_set_ne _ _ _ _ trivial trivial (Ne.symm h), getElem_zero, smul_zero]

/-- The one-hot added to `dx` is one entry written. -/
theorem add_set_zero (dx : Tensor R I) (i : I) (dr : R) :
    dx + (0 : Tensor R I).set i dr = dx.set i (dx[i] + dr) := by
  letI := rclikeOfOps R
  apply NumLean.Tensor.Lemmas.ext
  intro j
  rw [getElem_add]
  by_cases h : j = i
  · subst h
    rw [← setElem_eq_set _ _ _ trivial, ← setElem_eq_set _ _ _ trivial, getElem_set_eq,
      getElem_set_eq]
  · rw [← setElem_eq_set _ _ _ trivial, ← setElem_eq_set _ _ _ trivial,
      getElem_set_ne _ _ _ _ trivial trivial (Ne.symm h),
      getElem_set_ne _ _ _ _ trivial trivial (Ne.symm h), getElem_zero, add_zero]

/-- The one-hot `dr ↦ (0 : Tensor R I).set i dr` as a continuous linear map. -/
noncomputable def oneHotCLM (i : I) : letI := rclikeOfOps R; R →L[R] Tensor R I :=
  letI := rclikeOfOps R
  (ContinuousLinearMap.id R R).smulRight ((0 : Tensor R I).set i 1)

theorem oneHotCLM_apply (i : I) (dr : R) :
    letI := rclikeOfOps R; oneHotCLM (R := R) i dr = (0 : Tensor R I).set i dr := by
  letI := rclikeOfOps R
  change dr • (0 : Tensor R I).set i 1 = _
  exact smul_set_zero_one i dr

theorem hasAdjoint_getElem_oneHotCLM (i : I) :
    letI := rclikeOfOps R
    HasAdjoint R (fun x : Tensor R I => x[i]) (oneHotCLM i) := by
  let := IndexType.fintype I
  letI := rclikeOfOps R
  refine HasAdjoint.congr_adj _ _ _ (hasAdjoint_getElem i) ?_
  funext dr
  exact (oneHotCLM_apply i dr).symm

end Tensor

-- The engine seeds the pullback of `x[i]` with the accumulator `0`, so the one-hot comes out as
-- `(0 : Tensor R I).set i (0[i] + dr)`; `ops_simp` reads the entry of `0` (then `zero_add`).
attribute [ops_simp] NumLean.Tensor.Lemmas.getElem_zero

/-! ### The rules -/

@[data_synth]
theorem GetElem.getElem.arg_xs.HasFwdFDeriv_simple_rule (i : I) :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun x : Tensor R I => x[i]) (fun x dx => (x[i], dx[i])) := by
  letI := rclikeOfOps R
  refine hasFwdFDeriv_from_hasFDerivAt (df := fun _ => Tensor.getElemCLM i)
    (fun x => Tensor.hasFDerivAt_getElem i x) (fun x dx => ?_)
  rw [Tensor.getElemCLM_apply]

@[data_synth]
theorem GetElem.getElem.arg_xs.HasRevFDeriv_simple_rule (i : I) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : Tensor R I => x[i])
      (fun x => (x[i], fun dr => (0 : Tensor R I).set i dr)) := by
  letI := rclikeOfOps R
  refine ⟨fun x => rfl, fun _ => Tensor.getElemCLM i, fun x => Tensor.hasFDerivAt_getElem i x,
    fun x => ?_⟩
  rw [Tensor.getElemCLM_coe]
  exact Tensor.hasAdjoint_getElem i

@[data_synth]
theorem GetElem.getElem.arg_xs.HasRevFDerivUpdate_simple_rule (i : I) :
    letI := rclikeOfOps R
    HasRevFDerivUpdate R (fun x : Tensor R I => x[i])
      (fun x => (x[i], fun dr dx => dx.set i (dx[i] + dr))) := by
  letI := rclikeOfOps R
  refine ⟨fun x => rfl, fun _ => Tensor.getElemCLM i, fun x => Tensor.hasFDerivAt_getElem i x,
    fun _ => Tensor.oneHotCLM i, fun x => ?_, ?_⟩
  · rw [Tensor.getElemCLM_coe]
    exact Tensor.hasAdjoint_getElem_oneHotCLM i
  · intro x dr dx
    rw [Tensor.oneHotCLM_apply, Tensor.add_set_zero]

end NumLeanAD
