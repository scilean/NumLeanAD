/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Basic
public import NumLeanAD.Rules.NumLean.MatVecMul
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The derivative rules of `Tensor.ofFn`

`Tensor.ofFn : (I → R) → Tensor R I` is `R`-linear (`Tensor.linearEquivFun.symm`) and continuous
(finite dimension: `ofFnCLM`), and its adjoint reads the entries back, `dy ↦ fun i => dy[i]`
(`hasAdjoint_ofFn`: `⟪dy, ofFn f⟫ = ∑ i, dy[i] * f i = ⟪fun i => dy[i], f⟫` for NumLeanAD's
`AdjointSpace R (I → R)`, `inner_pi_def`); so `fun x => Tensor.ofFn (fun i => f x i)` has the
derivative of `fun x i => f x i` (the `pi_rule`, whose premise is per entry) read into a tensor.
The rules are stated in the `pi_rule`'s shape, with a premise `∀ i, HasRevFDerivUpdate R
(fun x => f x i) (f' i)`, and the pullback accumulates the entries' pullbacks in a fold, as the
`pi_rule` does; the proofs compose `ofFnCLM` with `ContinuousLinearMap.pi` of the entries'
derivatives, as the `pi_rule`'s proof does, and the fold is the sum of the entries' pullbacks by
`Fin.foldl_add_eq_add_sum'`.

The default reverse rules recompute `f' i x` in the pullback's fold, which is cheap for the small
entries of most evals. A program whose entries are expensive stores their tapes with the stack rule
(`Tape/OfFn.lean`, opt-in), rather than a closure per entry, which was slower (E15).
-/

@[expose] public section

-- The proofs put `rclikeOfOps R` in scope with `letI`, as the statements do.
set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint inner_pi_def)

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType)

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {I : Type} {nI : ℕ} [IndexType I nI] {n : ℕ}
  {X : Type*} [NormedAddCommGroup X]

namespace Tensor

/-! ### `ofFn` as a continuous linear map, and its adjoint -/

/-- `Tensor.ofFn` as a continuous linear map `(I → R) →L[R] Tensor R I`: the linear map
`linearEquivFun.symm` out of the finite-dimensional `I → R`
(`LinearMap.toContinuousLinearMap`). -/
noncomputable def ofFnCLM : letI := rclikeOfOps R; (I → R) →L[R] Tensor R I :=
  letI := rclikeOfOps R
  LinearMap.toContinuousLinearMap
    (NumLean.Tensor.linearEquivFun (K := R) (X := R) (I := I)).symm.toLinearMap

theorem ofFnCLM_apply (f : I → R) :
    letI := rclikeOfOps R; ofFnCLM (R := R) (Rs := Rs) f = Tensor.ofFn f := rfl

theorem ofFnCLM_coe :
    letI := rclikeOfOps R
    ⇑(ofFnCLM (R := R) (Rs := Rs) (I := I)) = fun f : I → R => Tensor.ofFn f := rfl

/-- The adjoint of `Tensor.ofFn` reads the entries back. -/
theorem hasAdjoint_ofFn [Fintype I] :
    letI := rclikeOfOps R
    HasAdjoint R (fun f : I → R => (Tensor.ofFn f : Tensor R I)) (fun dy => fun i => dy[i]) := by
  letI := rclikeOfOps R
  constructor
  intro f dy
  rw [inner_pi_def, inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, conj_eq_self, NumLean.Tensor.Lemmas.getElem_ofFn, mul_comm]

end Tensor

/-! ### The rules -/

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.ofFn.arg_f.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → Fin n → R) {f' : Fin n → X → X → R × R}
      (hf : ∀ i, HasFwdFDeriv R (fun x => f x i) (f' i)),
    HasFwdFDeriv R (fun x => Tensor.ofFn (fun i => f x i))
      (fun x dx =>
        (Tensor.ofFn (fun i => (f' i x dx).1), Tensor.ofFn (fun i => (f' i x dx).2))) := by
  letI := rclikeOfOps R
  intro _ f f' hf
  have hv : ∀ i x dx, (f' i x dx).1 = f x i := fun i => (hf i).val
  choose df hdf hdf' using fun i => (hf i).deriv
  refine hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (Tensor.ofFnCLM (R := R) (Rs := Rs)).comp
      (ContinuousLinearMap.pi fun i => df i x))
    (fun x => ?_) (fun x dx => ?_)
  · have h : HasFDerivAt (fun x => Tensor.ofFnCLM (R := R) (Rs := Rs) (fun i => f x i))
        ((Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x)) x := by
      refine (Tensor.ofFnCLM (R := R) (Rs := Rs)).hasFDerivAt.comp x ?_
      refine hasFDerivAt_pi'.2 fun i => ?_
      rw [ContinuousLinearMap.proj_pi]
      exact hdf i x
    simpa only [Tensor.ofFnCLM_apply] using h
  · simp only [hv, ContinuousLinearMap.comp_apply, Tensor.ofFnCLM_apply]
    congr 1
    refine congrArg Tensor.ofFn (funext fun i => ?_)
    rw [ContinuousLinearMap.pi_apply, hdf']

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.ofFn.arg_f.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → Fin n → R)
      {f' : Fin n → X → R × (R → X → X)}
      (hf : ∀ i, HasRevFDerivUpdate R (fun x => f x i) (f' i)),
    HasRevFDeriv R (fun x => Tensor.ofFn (fun i => f x i))
      (fun x =>
        (Tensor.ofFn (fun i => (f' i x).1), fun dy =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dyi := dy[i]
            df' dyi dx) (0 : X))) := by
  letI := rclikeOfOps R
  intro _ _ _ f f' hf
  have hv : ∀ i x, (f' i x).1 = f x i := fun i => (hf i).val
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  refine ⟨fun x => ?_, fun x =>
    (Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x),
    fun x => ?_, fun x => ?_⟩
  · simp only [hv]
  · have h : HasFDerivAt (fun x => Tensor.ofFnCLM (R := R) (Rs := Rs) (fun i => f x i))
        ((Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x)) x := by
      refine (Tensor.ofFnCLM (R := R) (Rs := Rs)).hasFDerivAt.comp x ?_
      refine hasFDerivAt_pi'.2 fun i => ?_
      rw [ContinuousLinearMap.proj_pi]
      exact hdf i x
    simpa only [Tensor.ofFnCLM_apply] using h
  · have h : HasAdjoint R
        (fun dx => ((Tensor.ofFnCLM (R := R) (Rs := Rs)).comp
          (ContinuousLinearMap.pi fun i => df i x)) dx)
        (fun dy => ∑ i, df' i x dy[i]) := by
      constructor
      intro dx dy
      rw [AdjointSpace.sum_inner, ContinuousLinearMap.comp_apply, Tensor.ofFnCLM_apply, Tensor.inner_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hda i x).adjoint_inner_left dx dy[i], NumLean.Tensor.Lemmas.getElem_ofFn,
        ContinuousLinearMap.pi_apply, RCLike.inner_apply, conj_eq_self, mul_comm]
    refine HasAdjoint.congr_adj _ _ _ h ?_
    funext dy
    simp only [hdu, Fin.foldl_add_eq_add_sum', zero_add]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.ofFn.arg_f.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → Fin n → R)
      {f' : Fin n → X → R × (R → X → X)}
      (hf : ∀ i, HasRevFDerivUpdate R (fun x => f x i) (f' i)),
    HasRevFDerivUpdate R (fun x => Tensor.ofFn (fun i => f x i))
      (fun x =>
        (Tensor.ofFn (fun i => (f' i x).1), fun dy dx =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dyi := dy[i]
            df' dyi dx) dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ f f' hf
  have hv : ∀ i x, (f' i x).1 = f x i := fun i => (hf i).val
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  have h : ∀ x, HasAdjoint R
      ((Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x))
      (fun dy => ∑ i, df' i x dy[i]) := by
    intro x
    constructor
    intro dx dy
    rw [AdjointSpace.sum_inner, ContinuousLinearMap.comp_apply, Tensor.ofFnCLM_apply, Tensor.inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hda i x).adjoint_inner_left dx dy[i], NumLean.Tensor.Lemmas.getElem_ofFn,
      ContinuousLinearMap.pi_apply, RCLike.inner_apply, conj_eq_self, mul_comm]
  refine ⟨fun x => ?_, fun x =>
    (Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x),
    fun x => ?_, fun x => (h x).clm, fun x => h x, fun x dy dx => ?_⟩
  · simp only [hv]
  · have h : HasFDerivAt (fun x => Tensor.ofFnCLM (R := R) (Rs := Rs) (fun i => f x i))
        ((Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x)) x := by
      refine (Tensor.ofFnCLM (R := R) (Rs := Rs)).hasFDerivAt.comp x ?_
      refine hasFDerivAt_pi'.2 fun i => ?_
      rw [ContinuousLinearMap.proj_pi]
      exact hdf i x
    simpa only [Tensor.ofFnCLM_apply] using h
  · simp only [HasAdjoint.clm_apply, hdu, Fin.foldl_add_eq_add_sum']

/-! ### Any index type

The same rules at an index type `I ≃ Fin nI` (`IndexType I nI`: a matrix `R^[k, d]` has
`I = Fin k × Fin d`), at a lower priority so that the `Fin n` rules above, whose pullbacks read
`dy[i]` with no `fromFin`, keep serving vectors. The pullback's fold runs over `Fin nI` and
accumulates the pullback of the entry `fromFin j`; `IndexType.sum_fromFin` turns the fold's sum into
the sum over `I`. -/

set_option linter.unusedVariables false in
@[data_synth 900]
theorem Tensor.ofFn.arg_f.HasFwdFDeriv_index_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → I → R) {f' : I → X → X → R × R}
      (hf : ∀ i, HasFwdFDeriv R (fun x => f x i) (f' i)),
    HasFwdFDeriv R (fun x => Tensor.ofFn (fun i => f x i))
      (fun x dx =>
        (Tensor.ofFn (fun i => (f' i x dx).1), Tensor.ofFn (fun i => (f' i x dx).2))) := by
  letI := rclikeOfOps R
  let := IndexType.fintype I
  intro _ f f' hf
  have hv : ∀ i x dx, (f' i x dx).1 = f x i := fun i => (hf i).val
  choose df hdf hdf' using fun i => (hf i).deriv
  refine hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (Tensor.ofFnCLM (R := R) (Rs := Rs)).comp
      (ContinuousLinearMap.pi fun i => df i x))
    (fun x => ?_) (fun x dx => ?_)
  · have h : HasFDerivAt (fun x => Tensor.ofFnCLM (R := R) (Rs := Rs) (fun i => f x i))
        ((Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x)) x := by
      refine (Tensor.ofFnCLM (R := R) (Rs := Rs)).hasFDerivAt.comp x ?_
      refine hasFDerivAt_pi'.2 fun i => ?_
      rw [ContinuousLinearMap.proj_pi]
      exact hdf i x
    simpa only [Tensor.ofFnCLM_apply] using h
  · simp only [hv, ContinuousLinearMap.comp_apply, Tensor.ofFnCLM_apply]
    congr 1
    refine congrArg Tensor.ofFn (funext fun i => ?_)
    rw [ContinuousLinearMap.pi_apply, hdf']

set_option linter.unusedVariables false in
@[data_synth 900]
theorem Tensor.ofFn.arg_f.HasRevFDeriv_index_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → I → R)
      {f' : I → X → R × (R → X → X)}
      (hf : ∀ i, HasRevFDerivUpdate R (fun x => f x i) (f' i)),
    HasRevFDeriv R (fun x => Tensor.ofFn (fun i => f x i))
      (fun x =>
        (Tensor.ofFn (fun i => (f' i x).1), fun dy =>
          Fin.foldl nI (fun dx j =>
            let i : I := IndexType.fromFin j
            let' (y, df') := f' i x
            let dyi := dy[i]
            df' dyi dx) (0 : X))) := by
  let := IndexType.fintype I
  letI := rclikeOfOps R
  intro _ _ _ f f' hf
  have hv : ∀ i x, (f' i x).1 = f x i := fun i => (hf i).val
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  refine ⟨fun x => ?_, fun x =>
    (Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x),
    fun x => ?_, fun x => ?_⟩
  · simp only [hv]
  · have h : HasFDerivAt (fun x => Tensor.ofFnCLM (R := R) (Rs := Rs) (fun i => f x i))
        ((Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x)) x := by
      refine (Tensor.ofFnCLM (R := R) (Rs := Rs)).hasFDerivAt.comp x ?_
      refine hasFDerivAt_pi'.2 fun i => ?_
      rw [ContinuousLinearMap.proj_pi]
      exact hdf i x
    simpa only [Tensor.ofFnCLM_apply] using h
  · have h : HasAdjoint R
        (fun dx => ((Tensor.ofFnCLM (R := R) (Rs := Rs)).comp
          (ContinuousLinearMap.pi fun i => df i x)) dx)
        (fun dy => ∑ i, df' i x dy[i]) := by
      constructor
      intro dx dy
      rw [AdjointSpace.sum_inner, ContinuousLinearMap.comp_apply, Tensor.ofFnCLM_apply, Tensor.inner_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hda i x).adjoint_inner_left dx dy[i], NumLean.Tensor.Lemmas.getElem_ofFn,
        ContinuousLinearMap.pi_apply, RCLike.inner_apply, conj_eq_self, mul_comm]
    refine HasAdjoint.congr_adj _ _ _ h ?_
    funext dy
    simp only [hdu, Fin.foldl_add_eq_add_sum', zero_add]
    exact (IndexType.sum_fromFin fun i => df' i x dy[i]).symm

set_option linter.unusedVariables false in
@[data_synth 900]
theorem Tensor.ofFn.arg_f.HasRevFDerivUpdate_index_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → I → R)
      {f' : I → X → R × (R → X → X)}
      (hf : ∀ i, HasRevFDerivUpdate R (fun x => f x i) (f' i)),
    HasRevFDerivUpdate R (fun x => Tensor.ofFn (fun i => f x i))
      (fun x =>
        (Tensor.ofFn (fun i => (f' i x).1), fun dy dx =>
          Fin.foldl nI (fun dx j =>
            let i : I := IndexType.fromFin j
            let' (y, df') := f' i x
            let dyi := dy[i]
            df' dyi dx) dx)) := by
  let := IndexType.fintype I
  letI := rclikeOfOps R
  intro _ _ _ f f' hf
  have hv : ∀ i x, (f' i x).1 = f x i := fun i => (hf i).val
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  have h : ∀ x, HasAdjoint R
      ((Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x))
      (fun dy => ∑ i, df' i x dy[i]) := by
    intro x
    constructor
    intro dx dy
    rw [AdjointSpace.sum_inner, ContinuousLinearMap.comp_apply, Tensor.ofFnCLM_apply, Tensor.inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hda i x).adjoint_inner_left dx dy[i], NumLean.Tensor.Lemmas.getElem_ofFn,
      ContinuousLinearMap.pi_apply, RCLike.inner_apply, conj_eq_self, mul_comm]
  refine ⟨fun x => ?_, fun x =>
    (Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x),
    fun x => ?_, fun x => (h x).clm, fun x => h x, fun x dy dx => ?_⟩
  · simp only [hv]
  · have h : HasFDerivAt (fun x => Tensor.ofFnCLM (R := R) (Rs := Rs) (fun i => f x i))
        ((Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x)) x := by
      refine (Tensor.ofFnCLM (R := R) (Rs := Rs)).hasFDerivAt.comp x ?_
      refine hasFDerivAt_pi'.2 fun i => ?_
      rw [ContinuousLinearMap.proj_pi]
      exact hdf i x
    simpa only [Tensor.ofFnCLM_apply] using h
  · simp only [HasAdjoint.clm_apply, hdu, Fin.foldl_add_eq_add_sum']
    exact congrArg _ (IndexType.sum_fromFin fun i => df' i x dy[i])

end NumLeanAD
