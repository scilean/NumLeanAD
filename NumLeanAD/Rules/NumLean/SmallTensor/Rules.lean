/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.SmallTensor.Basic
public import NumLeanAD.AD.HasRevFDeriv
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.Mathlib.Analysis.BoundedBilinear
public import NumLeanAD.Mathlib.Data.Fin.Foldl
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
public import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr

/-!
# The AD rules of small vectors (`SmallTensor R h(n)`)

At a generic lawful real scalar `R` (`letI := rclikeOfOps R`), the rules of what `ba`'s primal uses
on small vectors: the builder `⊞ i => f i` (`SmallTensor.ofFn1`, in the `pi_rule`'s shape, the
entries' pullbacks folded), the read `x[k]` at a `Nat` index (its adjoint the one-hot built by
`ofFn1`), `dot` and `cross₃` (bounded bilinear). `+ − • neg` go through the generic rules, NumLean's
operations being the module's at reducible-and-instances transparency (`SmallTensor/Basic.lean`).
The cotangents of a small vector are small vectors: the pullbacks build them with `ofFn1` and add
them, there is no in-place update (a small vector is a value, not a buffer).
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (SmallTensor SmallTensorOps ROps ToReal LawfulROps)
open NumLean.Tensor (Rank Shape)
open NumLeanAD.SmallTensorAD

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]
  {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : ℕ}

namespace SmallTensorAD

/-! ### `ofFn1` and the reads as continuous linear maps, and their adjoints -/

/-- `ofFn1` as a linear map out of `Fin n → R`. -/
noncomputable def ofFn1LM : letI := rclikeOfOps R; (Fin n → R) →ₗ[R] SmallTensor R h(n) :=
  letI := rclikeOfOps R
  (SmallTensor.vecEquiv (R := R) (n := n)).symm.toLinearMap

noncomputable def ofFn1CLM : letI := rclikeOfOps R; (Fin n → R) →L[R] SmallTensor R h(n) :=
  letI := rclikeOfOps R
  LinearMap.toContinuousLinearMap (ofFn1LM (R := R) (Rs := Rs))

theorem ofFn1CLM_apply (f : Fin n → R) :
    letI := rclikeOfOps R; ofFn1CLM (R := R) (Rs := Rs) f = SmallTensor.ofFn1 f := by
  letI := rclikeOfOps R
  unfold ofFn1CLM
  rw [LinearMap.coe_toContinuousLinearMap']
  rfl

/-- The adjoint of `ofFn1` reads the entries back. -/
theorem hasAdjoint_ofFn1 :
    letI := rclikeOfOps R
    HasAdjoint R (fun f : Fin n → R => (SmallTensor.ofFn1 f : SmallTensor R h(n)))
      (fun dy => fun i => dy[(i : ℕ)]) := by
  letI := rclikeOfOps R
  constructor
  intro f dy
  rw [pi_inner_apply', inner_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SmallTensor.Lemmas.getElem_ofFn1, RCLike.inner_apply]

/-- `x ↦ x[k]` as a linear map. -/
def getElemLM (k : ℕ) (hk : k < n) : letI := rclikeOfOps R; SmallTensor R h(n) →ₗ[R] R :=
  letI := rclikeOfOps R
  { toFun := fun x => x[k]
    map_add' := fun x y => by simp
    map_smul' := fun c x => by simp }

noncomputable def getElemCLM (k : ℕ) (hk : k < n) :
    letI := rclikeOfOps R; SmallTensor R h(n) →L[R] R :=
  letI := rclikeOfOps R
  LinearMap.toContinuousLinearMap (getElemLM (R := R) (Rs := Rs) k hk)

theorem getElemCLM_coe (k : ℕ) (hk : k < n) :
    letI := rclikeOfOps R
    ⇑(getElemCLM (R := R) (Rs := Rs) k hk) = fun x : SmallTensor R h(n) => x[k] := by
  letI := rclikeOfOps R
  unfold getElemCLM
  rw [LinearMap.coe_toContinuousLinearMap']
  rfl

/-- The adjoint of `x ↦ x[k]` is the one-hot at `k`. -/
theorem hasAdjoint_getElem (k : ℕ) (hk : k < n) :
    letI := rclikeOfOps R
    HasAdjoint R (fun x : SmallTensor R h(n) => x[k])
      (fun dr => SmallTensor.ofFn1 fun j => if j.val = k then dr else 0) := by
  letI := rclikeOfOps R
  constructor
  intro x dr
  rw [inner_eq_sum_fin, Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
  · simp only [SmallTensor.Lemmas.getElem_ofFn1, ite_true]
  · intro j _ hj
    have : j.val ≠ k := fun h => hj (Fin.ext h)
    simp [SmallTensor.Lemmas.getElem_ofFn1, this]
  · intro h
    exact absurd (Finset.mem_univ _) h


/-- The inner product of vectors is `dotProduct` of their entries (a real scalar: no conjugate). -/
theorem inner_eq_dotProduct (x y : SmallTensor R h(n)) :
    letI := rclikeOfOps R
    @inner R (SmallTensor R h(n)) instInnerOfAdjointSpace x y =
      dotProduct (SmallTensor.vecEquiv x) (SmallTensor.vecEquiv y) := by
  letI := rclikeOfOps R
  rw [inner_eq_sum_fin, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, conj_eq_self]
  simp [mul_comm]

/-- `dot` is the inner product (`inner_eq_dot`), so bounded bilinear. -/
theorem isBoundedBilinearMap_dot :
    letI := rclikeOfOps R
    IsBoundedBilinearMap R (fun p : SmallTensor R h(n) × SmallTensor R h(n) => p.1.dot p.2) := by
  letI := rclikeOfOps R
  have e : (fun p : SmallTensor R h(n) × SmallTensor R h(n) => p.1.dot p.2) =
      fun p => @inner R (SmallTensor R h(n)) instInnerOfAdjointSpace p.1 p.2 :=
    funext fun p => (inner_eq_dot p.1 p.2).symm
  rw [e]
  exact {
    add_left := fun x₁ x₂ y => inner_add_left x₁ x₂ y
    smul_left := fun c x y => by
      rw [smul_eq_mul]
      exact (inner_smul_left x y c).trans (by rw [conj_eq_self])
    add_right := fun x y₁ y₂ => inner_add_right x y₁ y₂
    smul_right := fun c x y => by
      rw [smul_eq_mul]
      exact inner_smul_right x y c
    bound := ⟨1, one_pos, fun x y => by
      rw [one_mul]
      exact norm_inner_le_norm (𝕜 := R) x y⟩ }

/-- The adjoint of `v ↦ y.dot v` is `dr ↦ dr • y`. -/
theorem hasAdjoint_dot_right (y : SmallTensor R h(n)) :
    letI := rclikeOfOps R
    HasAdjoint R (fun v : SmallTensor R h(n) => y.dot v) (fun dr => dr • y) := by
  letI := rclikeOfOps R
  constructor
  intro v dr
  rw [← inner_eq_dot y v, inner_smul_left, RCLike.inner_apply, mul_comm]

/-- The adjoint of `v ↦ v.dot z` is `dr ↦ dr • z`. -/
theorem hasAdjoint_dot_left (z : SmallTensor R h(n)) :
    letI := rclikeOfOps R
    HasAdjoint R (fun v : SmallTensor R h(n) => v.dot z) (fun dr => dr • z) := by
  letI := rclikeOfOps R
  constructor
  intro v dr
  rw [← inner_eq_dot v z, inner_smul_left, ← inner_conj_symm z v, RCLike.inner_apply]
  simp only [conj_eq_self]
  rw [mul_comm]

/-- `cross₃` as a bilinear map: Mathlib's `⨯₃` along `vecEquiv` (`vecEquiv_cross₃`). -/
noncomputable def cross₃LM :
    letI := rclikeOfOps R
    SmallTensor R h(3) →ₗ[R] SmallTensor R h(3) →ₗ[R] SmallTensor R h(3) :=
  letI := rclikeOfOps R
  LinearMap.mk₂ R (fun u v => SmallTensor.cross₃ u v)
    (fun u₁ u₂ v => SmallTensor.vecEquiv.injective (by
      simp only [SmallTensor.Lemmas.vecEquiv_cross₃, map_add, LinearMap.add_apply]))
    (fun c u v => SmallTensor.vecEquiv.injective (by
      simp only [SmallTensor.Lemmas.vecEquiv_cross₃, map_smul, LinearMap.smul_apply]))
    (fun u v₁ v₂ => SmallTensor.vecEquiv.injective (by
      simp only [SmallTensor.Lemmas.vecEquiv_cross₃, map_add]))
    (fun c u v => SmallTensor.vecEquiv.injective (by
      simp only [SmallTensor.Lemmas.vecEquiv_cross₃, map_smul]))

theorem isBoundedBilinearMap_cross₃ :
    letI := rclikeOfOps R
    IsBoundedBilinearMap R
      (fun p : SmallTensor R h(3) × SmallTensor R h(3) => SmallTensor.cross₃ p.1 p.2) := by
  letI := rclikeOfOps R
  exact LinearMap.isBoundedBilinearMap_of_finiteDimensional (cross₃LM (R := R) (Rs := Rs))

/-- The adjoint of `v ↦ a ⨯ v` is `dz ↦ dz ⨯ a`. -/
theorem hasAdjoint_cross₃_right (a : SmallTensor R h(3)) :
    letI := rclikeOfOps R
    HasAdjoint R (fun v : SmallTensor R h(3) => SmallTensor.cross₃ a v)
      (fun dz => SmallTensor.cross₃ dz a) := by
  letI := rclikeOfOps R
  constructor
  intro v dz
  rw [inner_eq_dotProduct, inner_eq_dotProduct, SmallTensor.Lemmas.vecEquiv_cross₃,
    SmallTensor.Lemmas.vecEquiv_cross₃, dotProduct_comm, triple_product_permutation]

/-- The adjoint of `u ↦ u ⨯ b` is `dz ↦ b ⨯ dz`. -/
theorem hasAdjoint_cross₃_left (b : SmallTensor R h(3)) :
    letI := rclikeOfOps R
    HasAdjoint R (fun u : SmallTensor R h(3) => SmallTensor.cross₃ u b)
      (fun dz => SmallTensor.cross₃ b dz) := by
  letI := rclikeOfOps R
  constructor
  intro u dz
  rw [inner_eq_dotProduct, inner_eq_dotProduct, SmallTensor.Lemmas.vecEquiv_cross₃,
    SmallTensor.Lemmas.vecEquiv_cross₃, dotProduct_comm, triple_product_permutation,
    triple_product_permutation]

set_option linter.unusedVariables false in
/-- The adjoint of `dw ↦ c • g dw` at a real scalar: `dy ↦ g' (c • dy)` (no `conj`). -/
theorem hasAdjoint_smul_left' {X : Type*} [NormedAddCommGroup X] :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (c : R) {g : X → SmallTensor R h(n)} {g'}
      (hg : HasAdjoint R g g'),
    HasAdjoint R (fun dw => c • g dw) (fun dy => g' (c • dy)) := by
  letI := rclikeOfOps R
  intro _ _ c g g' hg
  refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.smul_left c hg) ?_
  funext dy
  rw [conj_eq_self, ← hg.map_smul]

set_option linter.unusedVariables false in
/-- The adjoint of `dw ↦ f dw • x` at a real scalar: `dy ↦ f' (x.dot dy)` (no `conj`, and `dot`,
not the inner product of the analytic hierarchy, which is not NumLean's `SmallTensor.instInner`). -/
theorem hasAdjoint_smul_right' {X : Type*} [NormedAddCommGroup X] :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (x : SmallTensor R h(n)) {f : X → R} {f'}
      (hf : HasAdjoint R f f'),
    HasAdjoint R (fun dw => f dw • x) (fun dy => f' (x.dot dy)) := by
  letI := rclikeOfOps R
  intro _ _ x f f' hf
  refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.smul_right x hf) ?_
  funext dy
  rw [conj_eq_self, inner_eq_dot]
  congr 1
  rw [← inner_eq_dot, ← inner_eq_dot, ← inner_conj_symm, conj_eq_self]

end SmallTensorAD

/-! ### The rules -/

section Rules

variable {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.ofFn1.arg_f.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → Fin n → R) {f' : Fin n → X → X → R × R}
      (hf : ∀ i, HasFwdFDeriv R (fun x => f x i) (f' i)),
    HasFwdFDeriv R (fun x => (SmallTensor.ofFn1 (fun i => f x i) : SmallTensor R h(n)))
      (fun x dx =>
        (SmallTensor.ofFn1 (fun i => (f' i x dx).1), SmallTensor.ofFn1 (fun i => (f' i x dx).2))) := by
  letI := rclikeOfOps R
  intro _ f f' hf
  have hv : ∀ i x dx, (f' i x dx).1 = f x i := fun i => (hf i).val
  choose df hdf hdf' using fun i => (hf i).deriv
  refine hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs)).comp
      (ContinuousLinearMap.pi fun i => df i x))
    (fun x => ?_) (fun x dx => ?_)
  · have h : HasFDerivAt (fun x => SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs) (fun i => f x i))
        ((SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x))
        x := by
      refine (SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs)).hasFDerivAt.comp x ?_
      refine hasFDerivAt_pi'.2 fun i => ?_
      rw [ContinuousLinearMap.proj_pi]
      exact hdf i x
    simpa only [SmallTensorAD.ofFn1CLM_apply] using h
  · simp only [hv, ContinuousLinearMap.comp_apply, SmallTensorAD.ofFn1CLM_apply]
    congr 2
    funext i
    rw [ContinuousLinearMap.pi_apply, hdf']

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.ofFn1.arg_f.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (f : X → Fin n → R)
      {f' : Fin n → X → R × (R → X → X)}
      (hf : ∀ i, HasRevFDerivUpdate R (fun x => f x i) (f' i)),
    HasRevFDeriv R (fun x => (SmallTensor.ofFn1 (fun i => f x i) : SmallTensor R h(n)))
      (fun x =>
        (SmallTensor.ofFn1 (fun i => (f' i x).1), fun dy =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dyi := dy[(i : ℕ)]
            df' dyi dx) (0 : X))) := by
  letI := rclikeOfOps R
  intro _ _ f f' hf
  have hv : ∀ i x, (f' i x).1 = f x i := fun i => (hf i).val
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  refine ⟨fun x => ?_, fun x =>
    (SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x),
    fun x => ?_, fun x => ?_⟩
  · simp only [hv]
  · have h : HasFDerivAt (fun x => SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs) (fun i => f x i))
        ((SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x))
        x := by
      refine (SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs)).hasFDerivAt.comp x ?_
      refine hasFDerivAt_pi'.2 fun i => ?_
      rw [ContinuousLinearMap.proj_pi]
      exact hdf i x
    simpa only [SmallTensorAD.ofFn1CLM_apply] using h
  · have h : HasAdjoint R
        (fun dx => ((SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs)).comp
          (ContinuousLinearMap.pi fun i => df i x)) dx)
        (fun dy => ∑ i, df' i x dy[(i : ℕ)]) := by
      constructor
      intro dx dy
      rw [sum_inner', ContinuousLinearMap.comp_apply, SmallTensorAD.ofFn1CLM_apply,
        inner_eq_sum_fin]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hda i x).adjoint_inner_left dx dy[(i : ℕ)], SmallTensor.Lemmas.getElem_ofFn1,
        ContinuousLinearMap.pi_apply, RCLike.inner_apply]
    refine HasAdjoint.congr_adj _ _ _ h ?_
    funext dy
    simp only [hdu, Fin.foldl_add_eq_add_sum', zero_add]

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.ofFn1.arg_f.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (f : X → Fin n → R)
      {f' : Fin n → X → R × (R → X → X)}
      (hf : ∀ i, HasRevFDerivUpdate R (fun x => f x i) (f' i)),
    HasRevFDerivUpdate R (fun x => (SmallTensor.ofFn1 (fun i => f x i) : SmallTensor R h(n)))
      (fun x =>
        (SmallTensor.ofFn1 (fun i => (f' i x).1), fun dy dx =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dyi := dy[(i : ℕ)]
            df' dyi dx) dx)) := by
  letI := rclikeOfOps R
  intro _ _ f f' hf
  have hv : ∀ i x, (f' i x).1 = f x i := fun i => (hf i).val
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  have h : ∀ x, HasAdjoint R
      ((SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x))
      (fun dy => ∑ i, df' i x dy[(i : ℕ)]) := by
    intro x
    constructor
    intro dx dy
    rw [sum_inner', ContinuousLinearMap.comp_apply, SmallTensorAD.ofFn1CLM_apply, inner_eq_sum_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hda i x).adjoint_inner_left dx dy[(i : ℕ)], SmallTensor.Lemmas.getElem_ofFn1,
      ContinuousLinearMap.pi_apply, RCLike.inner_apply]
  refine ⟨fun x => ?_, fun x =>
    (SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x),
    fun x => ?_, fun x => (h x).clm, fun x => h x, fun x dy dx => ?_⟩
  · simp only [hv]
  · have h : HasFDerivAt (fun x => SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs) (fun i => f x i))
        ((SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x))
        x := by
      refine (SmallTensorAD.ofFn1CLM (R := R) (Rs := Rs)).hasFDerivAt.comp x ?_
      refine hasFDerivAt_pi'.2 fun i => ?_
      rw [ContinuousLinearMap.proj_pi]
      exact hdf i x
    simpa only [SmallTensorAD.ofFn1CLM_apply] using h
  · simp only [HasAdjoint.clm_apply, hdu, Fin.foldl_add_eq_add_sum']

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.getElem.arg_xs.HasFwdFDeriv_simple_rule (k : ℕ) (hk : k < n) :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun x : SmallTensor R h(n) => x[k]) (fun x dx => (x[k], dx[k])) := by
  letI := rclikeOfOps R
  refine hasFwdFDeriv_from_hasFDerivAt (df := fun _ => SmallTensorAD.getElemCLM (R := R) (Rs := Rs) k hk)
    (fun x => ?_) (fun x dx => ?_)
  · have h := (SmallTensorAD.getElemCLM (R := R) (Rs := Rs) k hk).hasFDerivAt (x := x)
    rwa [SmallTensorAD.getElemCLM_coe] at h
  · rw [SmallTensorAD.getElemCLM_coe]

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.getElem.arg_xs.HasRevFDeriv_simple_rule (k : ℕ) (hk : k < n) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : SmallTensor R h(n) => x[k])
      (fun x => (x[k], fun dr => SmallTensor.ofFn1 fun j => if j.val = k then dr else 0)) := by
  letI := rclikeOfOps R
  refine ⟨fun x => rfl, fun _ => SmallTensorAD.getElemCLM (R := R) (Rs := Rs) k hk, fun x => ?_, fun x => ?_⟩
  · have h := (SmallTensorAD.getElemCLM (R := R) (Rs := Rs) k hk).hasFDerivAt (x := x)
    rwa [SmallTensorAD.getElemCLM_coe] at h
  · rw [SmallTensorAD.getElemCLM_coe]
    exact SmallTensorAD.hasAdjoint_getElem k hk

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.getElem.arg_xs.HasRevFDerivUpdate_simple_rule (k : ℕ) (hk : k < n) :
    letI := rclikeOfOps R
    HasRevFDerivUpdate R (fun x : SmallTensor R h(n) => x[k])
      (fun x => (x[k], fun dr dx => dx + SmallTensor.ofFn1 fun j => if j.val = k then dr else 0)) := by
  letI := rclikeOfOps R
  have ha : ∀ x : SmallTensor R h(n), HasAdjoint R (SmallTensorAD.getElemCLM (R := R) (Rs := Rs) k hk)
      (fun dr => SmallTensor.ofFn1 fun j => if j.val = k then dr else 0) := fun _ => by
    rw [SmallTensorAD.getElemCLM_coe]
    exact SmallTensorAD.hasAdjoint_getElem k hk
  refine ⟨fun x => rfl, fun _ => SmallTensorAD.getElemCLM (R := R) (Rs := Rs) k hk, fun x => ?_,
    fun x => (ha x).clm, fun x => ha x, fun x dr dx => ?_⟩
  · have h := (SmallTensorAD.getElemCLM (R := R) (Rs := Rs) k hk).hasFDerivAt (x := x)
    rwa [SmallTensorAD.getElemCLM_coe] at h
  · simp only [HasAdjoint.clm_apply]

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.dot.arg_xy.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f g : X → SmallTensor R h(n)) {f' g'}
      (hf : HasFwdFDeriv R f f') (hg : HasFwdFDeriv R g g'),
    HasFwdFDeriv R (fun x => (f x).dot (g x))
      (fun x dx =>
        let' (y, dy) := f' x dx
        let' (z, dz) := g' x dx
        (y.dot z, y.dot dz + dy.dot z)) := by
  letI := rclikeOfOps R
  intro _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  have hB := SmallTensorAD.isBoundedBilinearMap_dot (R := R) (Rs := Rs) (n := n)
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)))
  · intro x
    exact (hB.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x))
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hB.deriv_apply]

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.dot.arg_xy.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (f g : X → SmallTensor R h(n)) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDeriv R g g'),
    HasRevFDeriv R (fun x => (f x).dot (g x))
      (fun x =>
        let' (y, df) := f' x
        let' (z, dg) := g' x
        (y.dot z, fun dr =>
          let dz := dr • y
          let dy := dr • z
          let dx := dg dz
          let dx := df dy dx
          dx)) := by
  letI := rclikeOfOps R
  intro _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  have hB := SmallTensorAD.isBoundedBilinearMap_dot (R := R) (Rs := Rs) (n := n)
  refine ⟨fun x => ?_, fun x => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)),
    fun x => ?_, fun x => ?_⟩
  · simp only [hfv, hgv]
  · exact (hB.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x))
  · have h := HasAdjoint.add
      (HasAdjoint.comp (SmallTensorAD.hasAdjoint_dot_right (f x)) (hga x))
      (HasAdjoint.comp (SmallTensorAD.hasAdjoint_dot_left (g x)) (hfa x))
    have e : (fun dx => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)) dx) =
        fun dx => (f x).dot (dg x dx) + (df x dx).dot (g x) := by
      funext dx
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dr
    simp only [hfv, hgv, hfu]

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.cross₃.arg_uv.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f g : X → SmallTensor R h(3)) {f' g'}
      (hf : HasFwdFDeriv R f f') (hg : HasFwdFDeriv R g g'),
    HasFwdFDeriv R (fun x => SmallTensor.cross₃ (f x) (g x))
      (fun x dx =>
        let' (y, dy) := f' x dx
        let' (z, dz) := g' x dx
        (SmallTensor.cross₃ y z, SmallTensor.cross₃ y dz + SmallTensor.cross₃ dy z)) := by
  letI := rclikeOfOps R
  intro _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  have hB := SmallTensorAD.isBoundedBilinearMap_cross₃ (R := R) (Rs := Rs)
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)))
  · intro x
    exact (hB.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x))
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hB.deriv_apply]

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.cross₃.arg_uv.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (f g : X → SmallTensor R h(3)) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDeriv R g g'),
    HasRevFDeriv R (fun x => SmallTensor.cross₃ (f x) (g x))
      (fun x =>
        let' (y, df) := f' x
        let' (z, dg) := g' x
        (SmallTensor.cross₃ y z, fun dw =>
          let dz := SmallTensor.cross₃ dw y
          let dy := SmallTensor.cross₃ z dw
          let dx := dg dz
          let dx := df dy dx
          dx)) := by
  letI := rclikeOfOps R
  intro _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  have hB := SmallTensorAD.isBoundedBilinearMap_cross₃ (R := R) (Rs := Rs)
  refine ⟨fun x => ?_, fun x => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)),
    fun x => ?_, fun x => ?_⟩
  · simp only [hfv, hgv]
  · exact (hB.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x))
  · have h := HasAdjoint.add
      (HasAdjoint.comp (SmallTensorAD.hasAdjoint_cross₃_right (f x)) (hga x))
      (HasAdjoint.comp (SmallTensorAD.hasAdjoint_cross₃_left (g x)) (hfa x))
    have e : (fun dx => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)) dx) =
        fun dx => SmallTensor.cross₃ (f x) (dg x dx) + SmallTensor.cross₃ (df x dx) (g x) := by
      funext dx
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dr
    simp only [hfv, hgv, hfu]

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.dot.arg_xy.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (f g : X → SmallTensor R h(n)) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDerivUpdate R g g'),
    HasRevFDerivUpdate R (fun x => (f x).dot (g x))
      (fun x =>
        let' (y, df) := f' x
        let' (z, dg) := g' x
        (y.dot z, fun dr dx =>
          let dz := dr • y
          let dy := dr • z
          let dx := dg dz dx
          let dx := df dy dx
          dx)) := by
  letI := rclikeOfOps R
  intro _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have hB := SmallTensorAD.isBoundedBilinearMap_dot (R := R) (Rs := Rs) (n := n)
  refine ⟨fun x => ?_, fun x => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)),
    fun x => ?_,
    fun x => (dg' x).comp ((ContinuousLinearMap.id R R).smulRight (f x))
      + (df' x).comp ((ContinuousLinearMap.id R R).smulRight (g x)),
    fun x => ?_, ?_⟩
  · simp only [hfv, hgv]
  · exact (hB.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x))
  · have h := HasAdjoint.add
      (HasAdjoint.comp (SmallTensorAD.hasAdjoint_dot_right (f x)) (hga x))
      (HasAdjoint.comp (SmallTensorAD.hasAdjoint_dot_left (g x)) (hfa x))
    have e : (fun dx => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)) dx) =
        fun dx => (f x).dot (dg x dx) + (df x dx).dot (g x) := by
      funext dx
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dr
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  · intro x dr dx
    simp only [hfv, hgv, hfu, hgu, add_assoc, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]

set_option linter.unusedVariables false in
@[data_synth]
theorem SmallTensor.cross₃.arg_uv.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (f g : X → SmallTensor R h(3)) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDerivUpdate R g g'),
    HasRevFDerivUpdate R (fun x => SmallTensor.cross₃ (f x) (g x))
      (fun x =>
        let' (y, df) := f' x
        let' (z, dg) := g' x
        (SmallTensor.cross₃ y z, fun dw dx =>
          let dz := SmallTensor.cross₃ dw y
          let dy := SmallTensor.cross₃ z dw
          let dx := dg dz dx
          let dx := df dy dx
          dx)) := by
  letI := rclikeOfOps R
  intro _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have hB := SmallTensorAD.isBoundedBilinearMap_cross₃ (R := R) (Rs := Rs)
  refine ⟨fun x => ?_, fun x => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)),
    fun x => ?_,
    fun x => (dg' x).comp (LinearMap.toContinuousLinearMap
        ((SmallTensorAD.cross₃LM (R := R) (Rs := Rs)).flip (f x)))
      + (df' x).comp (LinearMap.toContinuousLinearMap
        (SmallTensorAD.cross₃LM (R := R) (Rs := Rs) (g x))),
    fun x => ?_, ?_⟩
  · simp only [hfv, hgv]
  · exact (hB.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x))
  · have h := HasAdjoint.add
      (HasAdjoint.comp (SmallTensorAD.hasAdjoint_cross₃_right (f x)) (hga x))
      (HasAdjoint.comp (SmallTensorAD.hasAdjoint_cross₃_left (g x)) (hfa x))
    have e : (fun dx => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)) dx) =
        fun dx => SmallTensor.cross₃ (f x) (dg x dx) + SmallTensor.cross₃ (df x dx) (g x) := by
      funext dx
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dr
    simp only [add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.flip_apply]
    rfl
  · intro x dr dx
    simp only [hfv, hgv, hfu, hgu, add_assoc, add_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply]
    rfl

/-! ### Reads at a `Fin` index: no side condition (`x[i] = x[(i : ℕ)]` by `rfl`) -/

@[data_synth]
theorem SmallTensor.getElem.arg_xs.HasFwdFDeriv_fin_rule (i : Fin n) :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun x : SmallTensor R h(n) => x[i]) (fun x dx => (x[i], dx[i])) :=
  SmallTensor.getElem.arg_xs.HasFwdFDeriv_simple_rule (R := R) (Rs := Rs) i.val i.isLt

@[data_synth]
theorem SmallTensor.getElem.arg_xs.HasRevFDeriv_fin_rule (i : Fin n) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : SmallTensor R h(n) => x[i])
      (fun x => (x[i], fun dr => SmallTensor.ofFn1 fun j => if j.val = i.val then dr else 0)) :=
  SmallTensor.getElem.arg_xs.HasRevFDeriv_simple_rule (R := R) (Rs := Rs) i.val i.isLt

@[data_synth]
theorem SmallTensor.getElem.arg_xs.HasRevFDerivUpdate_fin_rule (i : Fin n) :
    letI := rclikeOfOps R
    HasRevFDerivUpdate R (fun x : SmallTensor R h(n) => x[i])
      (fun x => (x[i], fun dr dx =>
        dx + SmallTensor.ofFn1 fun j => if j.val = i.val then dr else 0)) :=
  SmallTensor.getElem.arg_xs.HasRevFDerivUpdate_simple_rule (R := R) (Rs := Rs) i.val i.isLt

/-! ### `•` of a small vector by a real scalar: the pullback with `dot`, not `inner` -/

set_option linter.unusedVariables false in
@[data_synth 1100]
theorem HSMul.hSMul.arg_a0a1.HasRevFDeriv_smallTensor_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (f : X → R) (g : X → SmallTensor R h(n)) {f' g'}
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
  intro _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  refine ⟨fun w => ?_, fun w => f w • dg w + (df w).smulRight (g w), fun w => (hfd w).smul (hgd w),
    fun w => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.add (SmallTensorAD.hasAdjoint_smul_left' (f w) (hga w))
        (SmallTensorAD.hasAdjoint_smul_right' (g w) (hfa w))) ?_
    funext dy
    simp only [hfv, hgv, hfu]

set_option linter.unusedVariables false in
@[data_synth 1100]
theorem HSMul.hSMul.arg_a0a1.HasRevFDerivUpdate_smallTensor_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (f : X → R) (g : X → SmallTensor R h(n)) {f' g'}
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
  intro _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have h : ∀ w, HasAdjoint R (f w • dg w + (df w).smulRight (g w))
      (fun dy => dg' w (f w • dy) + df' w ((g w).dot dy)) := fun w =>
    HasAdjoint.add (SmallTensorAD.hasAdjoint_smul_left' (f w) (hga w))
      (SmallTensorAD.hasAdjoint_smul_right' (g w) (hfa w))
  refine ⟨fun w => ?_, fun w => f w • dg w + (df w).smulRight (g w), fun w => (hfd w).smul (hgd w),
    fun w => (h w).clm, fun w => h w, fun w dy dw => ?_⟩
  · simp only [hfv, hgv]
  · simp only [hfv, hgv, hfu, hgu, HasAdjoint.clm_apply, add_assoc]

end Rules

/-- `0 + x = x` with the `0` and the `+` of a normed group, the instance paths the generic rules'
`0 : X` and `dx + …` elaborate to (`NegZeroClass.toZero` and `AddCommMagma.toAdd` from
`NormedAddCommGroup.toAddCommGroup`): Mathlib's `zero_add` (in the default set) states them through
`AddZeroClass`, which the engine's structural matcher does not identify with these. Seen as
`0 + dy` in a pullback of a small vector. -/
@[data_synth_simp] theorem normed_zero_add {E : Type*} [NormedAddCommGroup E] (x : E) :
    (0 : E) + x = x := zero_add x

/-- `x + 0 = x`, the instance paths of `normed_zero_add`. -/
@[data_synth_simp] theorem normed_add_zero {E : Type*} [NormedAddCommGroup E] (x : E) :
    x + (0 : E) = x := add_zero x

-- the bound of a read at `i.val` (`⊞ i => x[i.val]`)
attribute [data_synth_disch] Fin.is_lt

end NumLeanAD
