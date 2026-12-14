/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.Diagonal

/-!
# The adjoint of a derivative, one argument at a time

The derivative of a launch in several arguments is a linear map `Λ` on a product `X₁ × (X₂ × …)`. Its adjoint
is assembled from the adjoints of its restrictions to the arguments (`HasAdjoint.prod_parts`), and each
restriction is one of:

* a tensor that the program reads at the work item's own index: the restriction is local, hence its own adjoint
  (`hasAdjoint_of_local`);
* a scalar parameter: the adjoint is `w ↦ ⟪Λ 1, w⟫`, a dot product (`hasAdjoint_scalar_dot`), which is where the
  sum over the work items is.

`hasRevFDeriv_of_hasAdjoint` turns the adjoint of the tangent of a forward derivative into the reverse
derivative. Nothing here is about kernels.
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint)

section Generic

variable {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [Inner K W] [AdjointSpace K W]

omit [AdjointSpace K X] [AdjointSpace K Y] in
/-- **The adjoint of a linear map on a pair, from the adjoints of its two restrictions.** -/
theorem HasAdjoint.prod_parts {Λ : X × Y → W} (hΛ : IsLinearMap K Λ) {g₁ : W → X} {g₂ : W → Y}
    (h₁ : HasAdjoint K (fun dx => Λ (dx, 0)) g₁) (h₂ : HasAdjoint K (fun dy => Λ (0, dy)) g₂) :
    HasAdjoint K Λ (fun w => (g₁ w, g₂ w)) := by
  constructor
  intro p w
  have e : Λ p = Λ (p.1, 0) + Λ (0, p.2) := by
    rw [← hΛ.map_add]
    simp
  show inner K (g₁ w) p.1 + inner K (g₂ w) p.2 = inner K w (Λ p)
  rw [h₁.adjoint_inner_left, h₂.adjoint_inner_left, e, AdjointSpace.inner_add_right]

omit [Inner K X] [AdjointSpace K X] [Inner K Y] [AdjointSpace K Y] [Inner K W] [AdjointSpace K W] in
/-- The restriction of a linear map on a pair to its first argument. -/
theorem IsLinearMap.restrict_fst {Λ : X × Y → W} (hΛ : IsLinearMap K Λ) : IsLinearMap K (fun dx => Λ (dx, 0)) where
  map_add a b := by rw [← hΛ.map_add]; simp
  map_smul c a := by rw [← hΛ.map_smul]; simp

omit [Inner K X] [AdjointSpace K X] [Inner K Y] [AdjointSpace K Y] [Inner K W] [AdjointSpace K W] in
/-- The restriction of a linear map on a pair to its second argument. -/
theorem IsLinearMap.restrict_snd {Λ : X × Y → W} (hΛ : IsLinearMap K Λ) : IsLinearMap K (fun dy => Λ (0, dy)) where
  map_add a b := by rw [← hΛ.map_add]; simp
  map_smul c a := by rw [← hΛ.map_smul]; simp

/-- **The reverse derivative from the forward derivative and an adjoint of its tangent.** -/
theorem hasRevFDeriv_of_hasAdjoint {f : X → W} {f' : X → X → W × W} (hf : HasFwdFDeriv K f f') {G : X → W → X}
    (hG : ∀ x, IsLinearMap K (fun dx => (f' x dx).2) → HasAdjoint K (fun dx => (f' x dx).2) (G x)) :
    HasRevFDeriv K f (fun x => (f x, G x)) := by
  obtain ⟨hv, df, hd, hd'⟩ := hf
  refine ⟨fun x => rfl, df, hd, fun x => ?_⟩
  have e : (fun dx => (f' x dx).2) = df x := funext fun dx => (hd' x dx).symm
  have hl : IsLinearMap K (fun dx => (f' x dx).2) := by
    rw [e]
    exact ⟨fun a b => map_add _ a b, fun c a => map_smul _ c a⟩
  have := hG x hl
  rw [e] at this
  exact this

end Generic

open NumLean NumLean.Tensor
open NumLean.Tensor.Lemmas (getElem_smul getElem_replicate inner_eq_sum_star)

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {n : ℕ}

/-- **A local linear map of tensors is its own adjoint**: it is diagonal. -/
theorem hasAdjoint_of_local {L : R^[n] → R^[n]} (hL : letI := rclikeOfOps R; IsLinearMap R L)
    (hloc : ∀ (v v' : R^[n]) (i : Fin n), v[i] = v'[i] → (L v)[i] = (L v')[i]) :
    letI := rclikeOfOps R
    HasAdjoint R L L := by
  letI := rclikeOfOps R
  constructor
  intro dx w
  let := IndexType.fintype (Fin n)
  have key : ∀ (v : R^[n]) (i : Fin n), (L v)[i] = v[i] * (L (Tensor.replicate 1))[i] := fun v i => by
    have e1 : (L v)[i] = (L (v[i] • (Tensor.replicate 1 : R^[n])))[i] :=
      hloc v _ i (by rw [getElem_smul, getElem_replicate, smul_eq_mul, mul_one])
    rw [e1, hL.map_smul, getElem_smul, smul_eq_mul]
  rw [inner_eq_sum_star, inner_eq_sum_star]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key w i, key dx i]
  simp only [LawfulROps.star_eq]
  ring

/-- **The adjoint of a linear map of a scalar into tensors**: `w ↦ ⟪L 1, w⟫`. For a launch differentiated in a
scalar parameter: the tangent in the direction `1`, then a dot product (the sum over the work items). -/
theorem hasAdjoint_scalar_dot {L : R → R^[n]} (hL : letI := rclikeOfOps R; IsLinearMap R L) :
    letI := rclikeOfOps R
    HasAdjoint R L (fun w => (L 1).dot w) := by
  letI := rclikeOfOps R
  constructor
  intro da w
  have e : L da = da • L 1 := by rw [← hL.map_smul, smul_eq_mul, mul_one]
  rw [e, AdjointSpace.inner_smul_right, RCLike.inner_apply, ← AdjointSpace.inner_conj_symm w (L 1)]
  simp only [conj_eq_self]
  rfl

end NumLeanAD
