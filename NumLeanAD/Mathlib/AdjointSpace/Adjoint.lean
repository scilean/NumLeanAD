/-
Copyright (c) 2025 Tomas Skrivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomas Skrivan
-/
module

public import NumLeanAD.Mathlib.AdjointSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.FiniteDimension
/-!

# Adjoint of a linear map

This module defines the adjoint of a linear map `f : E → F` where
`E` and `F` carry the instances of `AdjointSpace` over a field `𝕜`.

This is a generalization of the usual adjoint defined on `InnerProductSpace` for
continuous linear maps.

-/

@[expose] public section
variable {𝕜 : Type*} {E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [AdjointSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [AdjointSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [AdjointSpace 𝕜 G]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

variable (𝕜) in
/-- Adjoint of a linear map `f` such that `∀ x y, ⟪adjoint 𝕜 f y, x⟫ = ⟪y, f x⟫`.

This computes adjoint of a linear map the same way as `ContinuousLinearMap.adjoint` but it is
defined over `AdjointSpace`, which is a generalization of `InnerProductSpace` that provides
instances for products and function types. These instances make it easier to perform computations
compared to using the standard `InnerProductSpace` class.
-/
structure HasAdjoint (f : E → F) (f' : F → E) where
  adjoint_inner_left (x : E) (y : F) : ⟪f' y, x⟫ = ⟪y, f x⟫

open Classical in
variable (𝕜) in
@[inherit_doc HasAdjoint]
noncomputable
def adjoint (f : E → F) :=
  if h : ∃ f', HasAdjoint 𝕜 f f' then
    choose h
  else 0

lemma HasAdjoint.adjoint_inner_right {f : E → F} (hf : HasAdjoint 𝕜 f f') :
    ⟪x, f' y⟫ = ⟪f x, y⟫ := by
  rw [← inner_conj_symm']
  rw [hf.adjoint_inner_left]
  rw [inner_conj_symm']

open AdjointSpace in
lemma ContinuousLinearMap.hasAdjoint [CompleteSpace E] [CompleteSpace F] (f : E →L[𝕜] F) :
    HasAdjoint 𝕜 f (fun y => fromL2 𝕜 (((toL2 𝕜) ∘L f ∘L (fromL2 𝕜)).adjoint (toL2 𝕜 y))) where
  adjoint_inner_left := by intros; simp[fromL2_inner_left,adjoint_inner_left]; rfl

open AdjointSpace in
lemma adjoint_eq_clm_adjoint [CompleteSpace E] [CompleteSpace F] (f : E →L[𝕜] F) :
    _root_.adjoint 𝕜 f = fromL2 𝕜 ∘L (toL2 𝕜 ∘L f ∘L fromL2 𝕜).adjoint ∘L (toL2 𝕜) := by
  ext y; apply ext_inner_right' 𝕜; intro x; simp
  rw [f.hasAdjoint.adjoint_inner_left]
  have h : ∃ f', HasAdjoint 𝕜 f f' := ⟨_,f.hasAdjoint⟩
  simp[_root_.adjoint,h,h.choose_spec.adjoint_inner_left]

lemma HasAdjoint.adjoint_apply_zero {f : E → F} {f' : F → E}
    (hf : HasAdjoint 𝕜 f f') : f' 0 = 0 := by
  simpa using hf.adjoint_inner_left (f' 0) 0

lemma HasAdjoint.adjoint
    {f : E → F} {f' : F → E}
    (hf : HasAdjoint 𝕜 f f') : adjoint 𝕜 f = f' := by
  funext y
  apply ext_inner_right' 𝕜
  unfold _root_.adjoint
  have h : ∃ f', HasAdjoint 𝕜 f f' := ⟨f', hf⟩
  have := h.choose_spec.adjoint_inner_left
  simp_all
  simp [hf.adjoint_inner_left]

lemma HasAdjoint.map_smul {f : E → F} {f' : F → E}
    (hf : HasAdjoint 𝕜 f f') (c : 𝕜) (y : F) : f' (c • y) = c • f' y := by
  apply ext_inner_right' 𝕜
  intro x
  rw [hf.adjoint_inner_left, inner_smul_left', inner_smul_left', hf.adjoint_inner_left]

lemma HasAdjoint.map_neg {f : E → F} {f' : F → E}
    (hf : HasAdjoint 𝕜 f f') (y : F) : f' (-y) = -f' y := by
  simpa only [neg_smul, one_smul] using hf.map_smul (-1 : 𝕜) y

lemma ContinuousLinearMap.hasAdjoint_adjoint [CompleteSpace E] [CompleteSpace F]
    (f : E →L[𝕜] F) : HasAdjoint 𝕜 f (_root_.adjoint 𝕜 f) := by
  have hf := f.hasAdjoint
  rw [hf.adjoint]
  exact hf

lemma HasAdjoint.congr_adj (f : E → F) (f' g')
    (adjoint : HasAdjoint 𝕜 f g')
    (eq : g' = f') : HasAdjoint 𝕜 f f' := by simp[← eq,adjoint]

lemma hasAdjoint_id : HasAdjoint 𝕜 (fun x : E => x) (fun x => x) := by
  constructor; intros; rfl

lemma hasAdjoint_zero : HasAdjoint 𝕜 (fun _ : E => (0 : F)) (fun _ => 0) := by
  constructor; intros; simp

lemma HasAdjoint.comp {f : F → G} {g : E → F} {f' g'}
    (hf : HasAdjoint 𝕜 f f') (hg : HasAdjoint 𝕜 g g') :
    HasAdjoint 𝕜 (fun x : E => f (g x)) (fun x => g' (f' x)) := by
  constructor; intros; simp[hf.adjoint_inner_left, hg.adjoint_inner_left]

set_option backward.isDefEq.respectTransparency false in
lemma HasAdjoint.prodMk {f : E → F} {g : E → G} {f' g'}
    (hf : HasAdjoint 𝕜 f f') (hg : HasAdjoint 𝕜 g g') :
    HasAdjoint 𝕜 (fun x : E => (f x, g x)) (fun yz => f' yz.1 + g' yz.2) := by
  constructor; intros
  simp [inner_add_left',
      hf.adjoint_inner_left, hg.adjoint_inner_left]

set_option backward.isDefEq.respectTransparency false in
lemma HasAdjoint.fst {f : E → F×G} {f'} (hf : HasAdjoint 𝕜 f f') :
    HasAdjoint 𝕜 (fun x : E => (f x).1) (fun y => f' (y, 0)) := by
  constructor; intros
  simp[hf.adjoint_inner_left]

set_option backward.isDefEq.respectTransparency false in
lemma HasAdjoint.snd {f : E → F×G} {f'} (hf : HasAdjoint 𝕜 f f') :
    HasAdjoint 𝕜 (fun x : E => (f x).2) (fun z => f' (0, z)) := by
  constructor; intros
  simp[hf.adjoint_inner_left]

lemma HasAdjoint.neg {f : E → F} {f'} (hf : HasAdjoint 𝕜 f f') :
    HasAdjoint 𝕜 (fun x : E => -f x) (fun y => -f' y) := by
  constructor; intros
  simp[hf.adjoint_inner_left]

lemma HasAdjoint.add {f g : E → F} {f' g'}
    (hf : HasAdjoint 𝕜 f f') (hg : HasAdjoint 𝕜 g g') :
    HasAdjoint 𝕜 (fun x : E => f x + g x) (fun y => f' y + g' y) := by
  constructor; intros
  simp[inner_add_left', inner_add_right',
      hf.adjoint_inner_left, hg.adjoint_inner_left]

lemma HasAdjoint.sub {f g : E → F} {f' g'}
    (hf : HasAdjoint 𝕜 f f') (hg : HasAdjoint 𝕜 g g') :
    HasAdjoint 𝕜 (fun x : E => f x - g x) (fun y => f' y - g' y) := by
  constructor; intros
  simp[sub_eq_add_neg, inner_add_left', inner_add_right',
      hf.adjoint_inner_left, hg.adjoint_inner_left]

open ComplexConjugate in
lemma HasAdjoint.smul_left {f : E → F} {f'} (c : 𝕜)
    (hf : HasAdjoint 𝕜 f f') :
    HasAdjoint 𝕜 (fun x : E => c • f x) (fun y => (conj c) • f' y) := by
  constructor; intros
  simp[inner_smul_left', inner_smul_right', hf.adjoint_inner_left]

set_option backward.isDefEq.respectTransparency false in
open ComplexConjugate in
lemma HasAdjoint.smul_right {f : E → 𝕜} {f'} (v : F)
    (hf : HasAdjoint 𝕜 f f') :
    HasAdjoint 𝕜 (fun x : E => f x • v) (fun y => f' (conj ⟪y, v⟫)) := by
  constructor; intros
  simp[inner_smul_right', hf.adjoint_inner_left]

/-- The adjoint `f'` of `f` as a linear map: `HasAdjoint` determines `f'` on the right of the inner
product, so it is additive and homogeneous. -/
def HasAdjoint.toLinearMap {f : E → F} {f'} (hf : HasAdjoint 𝕜 f f') : F →ₗ[𝕜] E where
  toFun := f'
  map_add' y z := by
    apply ext_inner_right' 𝕜
    intro v
    simp only [inner_add_left', hf.adjoint_inner_left]
  map_smul' c y := by simp only [hf.map_smul, RingHom.id_apply]

@[simp]
theorem HasAdjoint.toLinearMap_apply {f : E → F} {f'} (hf : HasAdjoint 𝕜 f f') (y : F) :
    hf.toLinearMap y = f' y := rfl

/-- The adjoint `f'` of `f` as a continuous linear map, when its domain is finite-dimensional. -/
noncomputable def HasAdjoint.toContinuousLinearMap [FiniteDimensional 𝕜 F] {f : E → F} {f'}
    (hf : HasAdjoint 𝕜 f f') : F →L[𝕜] E :=
  LinearMap.toContinuousLinearMap hf.toLinearMap

@[simp]
theorem HasAdjoint.toContinuousLinearMap_apply [FiniteDimensional 𝕜 F] {f : E → F} {f'}
    (hf : HasAdjoint 𝕜 f f') (y : F) : hf.toContinuousLinearMap y = f' y := rfl

open AdjointSpace in
/-- The adjoint of a continuous linear map is continuous: `‖f' y‖² = re ⟪y, A (f' y)⟫ ≤ ‖y‖ ‖A‖ ‖f' y‖`
in the inner-product norm of `WithLp 2`, which is equivalent to the norm. -/
theorem HasAdjoint.continuous {A : E →L[𝕜] F} {f' : F → E} (hf : HasAdjoint 𝕜 A f') :
    Continuous f' := by
  let G : WithLp 2 E →L[𝕜] WithLp 2 F := (toL2 𝕜) ∘L A ∘L (fromL2 𝕜)
  let g : WithLp 2 F →ₗ[𝕜] WithLp 2 E :=
    (toL2 𝕜).toLinearMap ∘ₗ hf.toLinearMap ∘ₗ (fromL2 𝕜).toLinearMap
  have hadj : ∀ (y : WithLp 2 F) (x : WithLp 2 E), ⟪g y, x⟫ = ⟪y, G x⟫ := by
    intro y x
    simp only [g, G, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      HasAdjoint.toLinearMap_apply, ContinuousLinearMap.comp_apply]
    rw [toL2_inner_left, hf.adjoint_inner_left, ← fromL2_inner_left]
  have hb : ∀ y, ‖g y‖ ≤ ‖G‖ * ‖y‖ := by
    intro y
    have h1 : ‖g y‖ ^ 2 ≤ ‖y‖ * (‖G‖ * ‖g y‖) :=
      calc ‖g y‖ ^ 2 = RCLike.re ⟪g y, g y⟫ := norm_sq_eq_re_inner (𝕜 := 𝕜) (g y)
        _ = RCLike.re ⟪y, G (g y)⟫ := by rw [hadj]
        _ ≤ ‖y‖ * ‖G (g y)‖ := re_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖G‖ * ‖g y‖) := by gcongr; exact G.le_opNorm _
    by_cases h0 : ‖g y‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖g y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h2 : ‖g y‖ * ‖g y‖ ≤ (‖G‖ * ‖y‖) * ‖g y‖ := by nlinarith [h1]
      exact le_of_mul_le_mul_right h2 hpos
  have hg : Continuous g := AddMonoidHomClass.continuous_of_bound g ‖G‖ hb
  have e : f' = fun y => fromL2 𝕜 (g (toL2 𝕜 y)) := by funext y; rfl
  rw [e]
  exact (fromL2 𝕜).continuous.comp (hg.comp (toL2 𝕜).continuous)

/-- The adjoint `f'` of a continuous linear map `A` as a continuous linear map. -/
noncomputable def HasAdjoint.clm {A : E →L[𝕜] F} {f' : F → E} (hf : HasAdjoint 𝕜 A f') :
    F →L[𝕜] E :=
  ⟨hf.toLinearMap, hf.continuous⟩

@[simp]
theorem HasAdjoint.clm_apply {A : E →L[𝕜] F} {f' : F → E} (hf : HasAdjoint 𝕜 A f') (y : F) :
    hf.clm y = f' y := rfl

/-- The adjoint of a finite sum of maps is the sum of the adjoints. -/
theorem HasAdjoint.sum {ι : Type*} [Fintype ι] {f : ι → E → F} {f' : ι → F → E}
    (hf : ∀ i, HasAdjoint 𝕜 (f i) (f' i)) :
    HasAdjoint 𝕜 (fun x => ∑ i, f i x) (fun y => ∑ i, f' i y) := by
  constructor
  intro x y
  rw [sum_inner', inner_sum']
  exact Finset.sum_congr rfl fun i _ => (hf i).adjoint_inner_left x y
