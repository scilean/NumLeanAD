/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.AdjointSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.FiniteDimension
/-!

# Additions to NumLean's `AdjointSpace` and `HasAdjoint`

NumLeanAD states its reverse-mode relations over NumLean's `AdjointSpace 𝕜 E` (a `Prop` over a given `Inner 𝕜 E`:
an inner product up to norm equivalence) and NumLean's `HasAdjoint 𝕜 f f'`, `adjoint` and their calculus. This file
adds what NumLean does not have, in NumLean's namespace and with its naming:

* `AdjointSpace.inner_sub_left`, `inner_sub_right`, `inner_sum`, `sum_inner`: the inner product of differences and
  of finite sums;
* `HasAdjoint.toLinearMap`, `HasAdjoint.continuous`, `HasAdjoint.clm`: the adjoint of a continuous linear map is a
  continuous linear map; `HasAdjoint.sum`: the adjoint of a finite sum.

-/

@[expose] public section

namespace NumLean

open scoped NumLean.AdjointSpace
open NumLean.AdjointSpace

variable {𝕜 : Type*} {E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Inner 𝕜 E] [AdjointSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Inner 𝕜 F] [AdjointSpace 𝕜 F]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-! ### The inner product -/

protected lemma AdjointSpace.inner_sub_left (x y z : E) : ⟪x - y, z⟫ = ⟪x, z⟫ - ⟪y, z⟫ :=
  _root_.inner_sub_left (E := WithLp 2 E) _ _ _

protected lemma AdjointSpace.inner_sub_right (x y z : E) : ⟪x, y - z⟫ = ⟪x, y⟫ - ⟪x, z⟫ :=
  _root_.inner_sub_right (E := WithLp 2 E) _ _ _

@[simp]
protected lemma AdjointSpace.inner_sum {ι : Type*} (s : Finset ι) (x : E) (g : ι → E) :
    ⟪x, ∑ i ∈ s, g i⟫ = ∑ i ∈ s, ⟪x, g i⟫ :=
  map_sum (AddMonoidHom.mk' (fun y => ⟪x, y⟫) (AdjointSpace.inner_add_right x)) g s

protected lemma AdjointSpace.sum_inner {ι : Type*} (s : Finset ι) (g : ι → E) (x : E) :
    ⟪∑ i ∈ s, g i, x⟫ = ∑ i ∈ s, ⟪g i, x⟫ :=
  map_sum (AddMonoidHom.mk' (fun y => ⟪y, x⟫) fun y z => AdjointSpace.inner_add_left y z x) g s

/-! ### The adjoint as a continuous linear map -/

/-- The adjoint `f'` of `f` as a linear map: `HasAdjoint` determines `f'` on the right of the inner
product, so it is additive and homogeneous. -/
def HasAdjoint.toLinearMap {f : E → F} {f'} (hf : HasAdjoint 𝕜 f f') : F →ₗ[𝕜] E where
  toFun := f'
  map_add' y z := by
    apply AdjointSpace.ext_inner_right 𝕜
    intro v
    simp only [AdjointSpace.inner_add_left, hf.adjoint_inner_left]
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

/-- The adjoint of a continuous linear map is continuous:
`‖f' y‖² = re ⟪y, A (f' y)⟫ ≤ ‖y‖ ‖A‖ ‖f' y‖` in the inner-product norm of `WithLp 2`, which is
equivalent to the norm. -/
theorem HasAdjoint.continuous {A : E →L[𝕜] F} {f' : F → E} (hf : HasAdjoint 𝕜 A f') :
    Continuous f' := by
  let G : WithLp 2 E →L[𝕜] WithLp 2 F := (toL2 𝕜) ∘L A ∘L (fromL2 𝕜)
  let g : WithLp 2 F →ₗ[𝕜] WithLp 2 E :=
    (toL2 𝕜).toLinearMap ∘ₗ hf.toLinearMap ∘ₗ (fromL2 𝕜).toLinearMap
  have hadj : ∀ (y : WithLp 2 F) (x : WithLp 2 E), ⟪g y, x⟫ = ⟪y, G x⟫ := by
    intro y x
    simp only [g, G, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      HasAdjoint.toLinearMap_apply, ContinuousLinearMap.comp_apply]
    exact hf.adjoint_inner_left (fromL2 𝕜 x) (fromL2 𝕜 y)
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
  rw [AdjointSpace.sum_inner, AdjointSpace.inner_sum]
  exact Finset.sum_congr rfl fun i _ => (hf i).adjoint_inner_left x y

end NumLean
