module

public import NumLeanAD.Mathlib.AdjointSpace.Basic
public import NumLean.Mathlib.AdjointSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# `HasAdjoint`: NumLean's, and the lemmas NumLeanAD adds

The relation is NumLean's `NumLean.HasAdjoint 𝕜 f f'`, with its calculus (`comp`, `prodMk`, `fst`,
`snd`, `add`, `smul_left`, …). Here: the adjoint as a linear map and, when the domain is
finite-dimensional, as a continuous linear map; the continuity of the adjoint of a continuous linear
map (`HasAdjoint.clm`, what the reverse relations store); the adjoint of a finite sum.
-/

@[expose] public section

namespace NumLean

open scoped NumLean.AdjointSpace
open NumLean.AdjointSpace

variable {𝕜 : Type*} {E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Inner 𝕜 E] [AdjointSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Inner 𝕜 F] [AdjointSpace 𝕜 F]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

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

open AdjointSpace in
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
    -- `⟪toL2 a, b⟫ = ⟪a, fromL2 b⟫` and back, by `rfl`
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
