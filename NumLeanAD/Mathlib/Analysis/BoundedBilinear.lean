/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bilinear maps out of finite-dimensional spaces are bounded

A bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G` with `E` and `F` finite-dimensional is an
`IsBoundedBilinearMap`: each partial map is continuous
(`LinearMap.continuous_of_finiteDimensional`), and so is `E → (F →L[𝕜] G)`, which gives the
bound. The tensor kernels `matVecMul`, `vecMatMul`,
`matMul` are bilinear in finite dimensions and take their derivatives from this.
-/

@[expose] public section

namespace LinearMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The continuous bilinear map of a bilinear map out of finite-dimensional spaces. -/
noncomputable def toContinuousLinearMap₂ (B : E →ₗ[𝕜] F →ₗ[𝕜] G) : E →L[𝕜] F →L[𝕜] G :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (F →ₗ[𝕜] G) ≃ₗ[𝕜] (F →L[𝕜] G)).toLinearMap ∘ₗ B)

/-- `toContinuousLinearMap₂ B` applies as `B`. -/
@[simp]
theorem toContinuousLinearMap₂_apply (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (x : E) (y : F) :
    toContinuousLinearMap₂ B x y = B x y := rfl

/-- A bilinear map out of finite-dimensional spaces is bounded: `(x, y) ↦ B x y` is
`IsBoundedBilinearMap`, by `toContinuousLinearMap₂`. -/
theorem isBoundedBilinearMap_of_finiteDimensional (B : E →ₗ[𝕜] F →ₗ[𝕜] G) :
    IsBoundedBilinearMap 𝕜 fun p : E × F => B p.1 p.2 :=
  (toContinuousLinearMap₂ B).isBoundedBilinearMap

end LinearMap
