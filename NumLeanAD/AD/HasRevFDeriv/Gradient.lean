/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasRevFDeriv.Basic
public import NumLeanAD.Meta.Notation.Deriv
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The gradient of reverse mode is Mathlib's `gradient`

`∇ x, f x` is `fun x => (revFDeriv K f x).2 1`, the pullback of the derivative at the cotangent `1`. On a complete
inner product space that is Mathlib's `gradient f`, the vector that represents `fderiv f x`
(`revFDeriv_snd_one_eq_gradient`, `nabla_eq_gradient`). No differentiability is assumed: where `f` is not
differentiable both sides are `0`.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (HasAdjoint)

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The adjoint of a continuous linear functional `L` is `y ↦ y • v`, `v` its Riesz representative. -/
theorem hasAdjoint_toDual_symm (L : E →L[𝕜] 𝕜) :
    HasAdjoint 𝕜 L (fun y => y • (InnerProductSpace.toDual 𝕜 E).symm L) where
  adjoint_inner_left x y := by
    rw [inner_smul_left, InnerProductSpace.toDual_symm_apply, RCLike.inner_apply, mul_comm]

/-- **The pullback of the derivative of a scalar function at `1` is its gradient.** -/
theorem revFDeriv_snd_one_eq_gradient (f : E → 𝕜) (x : E) : (revFDeriv 𝕜 f x).2 1 = gradient f x := by
  have h : (revFDeriv 𝕜 f x).2 = _ := (hasAdjoint_toDual_symm (fderiv 𝕜 f x)).adjoint
  rw [h]
  exact one_smul _ _

end RCLike

section Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_default_scalar ℝ

/-- **`∇ x, f x` is the gradient of `f`**, for `f : E → ℝ` on a complete real inner product space. -/
theorem nabla_eq_gradient (f : E → ℝ) : (∇ x, f x) = gradient f :=
  funext (revFDeriv_snd_one_eq_gradient f)

end Real

end NumLeanAD
