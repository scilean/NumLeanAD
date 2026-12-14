/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD

/-!
# `∇` is Mathlib's `gradient`

`revFDeriv_snd_one_eq_gradient` on the quadratic form of the SciLean website: a gradient computed as a program
over a generic scalar is, at `ℝ`, Mathlib's `gradient`.
-/

open NumLean NumLeanAD

section Generic

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

/-- The gradient of `x ↦ ⟪x, A x⟫`, a program generic in the scalar. -/
def gradQuad {n : ℕ} (A : R^[n, n]) (x : R^[n]) : R^[n] :=
  ∇! (x' := x), x'.dot (A *ᵥ x')

theorem gradQuad_spec [ToReal R] [LawfulRealModelOps R] {n : ℕ} (A : R^[n, n]) (x : R^[n]) :
    gradQuad A x = ∇ (x' := x), x'.dot (A *ᵥ x') := by
  unfold gradQuad
  conv => rhs; autodiff

end Generic

example {n : ℕ} (A : ℝ^[n, n]) (x : ℝ^[n]) :
    gradQuad A x = gradient (fun x' => x'.dot (A *ᵥ x')) x := by
  rw [gradQuad_spec, revFDeriv_snd_one_eq_gradient]

set_default_scalar ℝ

/-- The form as functions, on any complete real inner product space. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) :
    (∇ x, f x) = gradient f := nabla_eq_gradient f
