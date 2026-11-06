module

import NumLeanADNumLean
meta import NumLean

/-!
# The derivative notation `∂`, `∂>`, `<∂`, `∇`

What each form elaborates to (`#check`, pinned), the computing variants `∇!`, `<∂!`, `∂>!` at `ℝ`,
several variables at once, and a gradient written with `∇!` at a generic scalar, extracted with
`assuming` and run at `Float64`.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64)
open scoped NumLean
open NumLeanAD

section Real

set_default_scalar ℝ

variable (f : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (a b : ℝ)

/-! ### What the forms mean -/

/-- info: revFDeriv ℝ fun x => x * x : ℝ → ℝ × (ℝ → ℝ) -/
#guard_msgs in
#check <∂ x : ℝ, x * x

/-- info: revFDeriv ℝ (fun x => x * x) a : ℝ × (ℝ → ℝ) -/
#guard_msgs in
#check <∂ (x := a), x * x

/-- info: fwdFDeriv ℝ (fun x => x * x) a b : ℝ × ℝ -/
#guard_msgs in
#check ∂> (x := a; b), x * x

/-- info: (revFDeriv ℝ (fun x => x * x) a).2 1 : ℝ -/
#guard_msgs in
#check ∇ (x := a), x * x

/-- info: (revFDeriv ℝ f (a, b)).2 1 : ℝ × ℝ -/
#guard_msgs in
#check ∇ f (a, b)

/-- info: deriv g a : ℝ -/
#guard_msgs in
#check ∂ g a

/-! ### Computing -/

/-- The gradient of `x ↦ x * x` at `a` is `2 a` (the engine's `a * 1 + a * 1` form). -/
example : (∇! (x := a), x * x) = a + a := by
  simp only [mul_one]

/-- Several variables: the gradient of `(x, y) ↦ x * y` at `(a, b)` is `(b, a)`. -/
example : (∇! (x := a) (y := b), x * y) = (b, a) := by
  simp

/-- Forward mode: the value and the derivative of `x ↦ x * x` at `a` in the direction `1`. -/
example : (∂>! (x := a; 1), x * x) = (a * a, a + a) := by
  simp

end Real

section Generic

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

/-- The gradient of `x ↦ ⟪x, A x⟫`, written with `∇!` and extracted as an Ops-tier program. -/
def gradQuad {n : ℕ} (A : R^[n, n]) (x : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    ∇! (x' := x), x'.dot (A *ᵥ x')

end Generic

/-- `A = [[1, 2], [3, 4]]`, `x = (1, 1)`: the gradient `(A + Aᵀ) x = (7, 13)`. -/
def A22 : Float64^[2, 2] := ⊞ (ij : Fin 2 × Fin 2) => (ij.1.val * 2 + ij.2.val + 1 : Float64)

/-- info: [7.000000,13.000000] -/
#guard_msgs in
#eval gradQuad A22 ⊞[1.0, 1.0]
