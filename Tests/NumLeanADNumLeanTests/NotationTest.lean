/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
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
example : (∇! (x := a), x * x) = a + a := rfl

/-- Several variables: the gradient of `(x, y) ↦ x * y` at `(a, b)` is `(b, a)`. -/
example : (∇! (x := a) (y := b), x * y) = (b, a) := by
  simp

/-- Forward mode: the value and the derivative of `x ↦ x * x` at `a` in the direction `1`. -/
example : (∂>! (x := a; 1), x * x) = (a * a, a + a) := by
  simp

-- the scalar derivative by forward mode, direction `1`: `∂! (x : ℝ), x ^ 2`
/-- info: fun x =>
  have y₂ := ↑2 * x ^ (2 - 1);
  y₂ : ℝ → ℝ -/
#guard_msgs in
#check ∂! (x : ℝ), x ^ 2

/-- At a point, and with a direction for any variable. -/
example : (∂! (x := a), x * x) = a + a := rfl
example : (∂! (x := (a, b); (1, 0)), x.1 * x.2) = b := by simp

-- the computed gradient is plain arithmetic: the pullback's body at `1`
/-- info: have y₁ := a;
have y₁_1 := b;
have dy₁ := y₁;
have dy₂ := y₁_1;
(dy₂, dy₁) : ℝ × ℝ -/
#guard_msgs in
#check ∇! (x := a) (y := b), x * y

end Real

section Generic

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

/-- The gradient of `x ↦ ⟪x, A x⟫`, written with `∇!`: at a scalar with only its operations it is
computed under `assuming lawful R`, and the result is a program over the operations. -/
def gradQuad {n : ℕ} (A : R^[n, n]) (x : R^[n]) : R^[n] := ∇! (x' := x), x'.dot (A *ᵥ x')

/-- The same with the assumptions written out, `assuming lawful R in`. -/
def gradQuad' {n : ℕ} (A : R^[n, n]) (x : R^[n]) : R^[n] :=
  assuming lawful R in (∇ (x' := x), x'.dot (A *ᵥ x')) rewrite_by autodiff

example {n : ℕ} (A : R^[n, n]) (x : R^[n]) : gradQuad A x = gradQuad' A x := rfl

-- a plain derivative needs the lawful view of `R`, which a program over the operations does not
-- have
/--
error: ∇: a derivative needs the scalar `R` to be a real field, and here it has only its operations (no `RCLike R`, no `[ToReal R] [LawfulRealModelOps R]` to build one from). To compute a program, use the `!` form (∇! …), which computes the derivative under the lawful assumptions and checks that the program does not depend on them; to state a fact about the derivative, add `[ToReal R] [LawfulRealModelOps R]` to the context.
-/
#guard_msgs in
noncomputable def gradPlain {n : ℕ} (x : R^[n]) : R^[n] := ∇ (x' := x), x'.dot x'

/-- With the lawful classes in context, the plain form states the derivative (`letI :=
rclikeOfOps R` added by the notation): `gradQuad` is the gradient. -/
theorem gradQuad_spec [ToReal R] [LawfulRealModelOps R] {n : ℕ} (A : R^[n, n]) (x : R^[n]) :
    gradQuad A x = ∇ (x' := x), x'.dot (A *ᵥ x') := by
  unfold gradQuad
  conv => rhs; autodiff

end Generic

/-- `A = [[1, 2], [3, 4]]`, `x = (1, 1)`: the gradient `(A + Aᵀ) x = (7, 13)`. -/
def A22 : Float64^[2, 2] := ⊞ (ij : Fin 2 × Fin 2) => (ij.1.val * 2 + ij.2.val + 1 : Float64)

/-- info: [7.000000,13.000000] -/
#guard_msgs in
#eval gradQuad A22 ⊞[1.0, 1.0]
