/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Scalar
public import NumLeanAD.Rules.NumLean.RealFun
public import NumLeanAD.Rules.NumLean.Positivity

/-!
# Side conditions from a hypothesis on the data

The division, `log` and `sqrt` rules carry the side condition `∀ x, g x ≠ 0` over the whole domain
of the function (`AD/HasRevFDeriv.lean`, `Rules/RealFun.lean`). When it holds only on the data
(the depth of a point in front of a camera, the length of a rotation vector), the eval states it as
a hypothesis of its `autodiff` primitives (`(assuming := (h : ∀ rot : R^[3], 0 < rot.dot rot))`,
`docs/design/tensor-rules.md`, "Open"), asserts it on its inputs at run time, and discharges the
rules' conditions from it with `(disch := intros; first | assumption | exact
Scalar.ne_zero_of_pos (h _) | exact Scalar.sqrt_ne_zero_of_pos (h _))`: the lemmas here turn the
positivity of a scalar into the `≠ 0` of the scalar and of its square root, at a lawful real
scalar read through `toReal`.
-/

@[expose] public section

-- The proofs put `rclikeOfOps R` in scope with `letI`.
set_option linter.style.haveILetI false

namespace NumLeanAD.Scalar

open NumLean (ROps ToReal LawfulROps LawfulRCOps)
open NumLean.ToReal (toReal)

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]

/-- `0 < x` at the scalar is `0 < toReal x` (`RCLike.pos_iff` at `rclikeOfOps R`, whose order is
the operations' order). -/
theorem toReal_pos_of_pos {x : R} (h : 0 < x) : 0 < toReal x := by
  letI := rclikeOfOps R
  have := ((RCLike.pos_iff (K := R)).mp h).1
  rwa [re_eq_toReal] at this

/-- `x ≠ 0` when `0 < x`. -/
theorem ne_zero_of_pos {x : R} (h : 0 < x) : x ≠ 0 :=
  ne_zero_of_toReal_pos (toReal_pos_of_pos h)

/-- `√x ≠ 0` when `0 < x`. -/
theorem sqrt_ne_zero_of_pos {x : R} (h : 0 < x) : ROps.sqrt x ≠ 0 := by
  intro h0
  have := congrArg toReal h0
  rw [toReal_sqrt', LawfulRCOps.toReal_zero (K := R)] at this
  exact (Real.sqrt_pos.mpr (toReal_pos_of_pos h)).ne' this

end NumLeanAD.Scalar
