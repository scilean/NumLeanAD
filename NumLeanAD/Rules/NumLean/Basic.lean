module

public import NumLeanAD.Mathlib.AdjointSpace.Basic
public import NumLean

/-!
# NumLean's `Tensor` in NumLeanAD's analytic hierarchy

A NumLean program is generic in a real scalar `R` with `[RealModelOps R Rs]` (the operations,
which `Float64` has). The AD relations are stated over `[RCLike K]` and Mathlib's normed spaces,
which `Tensor` has only at the lawful tier `[ToReal R] [LawfulRealModelOps R]`, through NumLean's
bridge `rclikeOfRCOps R : RCLike R` (a `def`, not an instance: `RCLike` has a `semiOutParam`).
With `letI := rclikeOfRCOps R` in scope, `R^[n]` is a `NormedSpace R`, an `InnerProductSpace R`
(`inner x y = x.dot y` by `rfl`) and, through NumLeanAD's generic instance, an
`AdjointSpace R` (`_root_.AdjointSpace`, NumLeanAD's). The `example`s below pin that, at a generic
`R` and at `ℝ`, where `rclikeOfRCOps ℝ` is Mathlib's `RCLike ℝ` at instance transparency.

NumLean has its own `NumLean.AdjointSpace` and `NumLean.HasAdjoint` (`ai/notes/numlean_gaps.md`);
the modules under `NumLeanAD/Rules/NumLean/` name NumLeanAD's (`_root_.AdjointSpace`) explicitly and
never `open NumLean` wholesale.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps LawfulROps rclikeOfRCOps)

/-- NumLean's `rclikeOfRCOps R` at the real scalar `R` itself, with the reducibility of an
instance. `rclikeOfRCOps` is `@[reducible]`, which the engine's matcher (`Sym`) unfolds in a
pattern into a structure literal with binders, so a rule stated with it cannot expose the
arguments `[ToReal R] [LawfulROps R]` to the pattern compiler (`ai/notes/numlean_gaps.md`); at
`instances` transparency this wrapper still unfolds, so `assuming`'s normalization and the `rfl`s
at `ℝ` see through it. Every rule, test and `assuming` binder is stated with
`letI := rclikeOfOps R`. -/
@[instance_reducible]
noncomputable def rclikeOfOps (R : Type) [ROps R] [ToReal R] [LawfulROps R] : RCLike R :=
  rclikeOfRCOps R

section Generic

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}

noncomputable example : NormedAddCommGroup (R^[n]) := inferInstance

noncomputable example : letI := rclikeOfOps R; NormedSpace R (R^[n]) := by
  letI := rclikeOfOps R; infer_instance

noncomputable example : letI := rclikeOfOps R; InnerProductSpace R (R^[n]) := by
  letI := rclikeOfOps R; infer_instance

noncomputable example : letI := rclikeOfOps R; _root_.AdjointSpace R (R^[n]) := by
  letI := rclikeOfOps R; infer_instance

/-- The inner product of the `AdjointSpace` is NumLean's `dot`. -/
example (x y : R^[n]) : letI := rclikeOfOps R; @inner R (R^[n]) _ x y = x.dot y := rfl

end Generic

section Real

variable {n : ℕ}

example : rclikeOfRCOps ℝ = (inferInstance : RCLike ℝ) := by
  with_reducible_and_instances rfl

example : rclikeOfOps ℝ = (inferInstance : RCLike ℝ) := by
  with_reducible_and_instances rfl

noncomputable example : NormedAddCommGroup (ℝ^[n]) := inferInstance
noncomputable example : NormedSpace ℝ (ℝ^[n]) := inferInstance
noncomputable example : InnerProductSpace ℝ (ℝ^[n]) := inferInstance
noncomputable example : _root_.AdjointSpace ℝ (ℝ^[n]) := inferInstance

/-- The generic instances at `R := ℝ` are the `ℝ` ones. -/
example : (letI := rclikeOfOps ℝ; (inferInstance : InnerProductSpace ℝ (ℝ^[n]))) =
    (inferInstance : InnerProductSpace ℝ (ℝ^[n])) := by
  with_reducible_and_instances rfl

end Real

end NumLeanAD
