/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Mathlib.AdjointSpace.Adjoint
public import NumLean

/-!
# NumLean's `Tensor` in NumLeanAD's analytic hierarchy

A NumLean program is generic in a real scalar `R` with `[RealModelOps R Rs]` (the operations,
which `Float64` has). The AD relations are stated over `[RCLike K]` and Mathlib's normed spaces,
which `Tensor` has only at the lawful tier `[ToReal R] [LawfulRealModelOps R]`, through NumLean's
bridge `rclikeOfRCOps R : RCLike R` (a `def`, not an instance: `RCLike` has a `semiOutParam`).
With `letI := rclikeOfRCOps R` in scope, `R^[n]` is a `NormedSpace R`, an `InnerProductSpace R`
(`inner x y = x.dot y` by `rfl`) and, through NumLean's instance of an inner product space, an
`AdjointSpace R`. The `example`s below pin that, at a generic
`R` and at `ℝ`, where `rclikeOfRCOps ℝ` is Mathlib's `RCLike ℝ` at instance transparency.

`AdjointSpace`, `HasAdjoint` and `adjoint` are NumLean's (`NumLean/Mathlib/AdjointSpace/`); the
modules under `NumLeanAD/Rules/NumLean/` open the names they use, never `open NumLean` wholesale.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace)

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps LawfulROps rclikeOfRCOps)

/-- NumLean's `rclikeOfRCOps R` at the real scalar `R` itself, with the reducibility of an
instance. `rclikeOfRCOps` is `@[reducible]`, which the engine's matcher (`Sym`) unfolds in a
pattern into a structure literal with binders, so a rule stated with it cannot expose the
arguments `[ToReal R] [LawfulROps R]` to the pattern compiler (a NumLean gap); at
`instances` transparency this wrapper still unfolds, so `assuming`'s normalization and the `rfl`s
at `ℝ` see through it. Every rule, test and `assuming` binder is stated with
`letI := rclikeOfOps R`. -/
@[instance_reducible]
noncomputable def rclikeOfOps (R : Type) [ROps R] [ToReal R] [LawfulROps R] : RCLike R :=
  rclikeOfRCOps R

/-- `Star K` of a scalar from its operations, ahead of Mathlib's `InvolutiveStar.toStar`. With
`letI := rclikeOfOps R` in scope both paths exist and instance resolution takes Mathlib's first:
`Star R` then goes through `StarRing R` and wanders the order and category hierarchies at `R`, 2.5
million heartbeats where this instance takes 5 thousand. `Star R` is a premise of NumLean's
`Tensor.instAddCommGroup`, so of every `AddZeroClass`, `AddCommMonoid` and `AddCommGroup` of a
tensor and of a product with one (`AddZeroClass (R^[b])`: 2642 thousand heartbeats to 92), which
the engine's simp tier and every generated statement of `autodiff` ask for (2026-11-11,
`docs/design/engine.md`; a NumLean gap). The instance found is the operations' `star`, the one a
term elaborated without the laws has, so `assuming` has one instance fewer to normalize. -/
instance (priority := high) starOfRCOps.{u, v} {R : Type u} {K : Type v} [NumLean.FieldOps R]
    [NumLean.RCOps R K] : Star K := NumLean.RCOps.toStar

/-! ### `Inner` in few steps

Each instance found counts towards `synthInstance.maxSize` (default 128), and a product adds up the counts of its
factors. `AdjointSpace K X` takes `Inner K X` as an argument, so a statement over a product asks for it. NumLean's
instances reach `Star`, `RingOps` or `Add` of the scalar through several classes, at every factor: eight tensors or
six small vectors were too many. These are the same instances, stated at `ROps R` or `RCLike K` (E44 in
`docs/design/engine-limits.md`; the limits are tested in `WideTupleTest`). They are here, below every rule, so that all
rules and all goals have them: the engine compares instance arguments structurally. -/

/-- NumLean's `dot` on tensors at a real scalar. -/
instance (priority := high) innerTensorOfROps {R Rs I : Type} {nI : ℕ} [NumLean.ArrayType Rs R]
    [NumLean.HasDefaultFlatRepr R Rs] [ROps R] [NumLean.TensorRingOps Rs R] [NumLean.IndexType I nI] :
    Inner R (Tensor R I) := Tensor.instInnerTensor

/-- NumLean's `dot` on small vectors at a real scalar. -/
instance (priority := high) innerSmallTensorOfROps {R : Type} [ROps R]
    {Ss : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Ss] {n : ℕ} :
    Inner R (NumLean.SmallTensor R h(n)) := NumLean.SmallTensor.instInner

/-- NumLean's inner product of a product at a real scalar. -/
instance (priority := high) innerProdOfROps {R A B : Type*} [ROps R] [Inner R A] [Inner R B] : Inner R (A × B) :=
  NumLean.instInnerProd

/-- Mathlib's inner product of a scalar. -/
noncomputable instance (priority := high) innerSelfOfRCLike {K : Type*} [RCLike K] : Inner K K :=
  InnerProductSpace.toInner

section Generic

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}

noncomputable example : NormedAddCommGroup (R^[n]) := inferInstance

noncomputable example : letI := rclikeOfOps R; NormedSpace R (R^[n]) := by
  letI := rclikeOfOps R; infer_instance

noncomputable example : letI := rclikeOfOps R; InnerProductSpace R (R^[n]) := by
  letI := rclikeOfOps R; infer_instance

example : letI := rclikeOfOps R; AdjointSpace R (R^[n]) := by
  let := rclikeOfOps R; infer_instance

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
example : AdjointSpace ℝ (ℝ^[n]) := inferInstance

/-- The generic instances at `R := ℝ` are the `ℝ` ones. -/
example : (letI := rclikeOfOps ℝ; (inferInstance : InnerProductSpace ℝ (ℝ^[n]))) =
    (inferInstance : InnerProductSpace ℝ (ℝ^[n])) := by
  with_reducible_and_instances rfl

end Real

end NumLeanAD
