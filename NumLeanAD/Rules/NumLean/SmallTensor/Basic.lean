/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Scalar
public import NumLeanAD.Mathlib.AdjointSpace.Adjoint
public import NumLean

/-!
# `SmallTensor` in the analytic hierarchy

NumLean's `SmallTensor R s` (a fixed-shape tensor in the representation the scalar's family chooses,
unboxed and unrolled at `Float64`) has `AddCommGroup`, `Module R` (`SmallTensor/Module.lean`) and
`linearEquivFun : SmallTensor R s ≃ₗ[R] (FinHTuple s → R)`, but no Mathlib norm. Here, at an
`RCLike R`, the inner product pulled back along `linearEquivFun` from `EuclideanSpace R (FinHTuple
s)`: `core`, then `NormedAddCommGroup` and `InnerProductSpace` from it. At a lawful real
scalar (`letI := rclikeOfOps R`) the module's `+` and `•` are NumLean's operations at
reducible-and-instances transparency (pinned below), and the inner product is `SmallTensor.dot`
(`inner_eq_dot`). At rank 1 NumLean has its own `Inner` (`SmallTensor.instInner`, the `dot`), the one
instance resolution finds; `instAdjointSpace` proves the laws of `AdjointSpace` for it.

Why: `ba`'s 2-, 3- and 11-vectors as `SmallTensor` make its primal 7.25× faster, as fast as the C++
(`docs/performance/primals.md`, 2026-11-17, E5); the AD rules are in `SmallTensor/Rules.lean`.
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace NumLeanAD.SmallTensorAD

open NumLean NumLean.Tensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank}
  {s : Shape r}

/-- The inner product of `SmallTensor R s`: `EuclideanSpace`'s, along `linearEquivFun`. -/
@[instance_reducible]
noncomputable def core [RCLike R] : InnerProductSpace.Core R (SmallTensor R s) where
  inner x y := inner R (WithLp.toLp 2 (SmallTensor.linearEquivFun x))
    (WithLp.toLp 2 (SmallTensor.linearEquivFun y) : EuclideanSpace R (FinHTuple s))
  conj_inner_symm x y := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  add_left x y z := by simp [map_add, inner_add_left]
  smul_left x y c := by simp [map_smul, inner_smul_left]
  definite x h := by
    have := inner_self_eq_zero.mp h
    simpa using this

@[instance_reducible] noncomputable instance instNormedAddCommGroup [RCLike R] :
    NormedAddCommGroup (SmallTensor R s) :=
  core.toNormedAddCommGroup

@[instance_reducible] noncomputable instance instInnerProductSpace [RCLike R] :
    InnerProductSpace R (SmallTensor R s) :=
  InnerProductSpace.ofCore core.toCore

instance instFiniteDimensional [RCLike R] : FiniteDimensional R (SmallTensor R s) :=
  LinearEquiv.finiteDimensional SmallTensor.linearEquivFun.symm

/-- The inner product entrywise, over the tuple indices. -/
theorem inner_eq_sum [RCLike R] (x y : SmallTensor R s) :
    inner R x y = ∑ i : FinHTuple s, inner R x[i] y[i] := by
  change inner R (WithLp.toLp 2 (SmallTensor.linearEquivFun x))
    (WithLp.toLp 2 (SmallTensor.linearEquivFun y) : EuclideanSpace R (FinHTuple s)) = _
  rw [PiLp.inner_apply]
  rfl

/-- The inner product of `instInnerProductSpace` on vectors entrywise, over `Fin n`. At rank 1
`inner R x y` elaborates to NumLean's `SmallTensor.instInner` (`dot`), so this one is named. -/
theorem core_inner_eq_sum_fin [RCLike R] {n : Nat} (x y : SmallTensor R h(n)) :
    @inner R (SmallTensor R h(n)) InnerProductSpace.toInner x y =
      ∑ i : Fin n, inner R x[(i : ℕ)] y[(i : ℕ)] :=
  (inner_eq_sum x y).trans (Fintype.sum_equiv (FinHTuple.leafEquiv n).symm _ _ fun _ => rfl).symm

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]
  {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs]

/-- At a real scalar the inner product of `instInnerProductSpace` on vectors is `dot` (NumLean's
`SmallTensor.instInner`). -/
theorem inner_eq_dot {n : Nat} (x y : SmallTensor R h(n)) :
    letI := rclikeOfOps R
    @inner R (SmallTensor R h(n)) InnerProductSpace.toInner x y = x.dot y := by
  letI := rclikeOfOps R
  rw [core_inner_eq_sum_fin]
  simp [SmallTensor.dot, conj_eq_self, mul_comm]

/-- Vectors with NumLean's inner product `SmallTensor.instInner` are an `AdjointSpace` at a lawful real
scalar (`dot` does not conjugate, so not at a complex one). -/
instance instAdjointSpace {n : Nat} :
    letI := rclikeOfOps R; AdjointSpace R (SmallTensor R h(n)) := by
  letI := rclikeOfOps R
  have e : (InnerProductSpace.toInner : Inner R (SmallTensor R h(n))) = innerSmallTensorOfROps :=
    congrArg Inner.mk (funext₂ inner_eq_dot)
  exact e ▸ instAdjointSpaceOfInnerProductSpace

/-- The inner product of vectors entrywise, over `Fin n`. -/
theorem inner_eq_sum_fin {n : Nat} (x y : SmallTensor R h(n)) :
    letI := rclikeOfOps R; inner R x y = ∑ i : Fin n, inner R x[(i : ℕ)] y[(i : ℕ)] := by
  letI := rclikeOfOps R
  exact (inner_eq_dot x y).symm.trans (core_inner_eq_sum_fin x y)

/-- The module's `+` is NumLean's at reducible-and-instances transparency. -/
example {n : Nat} (x y : SmallTensor R h(n)) :
    letI := rclikeOfOps R
    (x + y : SmallTensor R h(n)) = @HAdd.hAdd _ _ _
      (@instHAdd _ (NormedAddCommGroup.toAddCommGroup.toAddCommMonoid.toAddMonoid.toAddSemigroup.toAdd))
      x y := by
  letI := rclikeOfOps R
  with_reducible_and_instances rfl

/-- The module's `•` is NumLean's at reducible-and-instances transparency. -/
example {n : Nat} (c : R) (x : SmallTensor R h(n)) :
    letI := rclikeOfOps R
    (c • x : SmallTensor R h(n)) = @HSMul.hSMul _ _ _ (@instHSMul _ _
      (NormedSpace.toModule (𝕜 := R) (E := SmallTensor R h(n))).toDistribMulAction.toMulAction.toSMul)
      c x := by
  letI := rclikeOfOps R
  with_reducible_and_instances rfl

end NumLeanAD.SmallTensorAD
