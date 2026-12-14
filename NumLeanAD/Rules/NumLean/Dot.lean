/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Basic
public import NumLeanAD.Rules.NumLean.Scalar
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.InnerProductSpace.Basic
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
meta import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr

/-!
# The derivative rules of `Tensor.dot`

`x.dot y = ⟪x, y⟫` is `R`-bilinear at a NumLean real scalar `R` (`star = id`, `LawfulROps.star_eq`)
and bounded by Cauchy–Schwarz, so it is an `IsBoundedBilinearMap R` with the derivative
`(dx, dy) ↦ ⟪x, dy⟫ + ⟪dx, y⟫`, whose adjoint is `dr ↦ (dr • y, dr • x)`.

The rules are `fn` rules in the shape of `HMul.hMul.arg_a0a1.*` (`fun x => (f x).dot (g x)` with a
premise per argument): the engine compiles a rule from the body `c … (fᵢ x) …`, and a pair-form
statement `fun xy => xy.1.dot xy.2` is of no compiled kind (`Rule.lean`, `compileHead`). They are
stated over a general index type `I` (`Tensor R I`, which `R^[n]` is at `I := Fin n`), at a generic
lawful real scalar `R` (its component classes, see below) and `letI := rclikeOfOps R`, which
`letI` inlines: the statement is a plain application with
`rclikeOfOps R` at every `RCLike R`, so a goal stated the same way matches syntactically, and
the normed-space binders of the domain `X` come after the `letI`, inside the statement. The
witnesses use only `dot` and `•` (Ops tier); which `SMul` instance the elaborator picks under the
lawful instances is immaterial here and is normalized by `assuming` (`Tactic/Assuming.lean`).
-/

@[expose] public section

-- The proofs put `rclikeOfOps R` in scope with `letI`, as the statements do (the linter prefers
-- `let` in a proof; `letI` keeps the instance inlined, so that nothing depends on zeta-delta).
set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint)

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType)

/- The scalar `R` with its storage `Rs` by its component classes (the section variables of
`NumLean/Data/Tensor/Algebra/Lawful.lean`), not as `[RealModelOps R Rs] [LawfulRealModelOps R]`:
the engine's pattern compiler (`Rule.lean`, `compileHead`) must see every `Type`-valued argument
of a rule either as an ordinary argument or as a bare instance argument, and `RealModelOps R Rs`
occurs in a statement only inside its projections (`RealModelOps.toROps R Rs inst`), which are
holes of the pattern; `ArrayType Rs R`, `HasDefaultFlatRepr R Rs`, `TensorRingOps Rs R` are bare
arguments of `dot`, `ROps R` and `ToReal R` of `Tensor.instNormedAddCommGroup`. A use site with
`[RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]` instantiates them by projection. The
`Prop` classes `LawfulROps R`, `LawfulTensorRingOps Rs R` are side conditions of the rule, which
the engine discharges by instance synthesis (`Fwd.lean`, `discharge`). -/
variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {I : Type} {nI : ℕ} [IndexType I nI]

/-! ### Facts about `dot` at a real scalar -/

namespace Tensor

/-- `(x, y) ↦ x.dot y` is a bounded bilinear map: the inner product of `Tensor R I` at a real scalar
(`conj_eq_self`, `Rules/Scalar.lean`), bounded by Cauchy–Schwarz (`norm_inner_le_norm`). -/
theorem isBoundedBilinearMap_dot :
    letI := rclikeOfOps R
    IsBoundedBilinearMap R (fun p : Tensor R I × Tensor R I => p.1.dot p.2) := by
  letI := rclikeOfOps R
  exact {
    add_left := fun x₁ x₂ y => inner_add_left x₁ x₂ y
    smul_left := fun c x y => by
      rw [smul_eq_mul]
      exact (inner_smul_left x y c).trans (by rw [conj_eq_self]; rfl)
    add_right := fun x y₁ y₂ => inner_add_right x y₁ y₂
    smul_right := fun c x y => by
      rw [smul_eq_mul]
      exact inner_smul_right x y c
    bound := ⟨1, one_pos, fun x y => by
      rw [one_mul]
      exact norm_inner_le_norm (𝕜 := R) x y⟩ }

/-- The adjoint of `v ↦ ⟪y, v⟫` is `dr ↦ dr • y`. -/
theorem hasAdjoint_dot_right (y : Tensor R I) :
    letI := rclikeOfOps R
    HasAdjoint R (fun v : Tensor R I => y.dot v) (fun dr => dr • y) := by
  letI := rclikeOfOps R
  constructor
  intro v dr
  rw [AdjointSpace.inner_smul_left, RCLike.inner_apply, mul_comm]
  rfl

/-- The adjoint of `v ↦ ⟪v, z⟫` is `dr ↦ dr • z` (the inner product is symmetric at a real
scalar). -/
theorem hasAdjoint_dot_left (z : Tensor R I) :
    letI := rclikeOfOps R
    HasAdjoint R (fun v : Tensor R I => v.dot z) (fun dr => dr • z) := by
  letI := rclikeOfOps R
  constructor
  intro v dr
  rw [AdjointSpace.inner_smul_left, ← AdjointSpace.inner_conj_symm z v, RCLike.inner_apply]
  simp only [conj_eq_self]
  rw [mul_comm]
  rfl

/-! ### Zero operands (`@[data_synth_simp]`, see `matMul_zero_right`) -/

@[data_synth_simp]
theorem dot_zero_right (x : Tensor R I) : x.dot 0 = 0 := by
  letI := rclikeOfOps R
  exact inner_zero_right (𝕜 := R) x

@[data_synth_simp]
theorem dot_zero_left (y : Tensor R I) : (0 : Tensor R I).dot y = 0 := by
  letI := rclikeOfOps R
  exact inner_zero_left (𝕜 := R) y

end Tensor

/-! ### The rules -/

section Rules

variable {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.dot.arg_a0a1.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f g : X → Tensor R I) {f' g'}
      (hf : HasFwdFDeriv R f f') (hg : HasFwdFDeriv R g g'),
    HasFwdFDeriv R (fun x => (f x).dot (g x))
      (fun x dx =>
        let' (y, dy) := f' x dx
        let' (z, dz) := g' x dx
        (y.dot z, y.dot dz + dy.dot z)) := by
  letI := rclikeOfOps R
  intro _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_dot (R := R) (I := I)
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)))
  · intro x
    exact (hB.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x))
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hB.deriv_apply]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.dot.arg_a0a1.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f g : X → Tensor R I) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDeriv R g g'),
    HasRevFDeriv R (fun x => (f x).dot (g x))
      (fun x =>
        let' (y, df) := f' x
        let' (z, dg) := g' x
        (y.dot z, fun dr =>
          let dz := dr • y
          let dy := dr • z
          let dx := dg dz
          let dx := df dy dx
          dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_dot (R := R) (I := I)
  refine ⟨fun x => ?_, fun x => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)),
    fun x => ?_, fun x => ?_⟩
  · simp only [hfv, hgv]
  · exact (hB.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x))
  · have h := HasAdjoint.add
      (HasAdjoint.comp (Tensor.hasAdjoint_dot_right (f x)) (hga x))
      (HasAdjoint.comp (Tensor.hasAdjoint_dot_left (g x)) (hfa x))
    have e : (fun dx => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)) dx) =
        fun dx => (f x).dot (dg x dx) + (df x dx).dot (g x) := by
      funext dx
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dr
    simp only [hfv, hgv, hfu]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.dot.arg_a0a1.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f g : X → Tensor R I) {f' g'}
      (hf : HasRevFDerivUpdate R f f') (hg : HasRevFDerivUpdate R g g'),
    HasRevFDerivUpdate R (fun x => (f x).dot (g x))
      (fun x =>
        let' (y, df) := f' x
        let' (z, dg) := g' x
        (y.dot z, fun dr dx =>
          let dz := dr • y
          let dy := dr • z
          let dx := dg dz dx
          let dx := df dy dx
          dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have hB := Tensor.isBoundedBilinearMap_dot (R := R) (I := I)
  refine ⟨fun x => ?_, fun x => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)),
    fun x => ?_,
    fun x => (dg' x).comp ((ContinuousLinearMap.id R R).smulRight (f x))
      + (df' x).comp ((ContinuousLinearMap.id R R).smulRight (g x)),
    fun x => ?_, ?_⟩
  · simp only [hfv, hgv]
  · exact (hB.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x))
  · have h := HasAdjoint.add
      (HasAdjoint.comp (Tensor.hasAdjoint_dot_right (f x)) (hga x))
      (HasAdjoint.comp (Tensor.hasAdjoint_dot_left (g x)) (hfa x))
    have e : (fun dx => (hB.deriv (f x, g x)).comp ((df x).prod (dg x)) dx) =
        fun dx => (f x).dot (dg x dx) + (df x dx).dot (g x) := by
      funext dx
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hB.deriv_apply]
    refine HasAdjoint.congr_adj _ _ _ (e ▸ h) ?_
    funext dr
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  · intro x dr dx
    simp only [hfv, hgv, hfu, hgu, add_assoc, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]

end Rules

end NumLeanAD
