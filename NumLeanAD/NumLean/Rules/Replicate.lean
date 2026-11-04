module

public import NumLeanAD.NumLean.Basic
public import NumLeanAD.NumLean.Rules.MatVecMul
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
meta import NumLeanAD.Tactic.DataSynth.Attr

/-!
# The derivative rules of `Tensor.replicate`

`c ↦ Tensor.replicate c : R → Tensor R I` (the constant tensor, `(replicate c)[i] = c`) is
`R`-linear, `replicate c = c • replicate 1` (`smul_replicate_one`), so continuous
(`replicateCLM`), and its adjoint is the sum of the entries, `dy ↦ ∑ i, dy[i]`, which NumLean
has no `Tensor`-level kernel for (`ai/notes/numlean_gaps.md`, G21), so it is the kernel
`dy.dot (replicate 1)` (`dot_replicate_one`). The rules are `simple` rules (the shape
`fun c => replicate c`, applied through the `comp` rule), as the `getElem` rules are: the reverse
pullback is `dy ↦ dy.dot (replicate 1)`, the update form adds it to the accumulator. A constant
`Tensor.replicate 0` (the fold's seed in the `ode` and `ht` evals) needs no rule of its own: the
engine's `const_rule` covers it (`ReplicateRuleTest`).

The rules are stated with `letI := rclikeOfRCOps R`, as the `•` rules of `Rules/TensorOps.lean`
are, not with `rclikeOfOps R`: the slot of a `simple` rule is the scalar `c : R`, whose normed
instances the rule compiler copies into the key from `rclikeOfOps R`, and inside
`assuming … in … rewrite_by` the instance is the assumed variable, which the copy never matches
(`ai/notes/numlean_gaps.md`, E6). `rclikeOfRCOps R` is `@[reducible]` and is never copied, so the
same rules match both under `letI := rclikeOfOps R` and under `assuming` (`ReplicateRuleTest`,
`ReplicateTest`). The facts about `replicate` are stated with `rclikeOfOps R`, like the rest of
the Tensor rules; the two agree at instance transparency.
-/

@[expose] public section

-- The proofs put the `RCLike R` instance in scope with `letI`, as the statements do.
set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType rclikeOfRCOps)
open NumLean.Tensor (getElem_smul getElem_replicate)

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {I : Type} {nI : ℕ} [IndexType I nI]

namespace Tensor

/-- The constant tensor is `c` times the tensor of ones. -/
theorem smul_replicate_one (c : R) :
    letI := rclikeOfOps R
    c • (Tensor.replicate 1 : Tensor R I) = Tensor.replicate c := by
  letI := rclikeOfOps R
  apply NumLean.Tensor.ext
  intro i
  rw [getElem_smul, getElem_replicate, getElem_replicate, smul_eq_mul, mul_one]

/-- `c ↦ replicate c` as a continuous linear map: `c • replicate 1`. -/
noncomputable def replicateCLM : letI := rclikeOfOps R; R →L[R] Tensor R I :=
  letI := rclikeOfOps R
  (ContinuousLinearMap.id R R).smulRight (Tensor.replicate 1 : Tensor R I)

theorem replicateCLM_apply (c : R) :
    letI := rclikeOfOps R
    replicateCLM (R := R) (Rs := Rs) (I := I) c = Tensor.replicate c := by
  letI := rclikeOfOps R
  change c • (Tensor.replicate 1 : Tensor R I) = _
  exact smul_replicate_one c

theorem replicateCLM_coe :
    letI := rclikeOfOps R
    ⇑(replicateCLM (R := R) (Rs := Rs) (I := I)) = fun c : R => (Tensor.replicate c : Tensor R I) :=
  funext replicateCLM_apply

theorem hasFDerivAt_replicate (c : R) :
    letI := rclikeOfOps R
    HasFDerivAt (𝕜 := R) (fun c : R => (Tensor.replicate c : Tensor R I))
      (replicateCLM (R := R) (Rs := Rs) (I := I)) c := by
  letI := rclikeOfOps R
  have h := (replicateCLM (R := R) (Rs := Rs) (I := I)).hasFDerivAt (x := c)
  rwa [replicateCLM_coe] at h

/-- The sum of the entries as a kernel: `dy.dot (replicate 1) = ∑ i, dy[i]`. -/
theorem dot_replicate_one (dy : Tensor R I) :
    letI := rclikeOfOps R
    dy.dot (Tensor.replicate 1) = ∑ i : I, dy[i] := by
  letI := rclikeOfOps R
  change inner R dy (Tensor.replicate 1) = _
  rw [inner_eq_sum]
  simp only [getElem_replicate, mul_one]

/-- The adjoint of `c ↦ replicate c` is the sum of the entries. -/
theorem hasAdjoint_replicate :
    letI := rclikeOfOps R
    HasAdjoint R (fun c : R => (Tensor.replicate c : Tensor R I))
      (fun dy => dy.dot (Tensor.replicate 1)) := by
  letI := rclikeOfOps R
  constructor
  intro c dy
  rw [RCLike.inner_apply, conj_eq_self, dot_replicate_one, inner_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [getElem_replicate, mul_comm]

theorem hasAdjoint_replicateCLM :
    letI := rclikeOfOps R
    HasAdjoint R (replicateCLM (R := R) (Rs := Rs) (I := I))
      (fun dy => dy.dot (Tensor.replicate 1)) := by
  letI := rclikeOfOps R
  rw [replicateCLM_coe]
  exact hasAdjoint_replicate

end Tensor

/-! ### The rules -/

@[data_synth]
theorem Tensor.replicate.arg_x.HasFwdFDeriv_simple_rule :
    letI := rclikeOfRCOps R
    HasFwdFDeriv R (fun c : R => (Tensor.replicate c : Tensor R I))
      (fun c dc => (Tensor.replicate c, Tensor.replicate dc)) := by
  letI := rclikeOfOps R
  refine hasFwdFDeriv_from_hasFDerivAt (df := fun _ => Tensor.replicateCLM)
    (fun c => Tensor.hasFDerivAt_replicate c) (fun c dc => ?_)
  rw [Tensor.replicateCLM_apply]

@[data_synth]
theorem Tensor.replicate.arg_x.HasRevFDeriv_simple_rule :
    letI := rclikeOfRCOps R
    HasRevFDeriv R (fun c : R => (Tensor.replicate c : Tensor R I))
      (fun c => (Tensor.replicate c, fun dy => dy.dot (Tensor.replicate 1))) := by
  letI := rclikeOfOps R
  exact ⟨fun c => rfl, fun _ => Tensor.replicateCLM, fun c => Tensor.hasFDerivAt_replicate c,
    fun _ => Tensor.hasAdjoint_replicateCLM⟩

@[data_synth]
theorem Tensor.replicate.arg_x.HasRevFDerivUpdate_simple_rule :
    letI := rclikeOfRCOps R
    HasRevFDerivUpdate R (fun c : R => (Tensor.replicate c : Tensor R I))
      (fun c => (Tensor.replicate c, fun dy dc => dc + dy.dot (Tensor.replicate 1))) := by
  letI := rclikeOfOps R
  exact ⟨fun c => rfl, fun _ => Tensor.replicateCLM, fun c => Tensor.hasFDerivAt_replicate c,
    fun _ => Tensor.hasAdjoint_replicateCLM.clm, fun _ => Tensor.hasAdjoint_replicateCLM,
    fun _ _ _ => rfl⟩

end NumLeanAD
