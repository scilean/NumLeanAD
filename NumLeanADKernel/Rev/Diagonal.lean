/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD

/-!
# The pullback of a function whose derivative is diagonal

A function `f : R^[n] → R^[n]` whose forward derivative is **local** (the entry `i` of the tangent depends on the
entry `i` of the direction only) has the reverse derivative

    w ↦ (the tangent in the direction of all ones) ⊙ w,

entry by entry. `hasRevFDeriv_of_local` proves it from the forward derivative: the entry `i` of `df x dx` is
`dx[i]` times the entry `i` of `df x 1`, by locality and linearity. So the derivative is its own adjoint, and
the pullback at `w` is also the tangent in the direction `w` (`hasRevFDeriv_of_local_self`). This is the adjoint identity of the first
access pattern of reverse mode (own index); it has nothing about kernels in it.
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean NumLean.Tensor
open NumLean.Tensor.Lemmas (getElem_smul getElem_replicate getElem_ofFn inner_eq_sum_star)

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {n : ℕ}

/-- **The reverse derivative of a function with a local forward derivative**: the pullback multiplies the
cotangent, entry by entry, by the tangent in the direction of all ones. -/
theorem hasRevFDeriv_of_local {f : R^[n] → R^[n]} {f' : R^[n] → R^[n] → R^[n] × R^[n]}
    (hf : letI := rclikeOfOps R; HasFwdFDeriv R f f')
    (hloc : ∀ (x dx dx' : R^[n]) (i : Fin n), dx[i] = dx'[i] → (f' x dx).2[i] = (f' x dx').2[i]) :
    letI := rclikeOfOps R
    HasRevFDeriv R f
      (fun x => (f x, fun w => Tensor.ofFn fun i : Fin n => (f' x (Tensor.replicate 1)).2[i] * w[i])) := by
  letI := rclikeOfOps R
  obtain ⟨hv, df, hd, hd'⟩ := hf
  refine ⟨fun x => rfl, df, hd, fun x => ⟨fun dx w => ?_⟩⟩
  let := IndexType.fintype (Fin n)
  have key : ∀ i : Fin n, (df x dx)[i] = dx[i] * (df x (Tensor.replicate 1))[i] := fun i => by
    have e1 : (df x dx)[i] = (df x (dx[i] • (Tensor.replicate 1 : R^[n])))[i] := by
      rw [hd', hd']
      exact hloc x dx _ i (by rw [getElem_smul, getElem_replicate, smul_eq_mul, mul_one])
    rw [e1, map_smul, getElem_smul, smul_eq_mul]
  rw [inner_eq_sum_star, inner_eq_sum_star]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getElem_ofFn, key i, ← hd']
  simp only [LawfulROps.star_eq]
  ring

/-- **A local forward derivative is its own adjoint**: the pullback at the cotangent `w` is the tangent in the
direction `w`. For a launch: the pullback is one launch of the derivative program, with the cotangent in the
place of the tangent input. -/
theorem hasRevFDeriv_of_local_self {f : R^[n] → R^[n]} {f' : R^[n] → R^[n] → R^[n] × R^[n]}
    (hf : letI := rclikeOfOps R; HasFwdFDeriv R f f')
    (hloc : ∀ (x dx dx' : R^[n]) (i : Fin n), dx[i] = dx'[i] → (f' x dx).2[i] = (f' x dx').2[i]) :
    letI := rclikeOfOps R
    HasRevFDeriv R f (fun x => (f x, fun w => (f' x w).2)) := by
  letI := rclikeOfOps R
  obtain ⟨hv, df, hd, hd'⟩ := hf
  refine ⟨fun x => rfl, df, hd, fun x => ⟨fun dx w => ?_⟩⟩
  let := IndexType.fintype (Fin n)
  have key : ∀ (v : R^[n]) (i : Fin n), (df x v)[i] = v[i] * (df x (Tensor.replicate 1))[i] := fun v i => by
    have e1 : (df x v)[i] = (df x (v[i] • (Tensor.replicate 1 : R^[n])))[i] := by
      rw [hd', hd']
      exact hloc x v _ i (by rw [getElem_smul, getElem_replicate, smul_eq_mul, mul_one])
    rw [e1, map_smul, getElem_smul, smul_eq_mul]
  rw [inner_eq_sum_star, inner_eq_sum_star]
  refine Finset.sum_congr rfl fun i _ => ?_
  show star (f' x w).2[i] * dx[i] = star w[i] * (df x dx)[i]
  rw [← hd', key w i, key dx i]
  simp only [LawfulROps.star_eq]
  ring

end NumLeanAD
