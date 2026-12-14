/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Rev.Parts
import NumLeanADKernel.Fwd.MapIndependent
import NumLeanADKernel.Fwd.Tensor

/-!
# An access pattern as a linear launch with its transpose: the shift

A kernel that reads `x[i + off]` does not read its input at its own index, so its adjoint is not a map. The way
taken here: **the access pattern is a launch of its own**, a linear map of tensors, and the transpose of the
pattern is another launch of the same family. A stencil is then written as shifts followed by a kernel that
reads at its own index, and NumLeanAD's engine composes the derivatives; every accumulation of a cotangent is a
gather with one writer per element.

`shiftT off x` is the tensor `i ↦ x[i + off]`, zero where `i + off` is outside. Its transpose is `shiftT (-off)`
(`shiftT_adjoint`): the adjoint of a gather that is a gather again.

* `shiftKer`, `shift_group`, `getElem_shiftT`: the program, what a group stores, the entries of the launch (in
  every model);
* `shiftT_isLinearMap`, `shiftT_adjoint`: the launch is linear, and `⟪shiftT (-off) w, x⟫ = ⟪w, shiftT off x⟫`;
* the rules `shiftT.arg_x.HasFwdFDeriv_rule`, `HasRevFDeriv_rule`, `HasRevFDerivUpdate_rule`.
-/

open NumLean NumLean.KernelLang NumLean.Tensor

namespace NumLean.KernelLang

/-- `z[i] := x[i + off]` for `i < n`; a load outside `x` is zero. -/
def shiftKer (l : Nat) : Kernel := kernel% (n off : int) [x] -> [z] items l =>
  if gid * ↑(l) + lid < n then
    z[gid * ↑(l) + lid] := x[(gid * ↑(l) + lid) + off]

derive_steps shiftKer

map_independent shiftKer

section Semantics

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- What a group of `shiftKer` stores: the work item `i = g l + lid` stores `x[i + off]` at `i`, when `i < n`. -/
theorem shift_group (l : Nat) (n off : Int) (x : BufView R .real) (gdims : List Nat) (g : Nat) :
    ((shiftKer l).evalGroup (n, off, ()) (x, ()) gdims g).flatMap (Write.scalarsAt 0) =
      (List.finRange l).flatMap fun lid : Fin l =>
        if (g : Int) * (l : Int) + (lid.val : Int) < n then
          [((g : Int) * (l : Int) + (lid.val : Int), x.read ((g : Int) * (l : Int) + (lid.val : Int) + off))]
        else [] := by
  have h0 : (shiftKer l).evalGroup (R := R) (n, off, ()) (x, ()) gdims g =
      ([] : List (Write R (shiftKer l).sig.outs)) ++ (List.finRange l).flatMap fun lid =>
        Write.toOuts (S := (shiftKer l).sig) ((shiftKer.step0 l).writes
          (stepCtx (S := (shiftKer l).sig) gdims (n, off, ()) (x, ()) g () (shiftKer l).initState.sh lid.val)
          ((shiftKer l).initState (R := R)).pv[lid]) :=
    Prog.Lemmas.out_eval_step (S := (shiftKer l).sig) l gdims (n, off, ()) (x, ()) g (shiftKer.step0 l) ()
      (shiftKer l).initState
  rw [h0, List.nil_append, List.flatMap_assoc]
  congr 1
  funext lid
  have hs : shiftKer.step0 l =
      Stmt.ite (Expr.icmp Cmp.lt
          (Expr.ibin IBin.add (Expr.ibin IBin.mul Expr.gid (Expr.litInt (l : Int))) (Expr.param .here))
          (Expr.param (.there .here)))
        (Stmt.store Var.here
          (Expr.ibin IBin.add (Expr.ibin IBin.mul Expr.gid (Expr.litInt (l : Int))) (Expr.param .here))
          (Expr.loadN Var.here [Expr.ibin IBin.add
            (Expr.ibin IBin.add (Expr.ibin IBin.mul Expr.gid (Expr.litInt (l : Int))) (Expr.param .here))
            (Expr.param (.there (.there .here)))]))
        Stmt.skip := rfl
  rw [hs]
  show List.flatMap (Write.scalarsAt 0) (Write.toOuts (S := (shiftKer l).sig) (shared := [])
      (bif decide ((g : Int) * (l : Int) + (lid.val : Int) < n) then
        [{ target := Var.here, idx := (g : Int) * (l : Int) + (lid.val : Int),
           val := x.read ((g : Int) * (l : Int) + (lid.val : Int) + off) }]
      else [])) = _
  by_cases h : (g : Int) * (l : Int) + (lid.val : Int) < n
  · rw [decide_eq_true h]
    split
    · rfl
    · contradiction
  · rw [decide_eq_false h]
    split
    · contradiction
    · rfl

end Semantics

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [KernelOps R] {n : Nat}

/-- **The shift**: the tensor `i ↦ x[i + off]`, zero where `i + off` is outside `x`. One launch. -/
def shiftT (off : Int) (x : R^[n]) : R^[n] :=
  (shiftKer 64).run ((n : Int), off, ()) (↑x, ()) [(n + 63) / 64] 0 (shiftKer_independent 64 _ _ _ n)

/-- **The entries of the shift**, in every model: the read of `x` at `i + off`. -/
theorem getElem_shiftT (off : Int) (x : R^[n]) (i : Fin n) :
    (shiftT off x)[i] = (AnyBuf.ofTensor x).view.read ((i.val : Int) + off) := by
  have hI := shiftKer_independent (R := R) 64 ((n : Int), off, ()) ((AnyBuf.ofTensor x).view, ()) [(n + 63) / 64] n
  have hmem : ((i.val : Int), (AnyBuf.ofTensor x).view.read ((i.val : Int) + off)) ∈
      (shiftKer 64).outStores (R := R) ((n : Int), off, ()) ((AnyBuf.ofTensor x).view, ()) [(n + 63) / 64] 0 := by
    unfold Kernel.outStores Kernel.stores
    rw [List.flatMap_assoc]
    have hi := i.isLt
    refine List.mem_flatMap.mpr ⟨i.val / 64, List.mem_range.mpr ?_, ?_⟩
    · show i.val / 64 < axesSize [(n + 63) / 64]
      simp only [axesSize]
      omega
    · rw [shift_group]
      refine List.mem_flatMap.mpr ⟨⟨i.val % 64, Nat.mod_lt _ (by norm_num)⟩, List.mem_finRange _, ?_⟩
      have e : ((i.val / 64 : Nat) : Int) * ((64 : Nat) : Int) + ((i.val % 64 : Nat) : Int) = (i.val : Int) := by
        exact_mod_cast Nat.div_add_mod' i.val 64
      simp only [e]
      split
      · exact List.mem_singleton.mpr rfl
      · rename_i hn
        exact absurd (by exact_mod_cast hi) hn
  have hlt : ((i.val : Nat) : Int) < (n : Int) := by exact_mod_cast i.isLt
  have hw := Stores.Lemmas.run_eq_writer (Kernel.Lemmas.independent_out hI) (initFn (0 : R^[n])) hmem ⟨Int.natCast_nonneg _, hlt⟩
  rw [Int.toNat_natCast] at hw
  have e1 := Kernel.Lemmas.run_eq (shiftKer 64) ((n : Int), off, ())
    ((AnyBuf.ofTensor x, ()) : Ins R (shiftKer 64).sig.bufs) [(n + 63) / 64] (0 : R^[n])
    (shiftKer_independent 64 _ _ _ n)
  exact (congrArg (fun t : R^[n] => t[i]) e1).trans
    ((Kernel.Lemmas.getElem_evalTensorAt (shiftKer 64) _ _ _ 0 _ i).trans hw)

/-! ### The shift is linear, and its transpose is the opposite shift -/

section Linear

set_option linter.style.haveILetI false

open NumLeanAD
open NumLean.Tensor.Lemmas (getElem_add getElem_smul getElem_ofFn inner_eq_sum_star)

variable [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

omit [KernelOps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- A read of the buffer of a tensor, as a sum over its entries: the entry whose index is `k`. -/
theorem AnyBuf.Lemmas.read_ofTensor_sum (t : R^[n]) (k : Int) :
    letI := rclikeOfOps R
    (AnyBuf.ofTensor t).view.read k = ∑ j : Fin n, if (j.val : Int) = k then t[j] else 0 := by
  letI := rclikeOfOps R
  unfold BufView.read
  split
  · rename_i h
    have hk : k.toNat < n := h.2
    rw [Finset.sum_eq_single (⟨k.toNat, hk⟩ : Fin n)]
    · have e : ((k.toNat : Nat) : Int) = k := Int.toNat_of_nonneg h.1
      simp only [e, ↓reduceIte]
      exact AnyBuf.Lemmas.view_ofTensor_get t ⟨k.toNat, hk⟩
    · intro j _ hj
      have hne : ¬(j.val : Int) = k := fun e => hj (Fin.ext (by simp [← e]))
      simp only [hne, ↓reduceIte]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rename_i h
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    have hne : ¬(j.val : Int) = k := fun e => h ⟨by rw [← e]; exact Int.natCast_nonneg _, by
      have : k.toNat = j.val := by rw [← e]; exact Int.toNat_natCast _
      rw [this]; exact j.isLt⟩
    simp only [hne, ↓reduceIte]

/-- The entry `i` of the shift, as a linear functional of the tensor. -/
noncomputable def shiftEntryCLM (off : Int) (i : Fin n) : letI := rclikeOfOps R; R^[n] →L[R] R :=
  letI := rclikeOfOps R
  ∑ j : Fin n, if (j.val : Int) = (i.val : Int) + off then NumLeanAD.Tensor.getElemCLM (R := R) j else 0

/-- **The shift as a continuous linear map.** -/
noncomputable def shiftCLM (off : Int) : letI := rclikeOfOps R; R^[n] →L[R] R^[n] :=
  letI := rclikeOfOps R
  (NumLeanAD.Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i : Fin n => shiftEntryCLM off i)

theorem shiftCLM_apply (off : Int) (x : R^[n]) :
    letI := rclikeOfOps R; shiftCLM (R := R) off x = shiftT off x := by
  letI := rclikeOfOps R
  refine Tensor.Lemmas.ext fun i => ?_
  rw [getElem_shiftT, AnyBuf.Lemmas.read_ofTensor_sum]
  show (Tensor.ofFn fun i : Fin n => shiftEntryCLM (R := R) off i x)[i] = _
  rw [getElem_ofFn]
  unfold shiftEntryCLM
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · exact NumLeanAD.Tensor.getElemCLM_apply j x
  · rfl

/-- **The transpose of the shift is the opposite shift**: `⟪shiftT (-off) w, x⟫ = ⟪w, shiftT off x⟫`. The adjoint
of this gather is a gather. -/
theorem shiftT_adjoint (off : Int) (x w : R^[n]) :
    letI := rclikeOfOps R
    inner R (shiftT (-off) w) x = inner R w (shiftT off x) := by
  letI := rclikeOfOps R
  rw [inner_eq_sum_star, inner_eq_sum_star]
  simp only [LawfulROps.star_eq, getElem_shiftT, AnyBuf.Lemmas.read_ofTensor_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by omega) h2
  · exact absurd (by omega) h1
  · rw [zero_mul, mul_zero]

/-- The reverse derivative of the shift: the value, and the opposite shift of the cotangent. -/
def shiftT.revDeriv (off : Int) (x : R^[n]) : R^[n] × (R^[n] → R^[n]) :=
  (shiftT off x, fun w => shiftT (-off) w)

theorem shiftT_hasFwdFDeriv (off : Int) :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun x : R^[n] => shiftT off x) (fun x dx => (shiftT off x, shiftT off dx)) := by
  letI := rclikeOfOps R
  have e : (fun x : R^[n] => shiftT off x) = ⇑(shiftCLM (R := R) off) := funext fun x => (shiftCLM_apply off x).symm
  refine hasFwdFDeriv_from_hasFDerivAt (df := fun _ => shiftCLM (R := R) off) (fun x => ?_) (fun x dx => ?_)
  · rw [e]
    exact (shiftCLM (R := R) off).hasFDerivAt
  · rw [shiftCLM_apply]

theorem shiftT_hasRevFDeriv (off : Int) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R^[n] => shiftT off x) (fun x => shiftT.revDeriv off x) := by
  letI := rclikeOfOps R
  have e : (fun x : R^[n] => shiftT off x) = ⇑(shiftCLM (R := R) off) := funext fun x => (shiftCLM_apply off x).symm
  refine ⟨fun x => rfl, fun _ => shiftCLM (R := R) off, fun x => ?_, fun x => ⟨fun dx w => ?_⟩⟩
  · rw [e]
    exact (shiftCLM (R := R) off).hasFDerivAt
  · rw [shiftCLM_apply]
    exact shiftT_adjoint off dx w

variable {V : Type} [NormedAddCommGroup V]

set_option linter.unusedVariables false in
/-- The forward rule of the shift: it is linear. -/
@[data_synth]
theorem shiftT.arg_x.HasFwdFDeriv_rule (off : Int) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R V] (f : V → R^[n]) {f'} (hf : HasFwdFDeriv R f f'),
    HasFwdFDeriv R (fun v => shiftT off (f v))
      (fun v dv =>
        let' (a, da) := f' v dv
        (shiftT off a, shiftT off da)) := by
  letI := rclikeOfOps R
  intro _ f f' hf
  exact NumLeanAD.Autodiff.HasFwdFDeriv.fn_rule_of_uncurried₁ (shiftT_hasFwdFDeriv off) hf

set_option linter.unusedVariables false in
/-- **The reverse rule of the shift**: the pullback is the opposite shift, one launch, one writer per entry. -/
@[data_synth]
theorem shiftT.arg_x.HasRevFDeriv_rule (off : Int) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R V] [Inner R V] [AdjointSpace R V] (f : V → R^[n]) {f'} (hf : HasRevFDeriv R f f'),
    HasRevFDeriv R (fun v => shiftT off (f v))
      (fun v =>
        let' (a, df) := f' v
        let' (w, dF) := shiftT.revDeriv off a
        (w, fun dw =>
          let da := dF dw
          let dv := df da
          dv)) := by
  letI := rclikeOfOps R
  intro _ _ _ f f' hf
  exact NumLeanAD.Autodiff.HasRevFDeriv.fn_rule_of_uncurried₁ (shiftT_hasRevFDeriv off) hf

set_option linter.unusedVariables false in
/-- The same with an accumulating premise. -/
@[data_synth]
theorem shiftT.arg_x.HasRevFDerivUpdate_rule (off : Int) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R V] [Inner R V] [AdjointSpace R V] (f : V → R^[n]) {f'} (hf : HasRevFDerivUpdate R f f'),
    HasRevFDerivUpdate R (fun v => shiftT off (f v))
      (fun v =>
        let' (a, df) := f' v
        let' (w, dF) := shiftT.revDeriv off a
        (w, fun dw dv =>
          let da := dF dw
          let dv := df da dv
          dv)) := by
  letI := rclikeOfOps R
  intro _ _ _ f f' hf
  exact NumLeanAD.Autodiff.HasRevFDerivUpdate.fn_rule_of_uncurried₁ (shiftT_hasRevFDeriv off) hf

end Linear

end NumLean.KernelLang
