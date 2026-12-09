/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternRun
public import NumLeanADKernel.Rev.PatternDeriv
public import NumLeanADKernel.Rev.Parts
public import NumLeanADKernel.Fwd.Tensor
public import NumLean.Kernel.Relation.RelLemmas
public import NumLeanAD

/-!
# Forward and reverse mode of a kernel that reads its inputs through access patterns

For a `PatternKernel` `K` (`Rev/Pattern.lean`) with any number of differentiated inputs and of outputs, on
tensors over any index types, and a scalar `R` with the lawful classes.

* `Lemmas.hasFwdFDeriv_run` (**forward mode**): with the inputs functions of a variable `v`, each with tangents
  (`InsTan`), `v ↦ K.run … (xs v)` has the forward derivative `(K.run … (xs v), K.tanRun … (xs v) (dxs v dv))`:
  one launch of the tangent program;
* `Lemmas.hasAdjoint_tanRun` (**reverse mode, one input at a time**): for the input number `a`, whose pattern
  computes a relation `r` with its transpose (`AccessPattern.Computes`, with the items and the sources numbered
  row-major: the identity, the grid shifts, a table, a pattern of the user), the tangent launch in a tangent of
  that input alone has the adjoint `w ↦ K.gather p (K.off a) … (K.slotBuf … w) 0`: launch A, then launch B of
  that input;
* `Lemmas.gather_add`: launch B into a cotangent `dx` is `dx` plus launch B into zero (the form of
  `HasRevFDerivUpdate`: the pullback accumulates in place).

The reverse derivative in all the inputs is assembled from these by `HasAdjoint.prod_parts` (`Rev/Parts.lean`),
which the command `kernel_rev` does (`Rev/PatternCommand.lean`). Launch A is one launch for all the inputs;
launch B is one launch per input, over the entries of that input.

The hypotheses are those of forward mode for the local function (`K.closed`, a check; `K.SmoothAt` at the slot
values of every item; the rules of the primitives it calls) and `Computes` of the patterns. Nothing is asked
about races or about the launch in place.

The proof of the adjoint: the tangent of an item is the derivative of the local function at the tangents of its
slots (linear in them); the cotangent of a slot is what launch A stores (`Lemmas.slotCot_evalAt`); and the sum
over the slots of the items is the sum over the backward slots of the sources
(`Rel.Lemmas.Transposed.sum_eq`), which is what launch B adds.
-/

@[expose] public section

open Filter Topology

set_option linter.style.haveILetI false

namespace NumLean.KernelLang

open NumLean NumLean.Tensor NumLeanAD
open NumLean.Tensor.Lemmas (getElem_ofFn inner_eq_sum_star)

attribute [local instance] nnfOfOps

section Reads

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- An entry of a tensor over any index type, read through its view at the row-major position of its index. -/
theorem AnyBuf.Lemmas.read_ofTensor_toFin {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI]
    [TensorIndexType I nI q sh] (x : Tensor R I) (i : I) :
    (AnyBuf.ofTensor x).view.read (((IndexType.toFin i).val : Nat) : Int) = x[i] := by
  rw [BufView.Lemmas.read_natCast _ _ (IndexType.toFin i).isLt,
    AnyBuf.Lemmas.view_ofTensor_get' x _ (IndexType.toFin i).isLt]
  show x[(IndexType.fromFin (IndexType.toFin i) : I)] = x[i]
  rw [IndexType.fromFin_toFin]

/-- The view of a tensor at any position: an entry of the tensor or zero. -/
theorem AnyBuf.Lemmas.read_ofTensor_cases {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI]
    [TensorIndexType I nI q sh] (j : Int) :
    (∀ x : Tensor R I, (AnyBuf.ofTensor x).view.read j = 0) ∨
      ∃ i : I, ∀ x : Tensor R I, (AnyBuf.ofTensor x).view.read j = x[i] := by
  by_cases hj : 0 ≤ j ∧ j.toNat < nI
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj.1
    have hn : n < nI := by simpa using hj.2
    refine .inr ⟨IndexType.fromFin ⟨n, hn⟩, fun x => ?_⟩
    rw [BufView.Lemmas.read_natCast _ _ (show n < (AnyBuf.ofTensor x).view.size from hn),
      AnyBuf.Lemmas.view_ofTensor_get' x _ hn]
  · refine .inl fun x => ?_
    unfold BufView.read
    exact ite_eq_right fun h => absurd h hj

end Reads

section Sums

variable {R : Type} [AddCommMonoid R]

/-- A sum over the positions of an array whose terms vanish outside a block is the sum over the block. -/
theorem Lemmas.sum_block {S s off : Nat} (hlt : ∀ k, k < s → off + k < S) (F : Nat → R)
    (h0 : ∀ t, t < S → (¬ ∃ k, k < s ∧ t = off + k) → F t = 0) :
    ∑ t ∈ Finset.range S, F t = ∑ k ∈ Finset.range s, F (off + k) := by
  have e : ∑ k ∈ Finset.range s, F (off + k) = ∑ t ∈ (Finset.range s).map (addLeftEmbedding off), F t := by
    rw [Finset.sum_map]
    rfl
  rw [e]
  symm
  refine Finset.sum_subset (fun t ht => ?_) fun t ht hn => ?_
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_range.mpr (hlt k (Finset.mem_range.mp hk))
  · refine h0 t (Finset.mem_range.mp ht) fun ⟨k, hk, e⟩ => hn ?_
    exact Finset.mem_map.mpr ⟨k, Finset.mem_range.mpr hk, e.symm⟩

end Sums

section Zeros

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The tuple `dxs` is the tensor `dx` at the buffer `x` and zero at the other buffers**: the tangent of the
inputs in one of them alone. It is built along the tuple by `InsOnly.here` and `InsOnly.there`. -/
structure InsOnly {Γ : List Ty} (x : Var Γ .real) (dxs : Ins R Γ) (dv : BufView R .real) : Prop where
  at_x : (Ins.views Γ dxs).get x = dv
  zero : ∀ b : Var Γ .real, b ≠ x → ∀ j : Int, ((Ins.views Γ dxs).get b).read j = 0

/-- **Every buffer of the tuple reads zero.** Built by `InsZero.nil` and `InsZero.cons`. -/
def InsZero {Γ : List Ty} (dxs : Ins R Γ) : Prop :=
  ∀ (b : Var Γ .real) (j : Int), ((Ins.views Γ dxs).get b).read j = 0

theorem InsZero.nil : InsZero (R := R) (Γ := []) () := fun b => nomatch b

/-- A tensor of zeros before buffers that read zero. -/
theorem InsZero.cons {Γ : List Ty} {dxs : Ins R Γ} (h : InsZero dxs) (J : Type) {nJ : Nat} {q : Rank} {sh : Shape q} [IndexType J nJ]
    [TensorIndexType J nJ q sh] :
    InsZero (Γ := .real :: Γ) (AnyBuf.ofTensor (0 : Tensor R J), dxs) := by
  intro b j
  rcases b with _ | b
  · show (AnyBuf.ofTensor (0 : Tensor R J)).view.read j = 0
    rcases AnyBuf.Lemmas.read_ofTensor_cases (R := R) (I := J) j with e | ⟨i, e⟩
    · exact e _
    · rw [e, Tensor.Lemmas.getElem_zero]
  · exact h b j

/-- The tensor `dx` at the first buffer, zero at the others. -/
theorem InsOnly.here {Γ : List Ty} {dxs : Ins R Γ} (h : InsZero dxs) {J : Type} {nJ : Nat} {q : Rank}
    {sh : Shape q} [IndexType J nJ] [TensorIndexType J nJ q sh] (dx : Tensor R J) :
    InsOnly (Γ := .real :: Γ) .here (AnyBuf.ofTensor dx, dxs) (AnyBuf.ofTensor dx).view where
  at_x := rfl
  zero b hb j := by
    rcases b with _ | b
    · exact absurd rfl hb
    · exact h b j

/-- A tensor of zeros before a tuple that is `dx` at the buffer `x` and zero at the others. -/
theorem InsOnly.there {Γ : List Ty} {x : Var Γ .real} {dxs : Ins R Γ} {dv : BufView R .real}
    (h : InsOnly x dxs dv) (J : Type) {nJ : Nat} {q : Rank}
    {sh : Shape q} [IndexType J nJ] [TensorIndexType J nJ q sh] :
    InsOnly (Γ := .real :: Γ) (.there x) (AnyBuf.ofTensor (0 : Tensor R J), dxs) dv where
  at_x := h.at_x
  zero b hb j := by
    rcases b with _ | b
    · show (AnyBuf.ofTensor (0 : Tensor R J)).view.read j = 0
      rcases AnyBuf.Lemmas.read_ofTensor_cases (R := R) (I := J) j with e | ⟨i, e⟩
      · exact e _
      · rw [e, Tensor.Lemmas.getElem_zero]
    · exact h.zero b (fun e => hb (congrArg Var.there e)) j

end Zeros

section Tangents

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  {V : Type} [NormedAddCommGroup V] [NormedSpace R V]

/-- **The inputs `dxs` are the tangents of the family of inputs `xs`** at `v` in the direction `dv`: every
element of every buffer of reals (zero outside the buffer) has a derivative at `v`, whose value at `dv` is the
element of the tangent buffer. A premise of forward mode; it is built along the tuple by `InsTan.nil`,
`InsTan.cons_tensor` (a tensor that is differentiated) and `InsTan.cons_const` (a tensor that is not). -/
def InsTan (v dv : V) {Γ : List Ty} (xs : V → Ins R Γ) (dxs : Ins R Γ) : Prop :=
  ∀ (b : Var Γ .real) (j : Int),
    HasTan v dv (fun q => ((Ins.views Γ (xs q)).get b).read j) (((Ins.views Γ dxs).get b).read j)

/-- No inputs. -/
theorem InsTan.nil (v dv : V) : InsTan (R := R) v dv (Γ := []) (fun _ => ()) () := fun b => nomatch b

/-- **An input tensor that is differentiated**, before the other inputs: the entries of `dx` are the tangents of
the entries of `x`. -/
theorem InsTan.cons_tensor {v dv : V} {Γ : List Ty} {xs : V → Ins R Γ} {dxs : Ins R Γ} (h : InsTan v dv xs dxs)
    {J : Type} {nJ : Nat} {q : Rank} {sh : Shape q} [IndexType J nJ] [TensorIndexType J nJ q sh]
    {x : V → Tensor R J} {dx : Tensor R J} (hx : ∀ i : J, HasTan v dv (fun q => (x q)[i]) (dx[i])) :
    InsTan v dv (Γ := .real :: Γ) (fun q => (AnyBuf.ofTensor (x q), xs q)) (AnyBuf.ofTensor dx, dxs) := by
  intro b j
  rcases b with _ | b
  · show HasTan v dv (fun q => (AnyBuf.ofTensor (x q)).view.read j) ((AnyBuf.ofTensor dx).view.read j)
    rcases AnyBuf.Lemmas.read_ofTensor_cases (R := R) (I := J) j with e | ⟨i, e⟩
    · simp only [e]
      exact HasTan.const 0
    · simp only [e]
      exact hx i
  · exact h b j

/-- **An input tensor that is not differentiated**, before the other inputs: its tangent is the tensor of
zeros. -/
theorem InsTan.cons_const {v dv : V} {Γ : List Ty} {xs : V → Ins R Γ} {dxs : Ins R Γ} (h : InsTan v dv xs dxs)
    [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
    {J : Type} {nJ : Nat} {q : Rank} {sh : Shape q} [IndexType J nJ] [TensorIndexType J nJ q sh]
    (x : Tensor R J) :
    InsTan v dv (Γ := .real :: Γ) (fun q => (AnyBuf.ofTensor x, xs q)) (AnyBuf.ofTensor (0 : Tensor R J), dxs) :=
  InsTan.cons_tensor h (x := fun _ => x) fun i => by
    rw [Tensor.Lemmas.getElem_zero]
    exact HasTan.const _

end Tangents

namespace PatternKernel

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (K : PatternKernel)

namespace Lemmas

/-- The buffer of the input number `a` is the buffer number `a`. -/
theorem xVarsOf_idx {α : Type 2} : ∀ (ps : List α) (a : Nat) (x : Var (ps.map fun _ => Ty.real) .real),
    (xVarsOf ps)[a]? = some x → x.idx = a
  | [], a, x, h => by simp [xVarsOf] at h
  | _ :: ps, 0, x, h => by
    obtain rfl : Var.here = x := by simpa [xVarsOf] using h
    rfl
  | _ :: ps, a + 1, x, h => by
    simp only [xVarsOf, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    show y.idx + 1 = a + 1
    rw [xVarsOf_idx ps a y hy]

/-- **Two inputs with the same buffer are the same input.** -/
theorem inputs_inj {a a' : Nat} {p p' : AccessPattern K.base} {x : Var K.xTys .real}
    (ha : K.inputs[a]? = some (p, x)) (ha' : K.inputs[a']? = some (p', x)) : a = a' ∧ p = p' := by
  unfold inputs at ha ha'
  rw [List.getElem?_zip_eq_some] at ha ha'
  have e : a = a' := (xVarsOf_idx K.pats a x ha.2).symm.trans (xVarsOf_idx K.pats a' x ha'.2)
  subst e
  exact ⟨rfl, Option.some.inj (ha.1.symm.trans ha'.1)⟩

/-- The input number `a`, by its pattern `K.patAt a`: for a kernel whose list of patterns is known, the
hypothesis `K.inputs[a]? = some (K.patAt a, x)` of the theorems is closed by `rfl`. -/
theorem inputs_patAt {a : Nat} {p : AccessPattern K.base} {x : Var K.xTys .real}
    (ha : K.inputs[a]? = some (p, x)) : K.patAt a = p := by
  unfold inputs at ha
  rw [List.getElem?_zip_eq_some] at ha
  unfold patAt
  rw [ha.1]
  rfl

/-- **The slot values are linear in the inputs**: the slot values of the tangents of the inputs are the
tangents of the slot values. -/
theorem slotVals_hasTan {V : Type} [NormedAddCommGroup V] [NormedSpace R V] {v dv : V}
    {xs : V → Ins R K.xTys} {dxs : Ins R K.xTys} (hx : InsTan v dv xs dxs) (c : Ctx R K.base)
    (s : Fin (h(K.slots)).numel) :
    HasTan v dv (fun q => (K.slotVals c (Ins.views K.xTys (xs q))).getFlat s)
      ((K.slotVals c (Ins.views K.xTys dxs)).getFlat s) := by
  obtain ⟨a, p, x, k, ha, hk, e⟩ := slot_cases K s.val s.isLt
  obtain rfl : s = ⟨K.off a + k, off_add_lt K ha hk⟩ := Fin.ext e
  simp only [slotVals_block K c _ ha hk]
  unfold AccessPattern.slotVal
  cases Cmp.evalInt .lt (k : Int) ((p.fcount (Γ := [.int]) (.var .here)).eval c ((c.gid : Int), ()))
  · exact HasTan.const 0
  · exact hx x _

variable [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] [KernelOps R]

/-- **Forward mode of a launch that reads its inputs through access patterns.** The inputs are functions of a
variable `v`, with the tangents `dxs v dv` (`InsTan`); the local function has a closed choice of active locals
and its run is smooth at the slot values of every item. The derivative is one launch of the tangent program. The
form of a rule of NumLeanAD. -/
theorem hasFwdFDeriv_run {V : Type} [NormedAddCommGroup V] [NormedSpace R V] (rules : List PrimRule)
    (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct) (hcl : K.closed rules acts = true) (params : Env R K.params)
    (bufs : Ins R K.bufs) {xs : V → Ins R K.xTys} {dxs : V → V → Ins R K.xTys}
    (hx : ∀ v dv, InsTan v dv xs (dxs v dv)) (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q}
    [TensorIndexType I nI q sh] (O : Type) {nO : Nat} [IndexType O nO] (h : nI * K.outs = nO)
    (hS : ∀ v : V, K.SmoothRun rules acts params bufs (xs v) I) :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun v => K.run params bufs (xs v) I O h)
      (fun v dv => (K.run params bufs (xs v) I O h, K.tanRun rules acts params bufs (xs v) (dxs v dv) I O h)) := by
  letI := rclikeOfOps R
  let := IndexType.fintype O
  -- the item and the output of an entry
  have hpos : ∀ o : O, (IndexType.toFin o).val / K.outs < nI ∧
      (IndexType.toFin o).val % K.outs < (h(K.outs)).numel := by
    intro o
    have ht : (IndexType.toFin o).val < nI * K.outs := h ▸ (IndexType.toFin o).isLt
    have hw : 0 < K.outs := by
      rcases Nat.eq_zero_or_pos K.outs with e | e
      · rw [e, Nat.mul_zero] at ht
        exact absurd ht (Nat.not_lt_zero _)
      · exact e
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht), Nat.mod_lt _ hw⟩
  have hS' : ∀ (v : V) (o : O),
      K.SmoothAt rules acts
        (K.bctx params (Ins.views K.bufs bufs) ((IndexType.toFin o).val / K.outs) sh.toList)
        (K.slotVals (K.bctx params (Ins.views K.bufs bufs) ((IndexType.toFin o).val / K.outs) sh.toList)
          (Ins.views K.xTys (xs v))) := by
    intro v o
    have := hS v (IndexType.fromFin ⟨_, (hpos o).1⟩)
    rwa [IndexType.toFin_fromFin] at this
  have key : ∀ v : V, ∃ D : V →L[R] Tensor R O,
      HasFDerivAt (fun v => K.run params bufs (xs v) I O h) D v ∧
        ∀ dv, D dv = K.tanRun rules acts params bufs (xs v) (dxs v dv) I O h := by
    intro v
    -- the derivatives of the slot values of the item of an entry
    have hsl : ∀ (o : O) (s : Fin (h(K.slots)).numel), ∃ f' : V →L[R] R,
        HasFDerivAt (fun q => (K.slotVals
          (K.bctx params (Ins.views K.bufs bufs) ((IndexType.toFin o).val / K.outs) sh.toList)
          (Ins.views K.xTys (xs q))).getFlat s) f' v ∧
        ∀ dv, f' dv = (K.slotVals
          (K.bctx params (Ins.views K.bufs bufs) ((IndexType.toFin o).val / K.outs) sh.toList)
          (Ins.views K.xTys (dxs v dv))).getFlat s := by
      intro o s
      obtain ⟨f', hf', -⟩ := slotVals_hasTan K (hx v 0) _ s
      refine ⟨f', hf', fun dv => ?_⟩
      obtain ⟨f'', hf'', e⟩ := slotVals_hasTan K (hx v dv)
        (K.bctx params (Ins.views K.bufs bufs) ((IndexType.toFin o).val / K.outs) sh.toList) s
      rw [← e, hf'.unique hf'']
    choose G hG hGv using hsl
    choose φ' hφ using fun o : O => localFn_hasFDerivAt K rules acts hr hcl _ _ (hS' v o)
    have hval : ∀ (q : V) (o : O), (K.run params bufs (xs q) I O h)[o]
        = K.localFn (K.bctx params (Ins.views K.bufs bufs) ((IndexType.toFin o).val / K.outs) sh.toList)
            (fun s => (K.slotVals
              (K.bctx params (Ins.views K.bufs bufs) ((IndexType.toFin o).val / K.outs) sh.toList)
              (Ins.views K.xTys (xs q))).getFlat s) ⟨(IndexType.toFin o).val % K.outs, (hpos o).2⟩ := by
      intro q o
      rw [getElem_run]
      unfold localFn
      rw [SmallTensor.Lemmas.ofFlat_getFlat]
      show (if hh : _ then _ else _) = _
      rw [dite_eq_left (hpos o).2]
    refine ⟨(NumLeanAD.Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun o : O =>
      (φ' o ⟨(IndexType.toFin o).val % K.outs, (hpos o).2⟩).comp (ContinuousLinearMap.pi (G o))), ?_, fun dv => ?_⟩
    · have hF : (fun v => K.run params bufs (xs v) I O h) = fun q =>
          NumLeanAD.Tensor.ofFnCLM (R := R) (Rs := Rs) (fun o : O => (K.run params bufs (xs q) I O h)[o]) := by
        funext q
        refine Tensor.Lemmas.ext fun o => ?_
        rw [NumLeanAD.Tensor.ofFnCLM_apply, getElem_ofFn]
      rw [hF]
      refine (NumLeanAD.Tensor.ofFnCLM (R := R) (Rs := Rs)).hasFDerivAt.comp v (hasFDerivAt_pi.2 fun o => ?_)
      simp only [hval]
      exact (hφ o _).comp v (hasFDerivAt_pi.2 fun s => hG o s)
    · refine Tensor.Lemmas.ext fun o => ?_
      show (Tensor.ofFn fun o : O => φ' o ⟨(IndexType.toFin o).val % K.outs, (hpos o).2⟩ (fun s => G o s dv))[o] = _
      rw [getElem_ofFn, getElem_tanRun]
      show _ = (if hh : _ then _ else _)
      rw [dite_eq_left (hpos o).2,
        tanK_evalAt K rules acts hr hcl params _ _ _ _ _ (hS' v o) (φ' o) (hφ o)]
      congr 1
      funext s
      exact hGv o s dv
  exact hasFwdFDeriv_from_hasFDerivAt (df := fun v => Classical.choose (key v))
    (fun v => (Classical.choose_spec (key v)).1) fun v dv => by
      rw [(Classical.choose_spec (key v)).2 dv]

/-- A continuous linear functional on small arrays, from its values at the unit arrays. -/
theorem clm_apply_eq_sum {n : Nat} (φ : (Fin n → R) →L[R] R) (v : Fin n → R) :
    φ v = ∑ s : Fin n, v s * φ (fun s' => if s' = s then 1 else 0) := by
  have e := LinearMap.pi_apply_eq_sum_univ (φ : (Fin n → R) →ₗ[R] R) v
  refine e.trans (Finset.sum_congr rfl fun s _ => ?_)
  have e' : (fun j : Fin n => if s = j then (1 : R) else 0) = fun s' => if s' = s then 1 else 0 :=
    funext fun j => by simp only [eq_comm]
  rw [smul_eq_mul, e']
  rfl

omit [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- **An entry of launch B**, for a pattern that computes the relation `r`: `dx[j]` plus the entries of the slot
buffer at the positions of the pairs that the backward slots of `j` name. -/
theorem getElem_gather_sum (p : AccessPattern K.base) (off : Nat) (params : Env R K.params) (bufs : Ins R K.bufs)
    {n : Nat} (A : R^[n]) {J : Type} {nJ : Nat} {qJ : Rank} {shJ : Shape qJ} [IndexType J nJ]
    [TensorIndexType J nJ qJ shJ] (dx : Tensor R J) {I : Type} (r : KernelLang.Rel I J) (encI : I → Nat)
    (hC : ∀ (j : Nat) (od : List Nat), p.Computes r encI (fun j : J => (IndexType.toFin j).val)
      (K.bctx params (Ins.views K.bufs bufs) j od)) (j : J) :
    (K.gather p off params bufs A dx)[j]
      = dx[j] + ∑ k' ∈ Finset.range (r.bcount j),
          r.bterm (fun i k _ => (AnyBuf.ofTensor A).view.read ((encI i * K.slots + off + k : Nat) : Int)) j k' := by
  rw [getElem_gather, gatherT_evalAt K p off params _ _ _ _ _ r encI _ j rfl (hC _ _),
    NumLean.KernelLang.Lemmas.accSum_eq_sum, AnyBuf.Lemmas.read_ofTensor_toFin dx j]

/-- **Launch B accumulates**: into a cotangent `dx` it gives `dx` plus what it gives into zero. -/
theorem gather_add (p : AccessPattern K.base) (off : Nat) (params : Env R K.params) (bufs : Ins R K.bufs)
    {n : Nat} (A : R^[n]) {J : Type} {nJ : Nat} {qJ : Rank} {shJ : Shape qJ} [IndexType J nJ]
    [TensorIndexType J nJ qJ shJ] (dx : Tensor R J) {I : Type} (r : KernelLang.Rel I J) (encI : I → Nat)
    (hC : ∀ (j : Nat) (od : List Nat), p.Computes r encI (fun j : J => (IndexType.toFin j).val)
      (K.bctx params (Ins.views K.bufs bufs) j od)) :
    K.gather p off params bufs A dx = dx + K.gather p off params bufs A 0 := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_add, getElem_gather_sum K p off params bufs A dx r encI hC j,
    getElem_gather_sum K p off params bufs A 0 r encI hC j, Tensor.Lemmas.getElem_zero, zero_add]

end Lemmas

/-- **The cotangent of the slot `s` of the item `i`**: the sum over the outputs of the derivative `φ' i q` of
the output `q` of the local function of the item in the direction of the slot `s`, times the cotangent of the
output (the entry `i * outs + q` of the buffer `w`). What launch A stores at `i * K.slots + s`. -/
noncomputable def cotOf {I : Type} {nI : Nat} [IndexType I nI]
    (φ' : I → Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R) (w : BufView R .real) (i : I) (s : Nat) :
    R :=
  if hs : s < (h(K.slots)).numel then
    ∑ q : Fin (h(K.outs)).numel, φ' i q (fun s' => if s' = ⟨s, hs⟩ then 1 else 0)
      * w.read ((K.outs * (IndexType.toFin i).val + q.val : Nat) : Int)
  else 0

namespace Lemmas

variable [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] [KernelOps R]

/-- **The adjoint of the tangent launch in one input, from the entries of a pullback.** For the input number
`a`, whose pattern `p` computes a relation `r` with its transpose, and tangents `D dx` of the inputs that are the
tensor `dx` at that input and zero at the others: a function `PB` of the cotangent of the outputs whose entry `j`
is the sum over the backward slots of `j` of the cotangents of the slots that they name (`K.cotOf`: the
derivatives of the outputs of the item in the direction of the slot, times the cotangents of the outputs) is the
adjoint of the tangent launch. The two launches (`hasAdjoint_tanRun`) and every other way to compute these sums
are instances. -/
theorem hasAdjoint_tanRun_of_cot (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (params : Env R K.params) (bufs : Ins R K.bufs) (xs : Ins R K.xTys)
    (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh] (O : Type)
    {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO] [TensorIndexType O nO qO shO] (h : nI * K.outs = nO)
    (hS : K.SmoothRun rules acts params bufs xs I)
    {a : Nat} {p : AccessPattern K.base} {x : Var K.xTys .real} (ha : K.inputs[a]? = some (p, x))
    {J : Type} {nJ : Nat} {qJ : Rank} {shJ : Shape qJ} [IndexType J nJ] [TensorIndexType J nJ qJ shJ]
    (r : KernelLang.Rel I J)
    (hC : ∀ (i : Nat) (od : List Nat), p.Computes r (fun i : I => (IndexType.toFin i).val)
      (fun j : J => (IndexType.toFin j).val) (K.bctx params (Ins.views K.bufs bufs) i od))
    (D : Tensor R J → Ins R K.xTys) (hD : ∀ dx, InsOnly x (D dx) (AnyBuf.ofTensor dx).view)
    (PB : Tensor R O → Tensor R J)
    (hPB : ∀ (w : Tensor R O) (φ' : I → Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R),
      (∀ (i : I) (q : Fin (h(K.outs)).numel),
        HasFDerivAt (fun p => K.localFn (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin i).val sh.toList) p q)
          (φ' i q) (fun s => (K.slotVals (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin i).val sh.toList)
            (Ins.views K.xTys xs)).getFlat s)) →
      ∀ j : J, (PB w)[j] = ∑ k' ∈ Finset.range (r.bcount j),
        r.bterm (fun i k _ => K.cotOf φ' (AnyBuf.ofTensor w).view i (K.off a + k)) j k') :
    letI := rclikeOfOps R
    _root_.HasAdjoint R (fun dx : Tensor R J => K.tanRun rules acts params bufs xs (D dx) I O h) PB := by
  letI := rclikeOfOps R
  let := IndexType.fintype I
  let := IndexType.fintype J
  let := IndexType.fintype O
  constructor
  intro dx w
  choose φ' hφ using fun i : I => localFn_hasFDerivAt K rules acts hr hcl _ _ (hS i)
  -- the tangent of the slot `s` of the item `i`
  obtain ⟨v, hv⟩ : ∃ v : I → Nat → R, ∀ i s, v i s
      = if hs : s < (h(K.slots)).numel then
          (K.slotVals (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin i).val sh.toList)
            (Ins.views K.xTys (D dx))).getFlat ⟨s, hs⟩
        else 0 := ⟨_, fun _ _ => rfl⟩
  have hPB := hPB w φ' hφ
  -- the tangent of an item, slot by slot
  have hItem : ∀ i : I,
      ∑ q : Fin (h(K.outs)).numel,
          (AnyBuf.ofTensor w).view.read ((K.outs * (IndexType.toFin i).val + q.val : Nat) : Int)
            * φ' i q (fun s => (K.slotVals (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin i).val sh.toList)
              (Ins.views K.xTys (D dx))).getFlat s)
        = ∑ k ∈ Finset.range (r.fcount i), r.fterm (fun i k j => K.cotOf φ' (AnyBuf.ofTensor w).view i (K.off a + k) * dx[j]) i k := by
    intro i
    have e1 : ∀ q : Fin (h(K.outs)).numel,
        (AnyBuf.ofTensor w).view.read ((K.outs * (IndexType.toFin i).val + q.val : Nat) : Int)
          * φ' i q (fun s => (K.slotVals (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin i).val sh.toList)
            (Ins.views K.xTys (D dx))).getFlat s)
        = ∑ s : Fin (h(K.slots)).numel, v i s.val * (φ' i q (fun s' => if s' = s then 1 else 0)
            * (AnyBuf.ofTensor w).view.read ((K.outs * (IndexType.toFin i).val + q.val : Nat) : Int)) := by
      intro q
      rw [clm_apply_eq_sum (φ' i q), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hv, dite_eq_left s.isLt]
      ring
    rw [Finset.sum_congr rfl fun q _ => e1 q, Finset.sum_comm]
    have e2 : ∀ s : Fin (h(K.slots)).numel,
        ∑ q : Fin (h(K.outs)).numel, v i s.val * (φ' i q (fun s' => if s' = s then 1 else 0)
          * (AnyBuf.ofTensor w).view.read ((K.outs * (IndexType.toFin i).val + q.val : Nat) : Int))
        = v i s.val * K.cotOf φ' (AnyBuf.ofTensor w).view i s.val := by
      intro s
      rw [← Finset.mul_sum, cotOf, dite_eq_left s.isLt]
    rw [Finset.sum_congr rfl fun s _ => e2 s, Fin.sum_univ_eq_sum_range (fun t => v i t * K.cotOf φ' (AnyBuf.ofTensor w).view i t) (h(K.slots)).numel,
      NumLean.KernelLang.Lemmas.sum_block (S := (h(K.slots)).numel) (s := p.slots) (off := K.off a)
        (fun k hk => off_add_lt K ha hk)]
    · -- the slots of the input
      have e3 : ∀ k, k < p.slots → v i (K.off a + k)
          = if k < r.fcount i then r.fterm (fun _ _ j => dx[j]) i k else 0 := by
        intro k hk
        rw [hv, dite_eq_left (show K.off a + k < (h(K.slots)).numel from off_add_lt K ha hk),
          slotVals_block K _ _ ha hk, (hD dx).at_x,
          AccessPattern.Lemmas.slotVal_eq (hC _ _) i rfl]
        split
        · unfold Rel.fterm
          cases r.fwd i k with
          | none => rfl
          | some j => exact AnyBuf.Lemmas.read_ofTensor_toFin dx j
        · rfl
      have hle : r.fcount i ≤ p.slots := (hC 0 []).fcount_le i
      rw [← Finset.sum_subset (Finset.range_subset_range.2 hle) fun k hk hn => by
        have hk' := Finset.mem_range.mp hk
        have : ¬ k < r.fcount i := fun h => hn (Finset.mem_range.mpr h)
        rw [e3 k hk', ite_eq_right this, zero_mul]]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [e3 k (Nat.lt_of_lt_of_le hk' hle), ite_eq_left hk']
      unfold Rel.fterm
      cases r.fwd i k with
      | none => exact zero_mul _
      | some j => exact mul_comm _ _
    · -- the slots of the other inputs: their tangents are zero
      intro t ht hn
      obtain ⟨a', p', x', k', ha', hk', e⟩ := slot_cases K t ht
      subst e
      rw [hv, dite_eq_left ht, slotVals_block K _ _ ha' hk']
      have hne : x' ≠ x := by
        rintro rfl
        obtain ⟨rfl, rfl⟩ := inputs_inj K ha ha'
        exact hn ⟨k', hk', rfl⟩
      unfold AccessPattern.slotVal
      rw [(hD dx).zero x' hne]
      cases Cmp.evalInt .lt (k' : Int) _ <;> exact zero_mul _
  -- the sum over the outputs is the sum over the items and their outputs
  have hRHS : ∑ o : O, w[o] * (K.tanRun rules acts params bufs xs (D dx) I O h)[o]
      = ∑ i : I, ∑ q : Fin (h(K.outs)).numel,
          (AnyBuf.ofTensor w).view.read ((K.outs * (IndexType.toFin i).val + q.val : Nat) : Int)
            * φ' i q (fun s => (K.slotVals (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin i).val sh.toList)
              (Ins.views K.xTys (D dx))).getFlat s) := by
    let e : O ≃ I × Fin (h(K.outs)).numel :=
      (IndexType.equivFin (I := O)).trans ((finCongr h.symm).trans
        (finProdFinEquiv.symm.trans (Equiv.prodCongr (IndexType.equivFin (I := I)).symm (Equiv.refl _))))
    rw [← Fintype.sum_prod_type (f := fun iq : I × Fin (h(K.outs)).numel =>
      (AnyBuf.ofTensor w).view.read ((K.outs * (IndexType.toFin iq.1).val + iq.2.val : Nat) : Int)
        * φ' iq.1 iq.2 (fun s => (K.slotVals
          (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin iq.1).val sh.toList)
          (Ins.views K.xTys (D dx))).getFlat s))]
    refine Fintype.sum_equiv e _ _ fun o => ?_
    have hdiv : (IndexType.toFin o).val / K.outs = (IndexType.toFin (e o).1).val := by
      show _ = (IndexType.toFin (IndexType.fromFin _ : I)).val
      rw [IndexType.toFin_fromFin]
      rfl
    have hmod : (IndexType.toFin o).val % K.outs = (e o).2.val := rfl
    have hw : w[o] = (AnyBuf.ofTensor w).view.read
        ((K.outs * (IndexType.toFin (e o).1).val + (e o).2.val : Nat) : Int) := by
      rw [← hdiv, ← hmod, Nat.div_add_mod]
      exact (AnyBuf.Lemmas.read_ofTensor_toFin w o).symm
    rw [hw, getElem_tanRun, hdiv, hmod]
    show _ * (if hh : _ then _ else _) = _
    rw [dite_eq_left (e o).2.isLt,
      tanK_evalAt K rules acts hr hcl params _ _ _ _ _ (hS (e o).1) (φ' (e o).1) (hφ (e o).1)]
  rw [inner_eq_sum_star, inner_eq_sum_star]
  simp only [LawfulROps.star_eq]
  rw [hRHS]
  simp only [hPB, hItem, Finset.sum_mul]
  rw [Rel.Lemmas.Transposed.sum_eq (hC 0 []).transposed fun i k j => K.cotOf φ' (AnyBuf.ofTensor w).view i (K.off a + k) * dx[j]]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k' _ => ?_
  unfold Rel.bterm
  cases r.bwd j k' with
  | none => exact zero_mul _
  | some ik => rfl


/-- **Reverse mode of a launch that reads its inputs through access patterns, one input at a time.** For the
input number `a`, whose pattern `p` computes a relation `r` with its transpose (the items and the sources
numbered row-major), and tangents `D dx` of the inputs that are the tensor `dx` at that input and zero at the
others: the tangent launch has the adjoint whose value at a cotangent `w` of the outputs is launch A (the
cotangents of the slots) followed by launch B of that input (the transposed gather), from zero. -/
theorem hasAdjoint_tanRun (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (params : Env R K.params) (bufs : Ins R K.bufs) (xs : Ins R K.xTys)
    (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh] (O : Type)
    {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO] [TensorIndexType O nO qO shO] (h : nI * K.outs = nO)
    (hS : K.SmoothRun rules acts params bufs xs I)
    {a : Nat} {p : AccessPattern K.base} {x : Var K.xTys .real} (ha : K.inputs[a]? = some (p, x))
    {J : Type} {nJ : Nat} {qJ : Rank} {shJ : Shape qJ} [IndexType J nJ] [TensorIndexType J nJ qJ shJ]
    (r : KernelLang.Rel I J)
    (hC : ∀ (i : Nat) (od : List Nat), p.Computes r (fun i : I => (IndexType.toFin i).val)
      (fun j : J => (IndexType.toFin j).val) (K.bctx params (Ins.views K.bufs bufs) i od))
    (D : Tensor R J → Ins R K.xTys) (hD : ∀ dx, InsOnly x (D dx) (AnyBuf.ofTensor dx).view) :
    letI := rclikeOfOps R
    _root_.HasAdjoint R (fun dx : Tensor R J => K.tanRun rules acts params bufs xs (D dx) I O h)
      (fun w : Tensor R O => K.gather p (K.off a) params bufs (K.slotBuf rules acts params bufs xs w I) 0) := by
  refine hasAdjoint_tanRun_of_cot K rules acts hr hcl params bufs xs I O h hS ha r hC D hD _ fun w φ' hφ j => ?_
  rw [getElem_gather_sum K p _ params bufs _ 0 r _ hC j, Tensor.Lemmas.getElem_zero, zero_add]
  refine Finset.sum_congr rfl fun k' hk' => ?_
  unfold Rel.bterm
  cases hb : r.bwd j k' with
  | none => rfl
  | some ik =>
    obtain ⟨i, k⟩ := ik
    have hk : k < p.slots :=
      AccessPattern.Lemmas.Computes.slot_lt (hC 0 []) (Finset.mem_range.mp hk') hb
    have hlt : K.off a + k < (h(K.slots)).numel := off_add_lt K ha hk
    show (AnyBuf.ofTensor (K.slotBuf rules acts params bufs xs w I)).view.read
      (((IndexType.toFin i).val * K.slots + K.off a + k : Nat) : Int) = K.cotOf φ' _ i (K.off a + k)
    rw [cotOf, dite_eq_left hlt, Nat.add_assoc,
      read_slotBuf K rules acts params bufs xs w I _ (IndexType.toFin i).isLt ⟨K.off a + k, hlt⟩,
      slotCot_evalAt K rules acts hr hcl params _ _ _ _ _ (hS i) (φ' i) (hφ i)]

end Lemmas

end PatternKernel

end NumLean.KernelLang
