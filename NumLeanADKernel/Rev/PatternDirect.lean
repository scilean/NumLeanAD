/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternTape

/-!
# The slot buffer as the cotangent

Launch A of reverse mode stores the cotangent of the slot `k` of the item `i` at `i * K.slots + k` of the slot
buffer, and launch B (`PatternKernel.gather`) adds, into every entry of an input, the slots that read it. For an
input whose slots are its entries in order, launch B is a copy: the slot buffer is the cotangent of the input.
This is the case of the own index (`AccessPattern.identity`) and of a row of the item
(`AccessPattern.block`), when the input is the only one with slots.

* `AccessPattern.Direct`: every source has one backward slot, and the pair it names is at the position of the
  source. A statement about the expressions of the pattern, by `rfl` for the two patterns above
  (`AccessPattern.Lemmas.identity_direct`, `block_direct`);
* `AccessPattern.Lemmas.Direct.bwd_eq`: what it says of a relation that the pattern computes;
* `PatternKernel.ofSlots`: the slot buffer over the index type of the input, a view;
* `PatternKernel.Lemmas.hasAdjoint_tanRun_direct`: the adjoint of the tangent launch in such an input is
  `ofSlots` of any slot buffer whose entries are the cotangents of the slots; `hasAdjoint_tanRun_tape_direct`
  and `hasAdjoint_tanRun_slots_direct` are the two forms of launch A. `kernel_rev` chooses them when the
  hypotheses hold by evaluation (`Rev/PatternCommand.lean`).
-/

@[expose] public section

open Filter Topology

namespace NumLean.KernelLang

open NumLean NumLean.Tensor NumLeanAD

attribute [local instance] nnfOfOps

namespace AccessPattern

variable {S : Sig}

/-- **The slots of a source are the source**: every source has one backward slot, and the position
`i * slots + k` of the pair that it names is the position of the source. -/
structure Direct (p : AccessPattern S) : Prop where
  /-- One backward slot. -/
  bcount : ∀ {Γ : List Ty} (j : Expr S Γ .int), p.bcount j = .litInt 1
  /-- It names the pair at the position of the source. -/
  bwd : ∀ {Γ : List Ty} (j k' : Expr S Γ .int), p.bwd j k' = j

/-- The identity pattern is direct. -/
theorem Lemmas.identity_direct (S : Sig) : (identity S).Direct := ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- The block pattern is direct. -/
theorem Lemmas.block_direct (S : Sig) (s : Nat) : (block S s).Direct := ⟨fun _ => rfl, fun _ _ => rfl⟩

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {I J : Type}

/-- **A relation that a direct pattern computes**: a source `j` has one backward slot, which names a pair
`(i, k)` with `encI i * p.slots + k = encJ j`. -/
theorem Lemmas.Direct.bwd_eq {p : AccessPattern S} (hd : p.Direct) {r : Rel I J} {encI : I → Nat}
    {encJ : J → Nat} {c : Ctx R S} (hC : p.Computes r encI encJ c) (j : J) :
    r.bcount j = 1 ∧ ∃ i k, r.bwd j 0 = some (i, k) ∧ encI i * p.slots + k = encJ j := by
  have hb := hC.eval_bcount (Γ := []) () (.litInt (encJ j)) j rfl
  rw [hd.bcount] at hb
  have h1 : r.bcount j = 1 := by
    have : ((1 : Nat) : Int) = (r.bcount j : Int) := hb
    exact (Int.ofNat.inj this).symm
  refine ⟨h1, ?_⟩
  have hw := hC.eval_bwd (Γ := []) () (.litInt (encJ j)) (.litInt 0) j 0 rfl rfl (by rw [h1]; exact Nat.one_pos)
  rw [hd.bwd] at hw
  cases hbw : r.bwd j 0 with
  | none =>
    rw [hbw] at hw
    have : ((encJ j : Nat) : Int) = -1 := hw
    omega
  | some ik =>
    obtain ⟨i, k⟩ := ik
    rw [hbw] at hw
    have : ((encJ j : Nat) : Int) = ((encI i * p.slots + k : Nat) : Int) := hw
    exact ⟨i, k, rfl, (Int.ofNat.inj this).symm⟩

end AccessPattern

namespace PatternKernel

variable (K : PatternKernel)

/-- Closes `nI * K.slots = nJ` for an input over the index type of the items (one slot) and over the items with
one more axis (a row per item). -/
macro "pattern_slots" : tactic =>
  `(tactic| first | exact Nat.mul_one _ | rfl | exact Nat.mul_assoc _ _ _ | simp [Nat.mul_assoc])

section Launch

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The slot buffer over the index type of an input whose slots are its entries in order**: a view of the
storage that launch A filled, no launch. `I` is the index type of the items. -/
def ofSlots (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh]
    (A : R^[axesSize sh.toList * (Ty.vec K.slots).outWidth]) (J : Type) {nJ : Nat} [IndexType J nJ]
    (h : nI * K.slots = nJ := by pattern_slots) : Tensor R J :=
  A.reindex (J := J) (by
    show axesSize sh.toList * K.slots = nJ
    rw [NumLean.KernelLang.Lemmas.axesSize_shape I]
    exact h)

/-- An entry of `ofSlots`: the slot buffer at the position of the entry. -/
theorem Lemmas.getElem_ofSlots (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q}
    [TensorIndexType I nI q sh] (A : R^[axesSize sh.toList * (Ty.vec K.slots).outWidth]) (J : Type) {nJ : Nat}
    [IndexType J nJ] (h : nI * K.slots = nJ) (j : J) :
    (K.ofSlots I A J h)[j] = (AnyBuf.ofTensor A).view.read (((IndexType.toFin j).val : Nat) : Int) := by
  have hlt : (IndexType.toFin j).val < axesSize sh.toList * (Ty.vec K.slots).outWidth := by
    show _ < axesSize sh.toList * K.slots
    rw [NumLean.KernelLang.Lemmas.axesSize_shape I, h]
    exact (IndexType.toFin j).isLt
  refine Eq.trans ?_ (AnyBuf.Lemmas.read_ofTensor A ⟨_, hlt⟩).symm
  unfold ofSlots
  rw [Tensor.Lemmas.getElem_reindex]
  rfl

end Launch

namespace Lemmas

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] [KernelOps R]

/-- **Reverse mode in an input whose slots are its entries in order, without launch B.** For the input number
`a` whose pattern `p` is direct and computes a relation `r`, and which has all the slots of the kernel
(`K.slots = p.slots`, so `K.off a = 0`): a slot buffer `A w` whose entry `i * K.slots + s` is the cotangent of the
slot `s` of the item `i` (`K.cotOf`), seen over the index type of the input (`K.ofSlots`), is the adjoint of the
tangent launch. -/
theorem hasAdjoint_tanRun_direct (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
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
    (hd : p.Direct) (hs : K.slots = p.slots) (ho : K.off a = 0) (hn : nI * K.slots = nJ)
    (A : Tensor R O → R^[axesSize sh.toList * (Ty.vec K.slots).outWidth])
    (hA : ∀ (w : Tensor R O) (φ' : I → Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R),
      (∀ (i : I) (q : Fin (h(K.outs)).numel),
        HasFDerivAt (fun p => K.localFn (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin i).val sh.toList) p q)
          (φ' i q) (fun s => (K.slotVals (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin i).val sh.toList)
            (Ins.views K.xTys xs)).getFlat s)) →
      ∀ (i : I) (s : Nat), s < K.slots →
        (AnyBuf.ofTensor (A w)).view.read (((IndexType.toFin i).val * K.slots + s : Nat) : Int)
          = K.cotOf φ' (AnyBuf.ofTensor w).view i s) :
    letI := rclikeOfOps R
    _root_.HasAdjoint R (fun dx : Tensor R J => K.tanRun rules acts params bufs xs (D dx) I O h)
      (fun w : Tensor R O => K.ofSlots I (A w) J hn) := by
  refine hasAdjoint_tanRun_of_cot K rules acts hr hcl params bufs xs I O h hS ha r hC D hD _ fun w φ' hφ j => ?_
  obtain ⟨h1, i, k, hbw, hpos⟩ := AccessPattern.Lemmas.Direct.bwd_eq hd (hC 0 []) j
  have hk : k < p.slots := AccessPattern.Lemmas.Computes.slot_lt (hC 0 []) (by rw [h1]; exact Nat.one_pos) hbw
  rw [h1, Finset.sum_range_one, getElem_ofSlots]
  unfold Rel.bterm
  rw [hbw, ho]
  show _ = K.cotOf φ' _ i (0 + k)
  have hpos' : (IndexType.toFin i).val * K.slots + k = (IndexType.toFin j).val := hs ▸ hpos
  rw [Nat.zero_add, ← hA w φ' hφ i k (hs ▸ hk), hpos']

/-- **Reverse mode with launch A by the tape and no launch B**: `hasAdjoint_tanRun_tape` for an input whose
slots are its entries in order. The pullback is one launch, the reverse sweep of the local function, whose
output is the cotangent of the input. -/
theorem hasAdjoint_tanRun_tape_direct (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) {st : Stmt K.base K.tanCtx} (hst : K.tapeStmt rules acts = some st)
    (params : Env R K.params) (bufs : Ins R K.bufs) (xs : Ins R K.xTys)
    (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh] (O : Type)
    {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO] [TensorIndexType O nO qO shO] (h : nI * K.outs = nO)
    (hS : K.SmoothRun rules acts params bufs xs I)
    {a : Nat} {p : AccessPattern K.base} {x : Var K.xTys .real} (ha : K.inputs[a]? = some (p, x))
    {J : Type} {nJ : Nat} {qJ : Rank} {shJ : Shape qJ} [IndexType J nJ] [TensorIndexType J nJ qJ shJ]
    (r : KernelLang.Rel I J)
    (hC : ∀ (i : Nat) (od : List Nat), p.Computes r (fun i : I => (IndexType.toFin i).val)
      (fun j : J => (IndexType.toFin j).val) (K.bctx params (Ins.views K.bufs bufs) i od))
    (D : Tensor R J → Ins R K.xTys) (hD : ∀ dx, InsOnly x (D dx) (AnyBuf.ofTensor dx).view)
    (hd : p.Direct) (hs : K.slots = p.slots) (ho : K.off a = 0) (hn : nI * K.slots = nJ) :
    letI := rclikeOfOps R
    _root_.HasAdjoint R (fun dx : Tensor R J => K.tanRun rules acts params bufs xs (D dx) I O h)
      (fun w : Tensor R O => K.ofSlots I (K.slotBufTape st params bufs xs w I) J hn) := by
  refine hasAdjoint_tanRun_direct K rules acts hr hcl params bufs xs I O h hS ha r hC D hD hd hs ho hn _
    fun w φ' hφ i s hlt => ?_
  have hlt' : s < (h(K.slots)).numel := hlt
  rw [cotOf, dite_eq_left hlt',
    read_slotBufTape K st params bufs xs w I _ (IndexType.toFin i).isLt ⟨s, hlt'⟩,
    tapeK_evalAt K rules acts hr hcl hst params _ _ _ _ _ (hS i) (φ' i) (hφ i)]

/-- **Reverse mode with launch A by the forward derivative per slot and no launch B**: `hasAdjoint_tanRun` for an
input whose slots are its entries in order. -/
theorem hasAdjoint_tanRun_slots_direct (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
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
    (hd : p.Direct) (hs : K.slots = p.slots) (ho : K.off a = 0) (hn : nI * K.slots = nJ) :
    letI := rclikeOfOps R
    _root_.HasAdjoint R (fun dx : Tensor R J => K.tanRun rules acts params bufs xs (D dx) I O h)
      (fun w : Tensor R O => K.ofSlots I (K.slotBuf rules acts params bufs xs w I) J hn) := by
  refine hasAdjoint_tanRun_direct K rules acts hr hcl params bufs xs I O h hS ha r hC D hD hd hs ho hn _
    fun w φ' hφ i s hlt => ?_
  have hlt' : s < (h(K.slots)).numel := hlt
  rw [cotOf, dite_eq_left hlt',
    read_slotBuf K rules acts params bufs xs w I _ (IndexType.toFin i).isLt ⟨s, hlt'⟩,
    slotCot_evalAt K rules acts hr hcl params _ _ _ _ _ (hS i) (φ' i) (hφ i)]

end Lemmas

end PatternKernel

end NumLean.KernelLang
