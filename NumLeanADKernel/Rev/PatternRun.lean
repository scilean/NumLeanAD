/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternEval

/-!
# The launches of a pattern kernel

For a `PatternKernel` `K` (`Rev/Pattern.lean`), on NumLean tensors over any index types and on every backend
(`[KernelOps R]`), in every model (`[ROps R]` only, floats included). The items of a launch are the indices of
an index type `I` (the axes of `I` are the axes of the launch); a differentiated input is a tensor over any index
type (`R^[n]`, `R^[ny, nx]`, …), passed as a buffer (`(↑x, ↑y, ())`); the outputs are one tensor over an index
type `O` with `outs` entries per item, the output `c` of the item `i` at the row-major position `i * outs + c`
(`O = I` for one output, `O = I × Fin outs` in general).

* `PatternKernel.run K params bufs xs I O`: **the forward launch**. One launch of `K.forward`;
* `PatternKernel.tanRun K rules acts params bufs xs dxs I O`: **the tangent launch** (forward mode). One launch
  of `K.tanK`;
* `PatternKernel.slotBuf K rules acts params bufs xs w I`: **launch A**, the slot buffer: the cotangents of the
  slots of all the items, the slot `k` of the item `i` at `i * K.slots + k`. One launch of `K.slotCot`, one
  writer per location;
* `PatternKernel.gather K p off params bufs A dx`: **launch B** for one input: the cotangent `dx` after the
  accumulation of the transposed gather of the slot buffer `A`. One launch of `K.gatherT p off` that stores into
  the buffer of `dx` (`ElemKernel.runInPlace`); its proposition is proved for every pattern
  (`Lemmas.gatherT_inPlace`), so the caller gives no proof.

The entries (`Lemmas.getElem_run`, `getElem_tanRun`, `read_slotBuf`, `getElem_gather`) are what the items
compute (`Rev/PatternEval.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

/-- Closes `nI * K.outs = nO` for the usual output types of a launch of a pattern kernel: `O = I` for one output
and `O = I × Fin outs`. -/
macro "pattern_out" : tactic => `(tactic| first | exact Nat.mul_one _ | rfl | simp)

section Flat

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **An entry of the storage of a launch of a per-element kernel, seen over an index type**: the scalar
`toFin o % w` of the element of the work item `toFin o / w`, with `w` the width of the element. -/
theorem ElemKernel.Lemmas.getElem_runFlat_reindex {out : Ty} (k : ElemKernel out) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (O : Type) {nO : Nat} [IndexType O nO]
    (h : axesSize gdims * out.outWidth = nO) (o : O) :
    ((k.runFlat params ins gdims).reindex (J := O) h)[o]
      = out.scalar (k.evalAt params (Ins.views k.sig.bufs ins) ((IndexType.toFin o).val / out.outWidth) gdims)
          ((IndexType.toFin o).val % out.outWidth) := by
  have ht : (IndexType.toFin o).val < axesSize gdims * out.outWidth := h ▸ (IndexType.toFin o).isLt
  have hw : 0 < out.outWidth := by
    rcases Nat.eq_zero_or_pos out.outWidth with e | e
    · rw [e, Nat.mul_zero] at ht
      exact absurd ht (Nat.not_lt_zero _)
    · exact e
  have hg : (IndexType.toFin o).val / out.outWidth < axesSize gdims :=
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
  have hc : (IndexType.toFin o).val % out.outWidth < out.outWidth := Nat.mod_lt _ hw
  have hh := ElemKernel.Lemmas.getElem_runFlat k params ins gdims (hK := rfl) _ _ hg hc
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat] at hh
  rw [Tensor.Lemmas.getElem_reindex, Tensor.Lemmas.getElem_fin_eq_getElem_nat]
  exact (Tensor.Lemmas.getElem_nat_congr _ (by
    show (IndexType.toFin o).val = _
    exact (Nat.div_add_mod _ _).symm) _ _).trans hh

end Flat

namespace PatternKernel

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] (K : PatternKernel)

/-- **The forward launch** of a pattern kernel: one item per index of `I` reads the inputs `xs` through the
patterns. The outputs are a tensor over `O`: `K.outs` entries per item, in row-major order.

The kernel object `obj` (by default the program of the launch, as for `ElemKernel.run`) is what the compiled code
launches. Its default is elaborated at the call, where `K` is a constant: a closed term, built once. Computed
inside this function it would be a new object at every call, which the host compares with the one it kept. The
other launches of a pattern kernel (`tanRun`, `slotBuf`, `slotBufTape`, `gather`, `pullOne`) take theirs the same
way. -/
def run (params : Env R K.params) (bufs : Ins R K.bufs) (xs : Ins R K.xTys) (I : Type) {nI : Nat}
    [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh] (O : Type) {nO : Nat} [IndexType O nO]
    (h : nI * K.outs = nO := by pattern_out) (obj : Kernel := K.forward.toKernel)
    (hobj : obj = K.forward.toKernel := by rfl) : Tensor R O :=
  (K.forward.runFlat params (Ins.append xs bufs) sh.toList obj hobj).reindex (J := O) (by
    show axesSize sh.toList * K.outs = nO
    rw [Lemmas.axesSize_shape I]
    exact h)

/-- **The tangent launch** (forward mode): the tangents of the outputs for the tangents `dxs` of the inputs. -/
def tanRun (rules : List PrimRule) (acts : Nat → Bool) (params : Env R K.params) (bufs : Ins R K.bufs)
    (xs dxs : Ins R K.xTys) (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q}
    [TensorIndexType I nI q sh] (O : Type) {nO : Nat} [IndexType O nO] (h : nI * K.outs = nO := by pattern_out)
    (obj : Kernel := (K.tanK rules acts).toKernel) (hobj : obj = (K.tanK rules acts).toKernel := by rfl) :
    Tensor R O :=
  ((K.tanK rules acts).runFlat params (Ins.append (Ins.append xs dxs) bufs) sh.toList obj hobj).reindex (J := O) (by
    show axesSize sh.toList * K.outs = nO
    rw [Lemmas.axesSize_shape I]
    exact h)

/-- **Launch A**: the slot buffer of the cotangent `w` of the outputs, at the inputs `xs`. The cotangent of the
slot `k` of the item at the row-major position `i` is its entry `i * K.slots + k`. -/
def slotBuf (rules : List PrimRule) (acts : Nat → Bool) (params : Env R K.params) (bufs : Ins R K.bufs)
    (xs : Ins R K.xTys) {O : Type} {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO]
    [TensorIndexType O nO qO shO] (w : Tensor R O) (I : Type) {nI : Nat} [IndexType I nI] {q : Rank}
    {sh : Shape q} [TensorIndexType I nI q sh] (obj : Kernel := (K.slotCot rules acts).toKernel)
    (hobj : obj = (K.slotCot rules acts).toKernel := by rfl) :
    R^[axesSize sh.toList * (Ty.vec K.slots).outWidth] :=
  (K.slotCot rules acts).runFlat params (AnyBuf.ofTensor w, Ins.append xs bufs) sh.toList obj hobj

/-- **Launch B** for the input with the pattern `p`, whose slots start at `off`: for every entry `j` of `dx`, the
entries of the slot buffer `A` of the slots that read `j` are added to `dx[j]`, in the order of the backward
slots. The launch stores into the buffer of `dx`. -/
def gather (p : AccessPattern K.base) (off : Nat) (params : Env R K.params) (bufs : Ins R K.bufs) {n : Nat}
    (A : R^[n]) {J : Type} {nJ : Nat} {qJ : Rank} {shJ : Shape qJ} [IndexType J nJ] [TensorIndexType J nJ qJ shJ]
    (dx : Tensor R J) (obj : Kernel := (K.gatherT p off).toKernel)
    (hobj : obj = (K.gatherT p off).toKernel := by rfl) : Tensor R J :=
  ((K.gatherT p off).runInPlace params (AnyBuf.ofTensor A, AnyBuf.ofTensor dx, bufs) (.there .here)
    (Lemmas.gatherT_inPlace K p off _ _ _ _) obj hobj).reindex (I := Fin nJ) (J := J) rfl

namespace Lemmas

/-- **An entry of the forward launch**: the output `toFin o % outs` of the local function of the item
`toFin o / outs` at its slot values. -/
theorem getElem_run (params : Env R K.params) (bufs : Ins R K.bufs) (xs : Ins R K.xTys) (I : Type) {nI : Nat}
    [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh] (O : Type) {nO : Nat} [IndexType O nO]
    (h : nI * K.outs = nO) (o : O) :
    (K.run params bufs xs I O h)[o]
      = Ty.scalar (.vec K.outs)
          (K.localVal (K.bctx params (Ins.views K.bufs bufs) ((IndexType.toFin o).val / K.outs) sh.toList)
            (K.slotVals (K.bctx params (Ins.views K.bufs bufs) ((IndexType.toFin o).val / K.outs) sh.toList)
              (Ins.views K.xTys xs)))
          ((IndexType.toFin o).val % K.outs) := by
  refine (ElemKernel.Lemmas.getElem_runFlat_reindex K.forward params (Ins.append xs bufs) sh.toList O _ o).trans ?_
  show Ty.scalar (.vec K.outs) (K.forward.evalAt params (Ins.views (K.xTys ++ K.bufs) (Ins.append xs bufs))
    ((IndexType.toFin o).val / K.outs) sh.toList) ((IndexType.toFin o).val % K.outs) = _
  rw [Ins.Lemmas.views_append, forward_evalAt]

/-- **An entry of the tangent launch**: the scalar of what the item of `K.tanK` returns. -/
theorem getElem_tanRun (rules : List PrimRule) (acts : Nat → Bool) (params : Env R K.params)
    (bufs : Ins R K.bufs) (xs dxs : Ins R K.xTys) (I : Type) {nI : Nat} [IndexType I nI] {q : Rank}
    {sh : Shape q} [TensorIndexType I nI q sh] (O : Type) {nO : Nat} [IndexType O nO] (h : nI * K.outs = nO)
    (o : O) :
    (K.tanRun rules acts params bufs xs dxs I O h)[o]
      = Ty.scalar (.vec K.outs)
          ((K.tanK rules acts).evalAt params
            (Bufs.append (Bufs.append (Ins.views K.xTys xs) (Ins.views K.xTys dxs)) (Ins.views K.bufs bufs))
            ((IndexType.toFin o).val / K.outs) sh.toList)
          ((IndexType.toFin o).val % K.outs) := by
  refine (ElemKernel.Lemmas.getElem_runFlat_reindex (K.tanK rules acts) params
    (Ins.append (Ins.append xs dxs) bufs) sh.toList O _ o).trans ?_
  show Ty.scalar (.vec K.outs) ((K.tanK rules acts).evalAt params
    (Ins.views ((K.xTys ++ K.xTys) ++ K.bufs) (Ins.append (Ins.append xs dxs) bufs))
    ((IndexType.toFin o).val / K.outs) sh.toList) ((IndexType.toFin o).val % K.outs) = _
  rw [Ins.Lemmas.views_append, Ins.Lemmas.views_append]

/-- **The slot buffer at the position of the slot `k` of the item `i`**: the component `k` of what the item `i`
of launch A returns. -/
theorem read_slotBuf (rules : List PrimRule) (acts : Nat → Bool) (params : Env R K.params) (bufs : Ins R K.bufs)
    (xs : Ins R K.xTys) {O : Type} {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO]
    [TensorIndexType O nO qO shO] (w : Tensor R O) (I : Type) {nI : Nat} [IndexType I nI] {q : Rank}
    {sh : Shape q} [TensorIndexType I nI q sh] (i : Nat) (hi : i < nI) (k : Fin (h(K.slots)).numel) :
    (AnyBuf.ofTensor (K.slotBuf rules acts params bufs xs w I)).view.read ((i * K.slots + k.val : Nat) : Int)
      = ((K.slotCot rules acts).evalAt params
          ((AnyBuf.ofTensor w).view, Bufs.append (Ins.views K.xTys xs) (Ins.views K.bufs bufs)) i
            sh.toList).getFlat k := by
  have hg : i < axesSize sh.toList := by rw [NumLean.KernelLang.Lemmas.axesSize_shape I]; exact hi
  have hc : k.val < (Ty.vec K.slots).outWidth := k.isLt
  have h := ElemKernel.Lemmas.getElem_runFlat (K.slotCot rules acts) params
    (AnyBuf.ofTensor w, Ins.append xs bufs) sh.toList (hK := rfl) i k.val hg hc
  have e : i * K.slots + k.val = (Ty.vec K.slots).outWidth * i + k.val := by
    show i * K.slots + k.val = K.slots * i + k.val
    rw [Nat.mul_comm]
  rw [e]
  refine (AnyBuf.Lemmas.read_ofTensor (K.slotBuf rules acts params bufs xs w I)
    ⟨_, ElemKernel.Lemmas.scalar_lt hg hc⟩).trans (h.trans ?_)
  show (if hh : k.val < (h(K.slots)).numel then SmallTensor.getFlat _ ⟨k.val, hh⟩ else 0) = _
  rw [dite_eq_left k.isLt]
  show SmallTensor.getFlat ((K.slotCot rules acts).evalAt params
    ((AnyBuf.ofTensor w).view, Ins.views (K.xTys ++ K.bufs) (Ins.append xs bufs)) i sh.toList) k = _
  rw [Ins.Lemmas.views_append]

/-- **An entry of launch B**: what the item of the source returns, computed from the contents of the buffers
before the launch. -/
theorem getElem_gather (p : AccessPattern K.base) (off : Nat) (params : Env R K.params) (bufs : Ins R K.bufs)
    {n : Nat} (A : R^[n]) {J : Type} {nJ : Nat} {qJ : Rank} {shJ : Shape qJ} [IndexType J nJ]
    [TensorIndexType J nJ qJ shJ] (dx : Tensor R J) (j : J) :
    (K.gather p off params bufs A dx)[j]
      = (K.gatherT p off).evalAt params
          ((AnyBuf.ofTensor A).view, (AnyBuf.ofTensor dx).view, Ins.views K.bufs bufs) (IndexType.toFin j).val
          [nJ] :=
  ElemKernel.Lemmas.getElem_runInPlace (K.gatherT p off) params (AnyBuf.ofTensor A, AnyBuf.ofTensor dx, bufs)
    (.there .here) (gatherT_inPlace K p off _ _ _ _) (IndexType.toFin j)

end Lemmas

end PatternKernel

end NumLean.KernelLang
