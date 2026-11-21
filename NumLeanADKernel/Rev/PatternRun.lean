import NumLeanADKernel.Rev.PatternEval
import NumLean.Kernel.Run.ElemKernelLemmas
import NumLean.Kernel.Run.StoreKernel.RunLemmas

/-!
# The three launches of a pattern kernel

For a `PatternKernel` `K` (`Rev/Pattern.lean`), on NumLean tensors and on every backend (`[KernelOps R]`), in
every model (`[ROps R]` only, floats included):

* `PatternKernel.run K params bufs x m`: **the forward launch**, `m` items, the tensor of the values of the
  local function at the slot values of the items. One launch of `K.forward`;
* `PatternKernel.slotBuf K rules acts params bufs x w`: **launch A**, the slot buffer: the cotangents of the
  slots of all the items, the slot `k` of the item `i` at `i * slots + k`. One launch of `K.slotCot`, one
  writer per location;
* `PatternKernel.pullback K rules acts params bufs x w dx`: **launch A, then launch B in place**: the cotangent
  `dx` after the accumulation of the transposed gather of the slot buffer. Launch B is one launch of
  `K.gatherT` that stores into the buffer of `dx` (`StoreKernel.runInPlace`); its two propositions are proved
  for every pattern (`Lemmas.gatherT_independent`, `Lemmas.gatherT_inPlace`), so the caller gives no proof.

The entries (`Lemmas.getElem_run`, `Lemmas.read_slotBuf`, `Lemmas.getElem_pullback`) are what the items compute
(`Rev/PatternEval.lean`).
-/

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

namespace PatternKernel

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] (K : PatternKernel)

/-- **The forward launch** of a pattern kernel: `m` items read the tensor `x` through the pattern. -/
def run (params : Env R K.params) (bufs : Ins R K.bufs) {n : Nat} (x : R^[n]) (m : Nat) : R^[m] :=
  K.forward.run params (AnyBuf.ofTensor x, bufs) (Fin m)

/-- **Launch A**: the slot buffer of the cotangent `w` of the output, at the input `x`. The cotangent of the
slot `k` of the item `i` is its entry `i * slots + k`. -/
def slotBuf (rules : List PrimRule) (acts : Nat → Bool) (params : Env R K.params) (bufs : Ins R K.bufs) {n m : Nat}
    (x : R^[n]) (w : R^[m]) : R^[axesSize [m] * (Ty.vec K.pat.slots).outWidth] :=
  (K.slotCot rules acts).runFlat params (AnyBuf.ofTensor w, AnyBuf.ofTensor x, bufs) [m]

/-- **The pullback of the forward launch, accumulated into `dx`**: launch A fills the slot buffer, and launch B
adds, for every entry `j` of `dx`, the entries of the slot buffer of the slots that read `j`, in the order of
the backward slots. Launch B stores into the buffer of `dx`. -/
def pullback (rules : List PrimRule) (acts : Nat → Bool) (params : Env R K.params) (bufs : Ins R K.bufs)
    {n m : Nat} (x : R^[n]) (w : R^[m]) (dx : R^[n]) : R^[n] :=
  K.gatherT.runInPlace params (AnyBuf.ofTensor (K.slotBuf rules acts params bufs x w), AnyBuf.ofTensor dx, bufs)
    (n : Nat) (.there .here) (Lemmas.gatherT_independent K _ _ _ _) (Lemmas.gatherT_inPlace K _ _ _ _)

namespace Lemmas

/-- **An entry of the forward launch**: the local function of the item at its slot values. -/
theorem getElem_run (params : Env R K.params) (bufs : Ins R K.bufs) {n : Nat} (x : R^[n]) (m : Nat) (i : Fin m) :
    (K.run params bufs x m)[i]
      = K.localVal (K.bctx params (Ins.views K.bufs bufs) i.val [m])
          (K.slotVals (K.bctx params (Ins.views K.bufs bufs) i.val [m]) (AnyBuf.ofTensor x).view) :=
  (ElemKernel.Lemmas.getElem_run K.forward params (AnyBuf.ofTensor x, bufs) (Fin m) i).trans
    (forward_evalAt K params (AnyBuf.ofTensor x).view (Ins.views K.bufs bufs) i.val [m])

/-- **The slot buffer at the position of the slot `k` of the item `i`**: the component `k` of what the item `i`
of launch A returns. -/
theorem read_slotBuf (rules : List PrimRule) (acts : Nat → Bool) (params : Env R K.params) (bufs : Ins R K.bufs)
    {n m : Nat} (x : R^[n]) (w : R^[m]) (i : Fin m) (k : Fin (h(K.pat.slots)).numel) :
    (AnyBuf.ofTensor (K.slotBuf rules acts params bufs x w)).view.read ((i.val * K.pat.slots + k.val : Nat) : Int)
      = ((K.slotCot rules acts).evalAt params
          ((AnyBuf.ofTensor w).view, (AnyBuf.ofTensor x).view, Ins.views K.bufs bufs) i.val [m]).getFlat k := by
  have hg : i.val < axesSize [m] := by simp [axesSize]
  have hc : k.val < (Ty.vec K.pat.slots).outWidth := k.isLt
  have h := ElemKernel.Lemmas.getElem_runFlat (K.slotCot rules acts) params
    (AnyBuf.ofTensor w, AnyBuf.ofTensor x, bufs) [m] i.val k.val hg hc
  have e : i.val * K.pat.slots + k.val = (Ty.vec K.pat.slots).outWidth * i.val + k.val := by
    show i.val * K.pat.slots + k.val = K.pat.slots * i.val + k.val
    rw [Nat.mul_comm]
  rw [e]
  refine (AnyBuf.Lemmas.read_ofTensor (K.slotBuf rules acts params bufs x w)
    ⟨_, ElemKernel.Lemmas.scalar_lt hg hc⟩).trans (h.trans ?_)
  show (if hh : k.val < (h(K.pat.slots)).numel then SmallTensor.getFlat _ ⟨k.val, hh⟩ else 0) = _
  rw [dite_eq_left k.isLt]
  rfl

/-- **An entry of the accumulated pullback**: `dx[j]` plus the entries of the slot buffer at the positions of
the backward slots of `j`, added in the order of the slots. -/
theorem getElem_pullback (rules : List PrimRule) (acts : Nat → Bool) (params : Env R K.params)
    (bufs : Ins R K.bufs) {n m : Nat} (x : R^[n]) (w : R^[m]) (dx : R^[n]) (j : Fin n) :
    (K.pullback rules acts params bufs x w dx)[j]
      = accSum dx[j]
          (fun k' => (AnyBuf.ofTensor (K.slotBuf rules acts params bufs x w)).view.read
            ((K.pat.bwd (Γ := [.int]) .gid (.var .here)).eval (K.bctx params (Ins.views K.bufs bufs) j.val [n])
              ((k' : Int), ())))
          ((K.pat.bcount (Γ := []) .gid).eval (K.bctx params (Ins.views K.bufs bufs) j.val [n]) ()).toNat := by
  have hI := gatherT_independent K params
    ((AnyBuf.ofTensor (K.slotBuf rules acts params bufs x w)).view, (AnyBuf.ofTensor dx).view,
      Ins.views K.bufs bufs) (n : Nat) n
  have h := StoreKernel.Lemmas.getElem_runInPlace K.gatherT params
    (AnyBuf.ofTensor (K.slotBuf rules acts params bufs x w), AnyBuf.ofTensor dx, bufs) (n : Nat) (.there .here)
    (gatherT_independent K _ _ _ _) (gatherT_inPlace K _ _ _ _) j
  have hd := StoreKernel.Lemmas.evalSeq_dest K.gatherT params
    ((AnyBuf.ofTensor (K.slotBuf rules acts params bufs x w)).view, (AnyBuf.ofTensor dx).view,
      Ins.views K.bufs bufs) (n : Nat) n hI (initFn dx) (i := j.val) (s := 0) j.isLt Nat.one_pos
    ⟨Int.natCast_nonneg _, by rw [gatherT_destAt]; exact_mod_cast j.isLt⟩
  rw [gatherT_destAt, Int.toNat_natCast, gatherT_valAt, AnyBuf.Lemmas.read_ofTensor dx j] at hd
  exact h.trans hd

end Lemmas

end PatternKernel

end NumLean.KernelLang
