/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.OfFnLemmas
public import NumLean.Kernel.Run.ElemKernelLemmas

/-!
# A kernel site as a launch of its kernel

A **kernel site** is a term that NumLean runs as one launch of a kernel it made from the term: `Tensor.ofFnK f c`,
whose certificate `c` holds the per-element kernel that `compile_ofFn` translated from the body of `f`, with the
captured scalars as its parameters and the captured tensors as its buffers. The derivative of a site is a launch
of the derivative of **that kernel** (`Kernel.fwd`, …), not a derivative of `f`: this file states the site as the
launch the transformations take.

* `ElemKernel.launch k params ins gdims m`: the launch of the kernel of `k` over the axes `gdims` into `m` scalars,
  from zeros (`Kernel.run` of `k.toKernel`, which needs no proof from the caller);
* `ElemKernel.Lemmas.run_eq_launch`: `k.run params ins J` is that launch with one scalar per index of `J`, read
  over `J`;
* `Tensor.Lemmas.ofFnK_eq_launch`: `Tensor.ofFnK f c` is the launch of `c.kernel` on `c.params` and `c.ins`.

In every model, with no law of the scalar.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The launch of a per-element kernel of reals into `m` scalars**, over the axes `gdims`, from zeros: one
launch of `k.toKernel`. The work item `g` stores its element at the position `g`; positions that no work item
stores to stay zero. -/
def ElemKernel.launch [KernelOps R] (k : ElemKernel .real) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) : Tensor R (Fin m) :=
  k.toKernel.run params ins gdims (Tensor.ofFn fun _ => 0)
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) gdims m)

/-- The launch into `M` scalars read over an index type with as many indices is the launch into that many
scalars. -/
theorem ElemKernel.Lemmas.launch_reindex [KernelOps R] (k : ElemKernel .real) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (J : Type) {nJ : Nat} [IndexType J nJ] {M : Nat} (e : M = nJ) :
    (k.launch params ins gdims M).reindex (J := J) e = (k.launch params ins gdims nJ).reindex (J := J) rfl := by
  subst e
  rfl

/-- **The launch of a per-element kernel over an index type is the launch of its kernel into one scalar per
index**, read over the index type. -/
theorem ElemKernel.Lemmas.run_eq_launch [KernelOps R] (k : ElemKernel .real) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q}
    [TensorIndexType J nJ q sh] :
    k.run params ins J = (k.launch params ins sh.toList nJ).reindex (J := J) rfl :=
  ElemKernel.Lemmas.launch_reindex k params ins sh.toList J _

end NumLean.KernelLang

namespace NumLean.Tensor

open NumLean.KernelLang

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {J : Type} {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh]

/-- **A site `Tensor.ofFnK f c` of scalars is the launch of its kernel** `c.kernel` on the captured parameters
and buffers, one work item per index of `J`. -/
theorem Lemmas.ofFnK_eq_launch [KernelOps R] (f : J → R) (c : OfFnKernel R f) :
    ofFnK f c = (c.kernel.launch c.params c.ins sh.toList nJ).reindex (J := J) rfl :=
  (show ofFnK f c = c.kernel.run c.params c.ins J from c.result_eq).trans
    (ElemKernel.Lemmas.run_eq_launch c.kernel c.params c.ins J)

end NumLean.Tensor
