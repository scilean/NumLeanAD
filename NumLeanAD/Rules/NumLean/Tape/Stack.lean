/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Basic
public import NumLeanAD.AD.Tape.Stack

/-!
# Dense tape stacks over `Tensor`

A stack of `n` tapes of a type `τ` with a flat representation (`HasFlatRepr τ Ks nX`: the scalar
`R` itself, or a `Tensor R I`, whose components lie contiguously) is the tensor `Tensor τ (Fin n)`:
`R ↦ R^[n]`, an unboxed array of the scalars, and `Tensor R I ↦ Tensor (Tensor R I) (Fin n)`, the
`n` tensors stacked in one buffer (the row-major layout of `Tensor R (Fin n × I)`, which `curry`
reinterprets at no cost). `set` is `Tensor.set`, one `HasFlatRepr.set` of the slab at the step's
offset (in place when the stack is unshared), `get` is `getElem` (one `readBlock`), and the two
laws are `getElem_set_eq`/`getElem_set_ne`. The instance has low priority so that a product of
tapes is stored as a product of stacks (`TapeStack.instProd`, structure of arrays), not as one
tensor of pairs.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (Tensor ArrayType HasDefaultFlatRepr HasFlatRepr)

/-- `n` tapes of `τ` as `Tensor τ (Fin n)`: `R^[n]` for a scalar, the stacked tensors for a
`Tensor R I`. -/
instance (priority := low) TapeStack.instTensor {τ Ks K : Type} {nX : ℕ} [HasDefaultFlatRepr τ Ks]
    [ArrayType Ks K] [HasFlatRepr τ Ks nX] [Zero K] {n : ℕ} : TapeStack τ n (Tensor τ (Fin n)) where
  empty := 0
  set s i t := s.set i t
  get s i := s[i]
  get_set_same s i t := Tensor.Lemmas.getElem_set_eq s i t trivial
  get_set_other s i j t h := Tensor.Lemmas.getElem_set_ne s i j t trivial trivial h

/-- The stack of scalar tapes is `R^[n]`. -/
example {R Rs : Type} [NumLean.RealModelOps R Rs] {n : ℕ} : TapeStack R n (R^[n]) := inferInstance

/-- The stack of tensor tapes is the stacked tensor. -/
example {R Rs : Type} [NumLean.RealModelOps R Rs] {n m : ℕ} :
    TapeStack (R^[m]) n (Tensor (R^[m]) (Fin n)) := inferInstance

/-- A pair of a scalar and a tensor tape is stored as two stacks. -/
example {R Rs : Type} [NumLean.RealModelOps R Rs] {n m : ℕ} :
    TapeStack (R × R^[m]) n (R^[n] × Tensor (R^[m]) (Fin n)) := inferInstance

/-- Tapeless steps are stored as `Unit`, whatever the scalar. -/
example {n : ℕ} : TapeStack Unit n Unit := inferInstance

end NumLeanAD
