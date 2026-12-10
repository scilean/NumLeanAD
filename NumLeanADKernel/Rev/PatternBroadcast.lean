/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternCommand

/-!
# The broadcast pattern: a scalar input of a pattern kernel

A scalar that every item reads is a differentiated input of a pattern kernel through **the broadcast pattern**:
the input is a tensor with one entry (`R^[1]`), every item has one slot, which reads the entry `0`; backward,
the entry `0` is read by every item. A pattern written from its four expressions, as a user writes one.

* `Rel.broadcast m`: the relation between the `m` items and the one source;
  `Rel.Lemmas.broadcast_transposed`;
* `AccessPattern.broadcast S m`: the pattern (`m`: the number of items, as an expression);
  `AccessPattern.Lemmas.broadcast_computes` (items and source numbered by themselves) and
  `broadcast_computes_toFin` (items over any index type, numbered row-major: `Computes.onIndex`).

* `Rel.broadcastN m s`, `AccessPattern.broadcastN S s m`: the same for **a tensor with `s` entries that every item
  reads** (a small tensor of coefficients read in a fold): every item has `s` slots, the slot `k` reads the entry
  `k`; `AccessPattern.Lemmas.broadcastN_computes`.

The cotangent of the scalar is the sum of the cotangents of its slot over the items: launch B over the one
source is one work item that adds them in the order of the items (a reduction in one work item; a launch that
sums in parallel is NumLean's `sumPartials`, which is not used here).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

/-- **The broadcast relation**: every one of the `m` items reads the one source through its one slot; the source
is read by the item `k'` through its backward slot `k'`. -/
def Rel.broadcast (m : Nat) : Rel (Fin m) (Fin 1) where
  fcount _ := 1
  fwd _ _ := some 0
  bcount _ := m
  bwd _ k' := if h : k' < m then some (⟨k', h⟩, 0) else none

/-- The broadcast relation is a relation with its transpose. -/
theorem Rel.Lemmas.broadcast_transposed (m : Nat) : (Rel.broadcast m).Transposed where
  sound j k' i k hk' hb := by
    simp only [Rel.broadcast, dite_eq_left (show k' < m from hk'), Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    exact ⟨Nat.one_pos, congrArg some (Subsingleton.elim _ _)⟩
  complete i k j hk _ := by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact ⟨i.val, i.isLt, by simp [Rel.broadcast]⟩
  inj j k₁ k₂ p h1 h2 hb1 hb2 := by
    simp only [Rel.broadcast, dite_eq_left (show k₁ < m from h1), dite_eq_left (show k₂ < m from h2),
      Option.some.injEq] at hb1 hb2
    have e := congrArg (fun q : Fin m × Nat => q.1.val) (hb1.trans hb2.symm)
    exact e

/-- **The broadcast pattern**: every item has one slot, which reads the entry `0` of the input; the entry `0` has
`m` backward slots (`m`: the number of items, an expression), the backward slot `k'` names the slot of the item
`k'`. -/
def AccessPattern.broadcast (S : Sig) (m : IntExpr S) : AccessPattern S where
  slots := 1
  fcount _ := .litInt 1
  fwd _ _ := .litInt 0
  bcount _ := m
  bwd _ k := k

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **The broadcast pattern computes the broadcast relation**, with the items and the source numbered by
themselves, in every context in which `mE` evaluates to the number of items. -/
theorem AccessPattern.Lemmas.broadcast_computes (mE : IntExpr S) (m : Nat) (c : Ctx R S)
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval c ρ = (m : Int)) :
    (AccessPattern.broadcast S mE).Computes (Rel.broadcast m) Fin.val Fin.val c where
  transposed := Rel.Lemmas.broadcast_transposed m
  fcount_le _ := Nat.le_refl _
  eval_fcount _ _ _ _ := rfl
  eval_fwd _ _ _ _ _ _ _ _ := rfl
  eval_bcount ρ _ _ _ := hm ρ
  eval_bwd ρ je ke j k' _ hk hlt := by
    show ke.eval c ρ = Rel.encSlot Fin.val 1 ((Rel.broadcast m).bwd j k')
    simp only [Rel.broadcast, dite_eq_left (show k' < m from hlt), Rel.encSlot, hk]
    simp

/-- **The broadcast pattern from the items of any index type** (numbered row-major) to the one entry of an
`R^[1]`. -/
theorem AccessPattern.Lemmas.broadcast_computes_toFin (mE : IntExpr S) (I : Type) {nI : Nat} [IndexType I nI]
    (c : Ctx R S) (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval c ρ = (nI : Int)) :
    (AccessPattern.broadcast S mE).Computes ((Rel.broadcast nI).onIndex I (Fin 1) rfl rfl)
      (fun i : I => (IndexType.toFin i).val) (fun j : Fin 1 => (IndexType.toFin j).val) c :=
  AccessPattern.Lemmas.Computes.onIndex (AccessPattern.Lemmas.broadcast_computes mE nI c hm) I (Fin 1) rfl rfl

/-! ### A tensor with `s` entries that every item reads -/

/-- **The relation of `s` sources that every item reads**: every one of the `m` items reads the source `k`
through its slot `k`; the source `j` is read by the item `k'` through its backward slot `k'`. -/
def Rel.broadcastN (m s : Nat) : Rel (Fin m) (Fin s) where
  fcount _ := s
  fwd _ k := if h : k < s then some ⟨k, h⟩ else none
  bcount _ := m
  bwd j k' := if h : k' < m then some (⟨k', h⟩, j.val) else none

/-- The relation of `s` sources that every item reads is a relation with its transpose. -/
theorem Rel.Lemmas.broadcastN_transposed (m s : Nat) : (Rel.broadcastN m s).Transposed where
  sound j k' i k hk' hb := by
    simp only [Rel.broadcastN, dite_eq_left (show k' < m from hk'), Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    exact ⟨j.isLt, by simp [Rel.broadcastN]⟩
  complete i k j hk hf := by
    have hk' : k < s := hk
    simp only [Rel.broadcastN, dite_eq_left hk', Option.some.injEq] at hf
    subst hf
    exact ⟨i.val, i.isLt, by simp [Rel.broadcastN]⟩
  inj j k₁ k₂ p h1 h2 hb1 hb2 := by
    simp only [Rel.broadcastN, dite_eq_left (show k₁ < m from h1), dite_eq_left (show k₂ < m from h2),
      Option.some.injEq] at hb1 hb2
    have e := congrArg (fun q : Fin m × Nat => q.1.val) (hb1.trans hb2.symm)
    exact e

/-- **The pattern of a tensor with `s` entries that every item reads**: every item has `s` slots, the slot `k`
reads the entry `k`; the entry `j` has `m` backward slots (`m`: the number of items, an expression), the backward
slot `k'` names the slot `j` of the item `k'`. -/
def AccessPattern.broadcastN (S : Sig) (s : Nat) (m : IntExpr S) : AccessPattern S where
  slots := s
  fcount _ := .litInt s
  fwd _ k := k
  bcount _ := m
  bwd j k := .ibin .add (.ibin .mul k (.litInt s)) j

/-- **The pattern of a tensor that every item reads computes its relation**, with the items and the entries
numbered by themselves, in every context in which `mE` evaluates to the number of items. -/
theorem AccessPattern.Lemmas.broadcastN_computes (s : Nat) (mE : IntExpr S) (m : Nat) (c : Ctx R S)
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval c ρ = (m : Int)) :
    (AccessPattern.broadcastN S s mE).Computes (Rel.broadcastN m s) Fin.val Fin.val c where
  transposed := Rel.Lemmas.broadcastN_transposed m s
  fcount_le _ := Nat.le_refl _
  eval_fcount _ _ _ _ := rfl
  eval_fwd ρ ie ke i k _ hk hlt := by
    show ke.eval c ρ = Rel.encSrc Fin.val ((Rel.broadcastN m s).fwd i k)
    simp only [Rel.broadcastN, dite_eq_left (show k < s from hlt), Rel.encSrc, hk]
  eval_bcount ρ _ _ _ := hm ρ
  eval_bwd ρ je ke j k' hj hk hlt := by
    show (Expr.ibin .add (.ibin .mul ke (.litInt s)) je).eval c ρ
      = Rel.encSlot Fin.val s ((Rel.broadcastN m s).bwd j k')
    simp only [Rel.broadcastN, dite_eq_left (show k' < m from hlt), Rel.encSlot, Expr.eval, IBin.eval, hj, hk]
    push_cast
    rfl

end NumLean.KernelLang
