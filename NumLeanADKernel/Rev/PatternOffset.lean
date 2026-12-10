/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternBroadcast

/-!
# The offset pattern: a read at a fixed distance from the work item

The item `i` of a launch over `n` items reads the entry `i + c` of a tensor with `m ≥ n + c` entries: the
difference `x[i + 1] - x[i]` of a vector with one entry more than there are items, a convolution over the
positions where the whole window is inside the data. No read is out of range, so the kernel has no branch for a
boundary, and the entry `j` is read by the one item `j - c`, when there is one.

* `Rel.offset n m c h`: the relation between the `n` items and the `m` entries;
  `Rel.Lemmas.offset_transposed`;
* `AccessPattern.offset S c nm`: the pattern (`nm`: the number of items, as an expression);
* `AccessPattern.Lemmas.offset_computes`: it computes the relation, with the items and the entries numbered by
  themselves, in every context in which the expression evaluates to the number of items.

Launch B of such an input is one work item per entry, which copies the slot of its item or writes zero.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

/-- **The relation of a read at the offset `c`**: the one slot of the item `i` reads the entry `i + c`; the
entry `j` is read by the item `j - c` when `c ≤ j < n + c`, and by no item otherwise. -/
def Rel.offset (n m c : Nat) (h : n + c ≤ m) : Rel (Fin n) (Fin m) where
  fcount _ := 1
  fwd i k := if k < 1 then some ⟨i.val + c, Nat.lt_of_lt_of_le (Nat.add_lt_add_right i.isLt c) h⟩ else none
  bcount j := if c ≤ j.val ∧ j.val < n + c then 1 else 0
  bwd j k' := if hj : c ≤ j.val ∧ j.val < n + c then
      (if k' < 1 then some (⟨j.val - c, Nat.sub_lt_left_of_lt_add hj.1 (Nat.add_comm n c ▸ hj.2)⟩, 0) else none)
    else none

/-- The relation of a read at an offset is a relation with its transpose. -/
theorem Rel.Lemmas.offset_transposed (n m c : Nat) (h : n + c ≤ m) : (Rel.offset n m c h).Transposed where
  sound p k' g k hk' hb := by
    by_cases hp : c ≤ p.val ∧ p.val < n + c
    · have hk0 : k' < 1 := by simpa [Rel.offset, hp] using hk'
      simp only [Rel.offset, dite_eq_left hp, ite_eq_left hk0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨Nat.one_pos, ?_⟩
      simp only [Rel.offset, ite_eq_left Nat.one_pos, Option.some.injEq]
      exact Fin.ext (Nat.sub_add_cancel hp.1)
    · simp [Rel.offset, hp] at hk'
  complete g k p hk hf := by
    have hk : k < 1 := hk
    simp only [Rel.offset, ite_eq_left hk, Option.some.injEq] at hf
    subst hf
    have hp : c ≤ g.val + c ∧ g.val + c < n + c := ⟨Nat.le_add_left _ _, Nat.add_lt_add_right g.isLt c⟩
    refine ⟨0, by simp [Rel.offset, hp], ?_⟩
    simp only [Rel.offset, dite_eq_left hp, ite_eq_left Nat.one_pos, Option.some.injEq, Prod.mk.injEq]
    exact ⟨Fin.ext (show g.val + c - c = g.val by omega), by omega⟩
  inj p k₁ k₂ q h1 h2 _ _ := by
    by_cases hp : c ≤ p.val ∧ p.val < n + c
    · have e1 : k₁ < 1 := by simpa [Rel.offset, hp] using h1
      have e2 : k₂ < 1 := by simpa [Rel.offset, hp] using h2
      omega
    · simp [Rel.offset, hp] at h1

/-- **The pattern of a read at the offset `c`**: the one slot of the item `i` reads the entry `i + c`; the entry
`j` has one backward slot when `c ≤ j < nm + c`, which names the slot of the item `j - c` (`nm`: the number of
items, an expression). -/
def AccessPattern.offset (S : Sig) (c : Nat) (nm : IntExpr S) : AccessPattern S where
  slots := 1
  fcount _ := .litInt 1
  fwd i _ := .ibin .add i (.litInt (c : Int))
  bcount j := .select (.and (.icmp .le (.litInt (c : Int)) j) (.icmp .lt j (.ibin .add nm (.litInt (c : Int)))))
    (.litInt 1) (.litInt 0)
  bwd j _ := .ibin .sub j (.litInt (c : Int))

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **The offset pattern computes its relation**, with the items and the entries numbered by themselves, in
every context in which `nmE` evaluates to the number of items. -/
theorem AccessPattern.Lemmas.offset_computes (c : Nat) (nmE : IntExpr S) (n m : Nat) (h : n + c ≤ m)
    (ctx : Ctx R S) (hn : ∀ {Γ : List Ty} (ρ : Env R Γ), (nmE (Γ := Γ)).eval ctx ρ = (n : Int)) :
    (AccessPattern.offset S c nmE).Computes (Rel.offset n m c h) Fin.val Fin.val ctx where
  transposed := Rel.Lemmas.offset_transposed n m c h
  fcount_le _ := Nat.le_refl _
  eval_fcount _ _ _ _ := rfl
  eval_fwd ρ ie ke g k hi _ hlt := by
    have hk : k < 1 := hlt
    show ie.eval ctx ρ + (c : Int) = Rel.encSrc Fin.val ((Rel.offset n m c h).fwd g k)
    simp only [Rel.offset, ite_eq_left hk, Rel.encSrc, hi]
    push_cast
    rfl
  eval_bcount ρ je p hj := by
    show (bif (Cmp.evalInt .le (c : Int) (je.eval ctx ρ) && Cmp.evalInt .lt (je.eval ctx ρ) (nmE.eval ctx ρ + (c : Int)))
      then (1 : Int) else 0) = (((Rel.offset n m c h).bcount p : Nat) : Int)
    rw [hj, hn ρ]
    by_cases hp : c ≤ p.val ∧ p.val < n + c
    · have h1 : decide ((c : Int) ≤ (p.val : Int)) = true := by rw [decide_eq_true_eq]; omega
      have h2 : decide ((p.val : Int) < (n : Int) + (c : Int)) = true := by rw [decide_eq_true_eq]; omega
      simp only [Cmp.evalInt, h1, h2, Bool.and_self, Bool.cond_true, Rel.offset, ite_eq_left hp]
      rfl
    · have h12 : (decide ((c : Int) ≤ (p.val : Int)) && decide ((p.val : Int) < (n : Int) + (c : Int))) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        omega
      simp only [Cmp.evalInt, h12, Bool.cond_false, Rel.offset, ite_eq_right hp]
      rfl
  eval_bwd ρ je ke p k' hj _ hlt := by
    by_cases hp : c ≤ p.val ∧ p.val < n + c
    · have hk : k' < 1 := by simpa [Rel.offset, hp] using hlt
      show je.eval ctx ρ - (c : Int) = Rel.encSlot Fin.val 1 ((Rel.offset n m c h).bwd p k')
      simp only [Rel.offset, dite_eq_left hp, ite_eq_left hk, Rel.encSlot, hj]
      rw [Nat.mul_one, Nat.add_zero, Nat.cast_sub hp.1]
    · simp [Rel.offset, hp] at hlt

end NumLean.KernelLang
