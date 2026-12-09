/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternBroadcast

/-!
# The axis patterns: a read along one axis of a launch with two axes

In a launch over the pairs `(i, j)` of an `n × m` grid (the item at the row-major position `i * m + j`), an
input read at the first coordinate (`x[i]`, or the entry `c` of its row `x[i, c]`) is read by the `m` items of
the row `i`, and an input read at the second coordinate (`y[j]`, `y[j, c]`) by the `n` items of the column `j`:
the outer product `x[i] * y[j]`, a matrix scaled by a vector along an axis `A[i, j] * v[j]`, a function of all
pairs of rows `f (P[i, ·]) (C[j, ·])`. The cotangent of such an input is a sum over the other axis.

* `Rel.axisFst n m s`, `Rel.axisSnd n m s`: the relations between the `n * m` items and the entries of a tensor
  with `n` (with `m`) rows of `s` entries; `Rel.Lemmas.axisFst_transposed`, `axisSnd_transposed`;
* `AccessPattern.axisFst S s m`, `AccessPattern.axisSnd S s nm m`: the patterns (`m`: the extent of the second
  axis, `nm`: the number of items, as expressions);
* `AccessPattern.Lemmas.axisFst_computes`, `axisSnd_computes`: they compute the relations, with the items and
  the entries numbered by themselves, in every context in which the expressions evaluate to the extents.

Launch B of such an input is one work item per entry, which adds the slots of its row (its column) of items in
their order: independent stores, a loop of `m` (of `n`) terms each.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

/-- `a * s + b < n * s` for `a < n` and `b < s`: the position of the entry `b` of the row `a`. -/
theorem Lemmas.mul_add_lt {a n b s : Nat} (ha : a < n) (hb : b < s) : a * s + b < n * s :=
  calc a * s + b < a * s + s := Nat.add_lt_add_left hb _
    _ = (a + 1) * s := (Nat.succ_mul _ _).symm
    _ ≤ n * s := Nat.mul_le_mul_right s ha

/-- The second factor of a product that bounds a number is positive. -/
theorem Lemmas.pos_of_lt_mul {g n m : Nat} (h : g < n * m) : 0 < m :=
  Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at h; exact absurd h (Nat.not_lt_zero _)

/-- The row of a position in a grid. -/
theorem Lemmas.div_lt_of_lt_mul' {g n m : Nat} (h : g < n * m) : g / m < n :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)

/-- **The relation of a read at the first coordinate**: the slot `k < s` of the item `(i, j)` reads the entry
`k` of the row `i`; the entry `c` of the row `i` is read by the items `(i, 0), …, (i, m - 1)`, through their slot
`c`. -/
def Rel.axisFst (n m s : Nat) : Rel (Fin (n * m)) (Fin (n * s)) where
  fcount _ := s
  fwd g k := if h : k < s then some ⟨g.val / m * s + k, Lemmas.mul_add_lt (Lemmas.div_lt_of_lt_mul' g.isLt) h⟩
    else none
  bcount _ := m
  bwd p k' := if h : k' < m then
      some (⟨p.val / s * m + k', Lemmas.mul_add_lt (Lemmas.div_lt_of_lt_mul' p.isLt) h⟩, p.val % s)
    else none

/-- **The relation of a read at the second coordinate**: the slot `k < s` of the item `(i, j)` reads the entry
`k` of the row `j`; the entry `c` of the row `j` is read by the items `(0, j), …, (n - 1, j)`, through their slot
`c`. -/
def Rel.axisSnd (n m s : Nat) : Rel (Fin (n * m)) (Fin (m * s)) where
  fcount _ := s
  fwd g k := if h : k < s then
      some ⟨g.val % m * s + k, Lemmas.mul_add_lt (Nat.mod_lt _ (Lemmas.pos_of_lt_mul g.isLt)) h⟩
    else none
  bcount _ := n
  bwd p k' := if h : k' < n then
      some (⟨k' * m + p.val / s, Lemmas.mul_add_lt h (Lemmas.div_lt_of_lt_mul' p.isLt)⟩, p.val % s)
    else none

/-- The relation of a read at the first coordinate is a relation with its transpose. -/
theorem Rel.Lemmas.axisFst_transposed (n m s : Nat) : (Rel.axisFst n m s).Transposed where
  sound p k' g k hk' hb := by
    have hk' : k' < m := hk'
    have hs : 0 < s := NumLean.KernelLang.Lemmas.pos_of_lt_mul p.isLt
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hk'
    simp only [Rel.axisFst, dite_eq_left (show k' < m from hk'), Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨Nat.mod_lt _ hs, ?_⟩
    simp only [Rel.axisFst, dite_eq_left (Nat.mod_lt p.val hs), Option.some.injEq]
    apply Fin.ext
    show (p.val / s * m + k') / m * s + p.val % s = p.val
    rw [Nat.mul_comm (p.val / s) m, Nat.mul_add_div hm, Nat.div_eq_of_lt hk', Nat.add_zero]
    exact Nat.div_add_mod' _ _
  complete g k p hk hf := by
    have hk : k < s := hk
    have hm : 0 < m := NumLean.KernelLang.Lemmas.pos_of_lt_mul g.isLt
    simp only [Rel.axisFst, dite_eq_left (show k < s from hk), Option.some.injEq] at hf
    subst hf
    refine ⟨g.val % m, Nat.mod_lt _ hm, ?_⟩
    have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
    simp only [Rel.axisFst, dite_eq_left (Nat.mod_lt g.val hm), Option.some.injEq, Prod.mk.injEq]
    refine ⟨Fin.ext ?_, ?_⟩
    · show (g.val / m * s + k) / s * m + g.val % m = g.val
      rw [Nat.mul_comm (g.val / m) s, Nat.mul_add_div hs, Nat.div_eq_of_lt hk, Nat.add_zero]
      exact Nat.div_add_mod' _ _
    · show (g.val / m * s + k) % s = k
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  inj p k₁ k₂ q h1 h2 hb1 hb2 := by
    simp only [Rel.axisFst, dite_eq_left (show k₁ < m from h1), dite_eq_left (show k₂ < m from h2),
      Option.some.injEq] at hb1 hb2
    have e := congrArg (fun q : Fin (n * m) × Nat => q.1.val) (hb1.trans hb2.symm)
    exact Nat.add_left_cancel e

/-- The relation of a read at the second coordinate is a relation with its transpose. -/
theorem Rel.Lemmas.axisSnd_transposed (n m s : Nat) : (Rel.axisSnd n m s).Transposed where
  sound p k' g k hk' hb := by
    have hs : 0 < s := NumLean.KernelLang.Lemmas.pos_of_lt_mul p.isLt
    have hpm : p.val / s < m := NumLean.KernelLang.Lemmas.div_lt_of_lt_mul' p.isLt
    simp only [Rel.axisSnd, dite_eq_left (show k' < n from hk'), Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨Nat.mod_lt _ hs, ?_⟩
    simp only [Rel.axisSnd, dite_eq_left (Nat.mod_lt p.val hs), Option.some.injEq]
    apply Fin.ext
    show (k' * m + p.val / s) % m * s + p.val % s = p.val
    rw [Nat.mul_comm k' m, Nat.mul_add_mod, Nat.mod_eq_of_lt hpm]
    exact Nat.div_add_mod' _ _
  complete g k p hk hf := by
    have hk : k < s := hk
    have hm : 0 < m := NumLean.KernelLang.Lemmas.pos_of_lt_mul g.isLt
    have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
    simp only [Rel.axisSnd, dite_eq_left (show k < s from hk), Option.some.injEq] at hf
    subst hf
    have hgn : g.val / m < n := NumLean.KernelLang.Lemmas.div_lt_of_lt_mul' g.isLt
    refine ⟨g.val / m, hgn, ?_⟩
    simp only [Rel.axisSnd, dite_eq_left hgn, Option.some.injEq, Prod.mk.injEq]
    refine ⟨Fin.ext ?_, ?_⟩
    · show g.val / m * m + (g.val % m * s + k) / s = g.val
      rw [Nat.mul_comm (g.val % m) s, Nat.mul_add_div hs, Nat.div_eq_of_lt hk, Nat.add_zero]
      exact Nat.div_add_mod' _ _
    · show (g.val % m * s + k) % s = k
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  inj p k₁ k₂ q h1 h2 hb1 hb2 := by
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (NumLean.KernelLang.Lemmas.div_lt_of_lt_mul' p.isLt)
    simp only [Rel.axisSnd, dite_eq_left (show k₁ < n from h1), dite_eq_left (show k₂ < n from h2),
      Option.some.injEq] at hb1 hb2
    have e : k₁ * m + p.val / s = k₂ * m + p.val / s :=
      congrArg (fun q : Fin (n * m) × Nat => q.1.val) (hb1.trans hb2.symm)
    exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel e)

/-- **The pattern of a read at the first coordinate**: the slot `k` of the item `i` reads the entry
`(i / m) * s + k`; the entry `j` has `m` backward slots, the backward slot `k'` names the slot `j % s` of the item
`(j / s) * m + k'` (`m`: the extent of the second axis, an expression). -/
def AccessPattern.axisFst (S : Sig) (s : Nat) (m : IntExpr S) : AccessPattern S where
  slots := s
  fcount _ := .litInt (s : Int)
  fwd i k := .ibin .add (.ibin .mul (.ibin .div i m) (.litInt (s : Int))) k
  bcount _ := m
  bwd j k' := .ibin .add
    (.ibin .mul (.ibin .add (.ibin .mul (.ibin .div j (.litInt (s : Int))) m) k') (.litInt (s : Int)))
    (.ibin .mod j (.litInt (s : Int)))

/-- **The pattern of a read at the second coordinate**: the slot `k` of the item `i` reads the entry
`(i % m) * s + k`; the entry `j` has `nm / m` backward slots, the backward slot `k'` names the slot `j % s` of
the item `k' * m + j / s` (`nm`: the number of items, `m`: the extent of the second axis, expressions). -/
def AccessPattern.axisSnd (S : Sig) (s : Nat) (nm m : IntExpr S) : AccessPattern S where
  slots := s
  fcount _ := .litInt (s : Int)
  fwd i k := .ibin .add (.ibin .mul (.ibin .mod i m) (.litInt (s : Int))) k
  bcount _ := .ibin .div nm m
  bwd j k' := .ibin .add
    (.ibin .mul (.ibin .add (.ibin .mul k' m) (.ibin .div j (.litInt (s : Int)))) (.litInt (s : Int)))
    (.ibin .mod j (.litInt (s : Int)))

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- The quotient of two natural numbers, as the kernel language divides integers. -/
theorem Lemmas.natCast_tdiv (a b : Nat) : (a : Int).tdiv (b : Int) = ((a / b : Nat) : Int) := by
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg a)]
  exact (Int.natCast_ediv a b).symm

/-- The remainder of two natural numbers, as the kernel language takes it. -/
theorem Lemmas.natCast_tmod (a b : Nat) : (a : Int).tmod (b : Int) = ((a % b : Nat) : Int) := by
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg a)]
  exact (Int.natCast_emod a b).symm

/-- **The pattern of a read at the first coordinate computes its relation**, with the items and the entries
numbered by themselves, in every context in which `mE` evaluates to the extent of the second axis. -/
theorem AccessPattern.Lemmas.axisFst_computes (s : Nat) (mE : IntExpr S) (n m : Nat) (c : Ctx R S)
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval c ρ = (m : Int)) :
    (AccessPattern.axisFst S s mE).Computes (Rel.axisFst n m s) Fin.val Fin.val c where
  transposed := Rel.Lemmas.axisFst_transposed n m s
  fcount_le _ := Nat.le_refl _
  eval_fcount _ _ _ _ := rfl
  eval_fwd ρ ie ke g k hi hk hlt := by
    show ((ie.eval c ρ).tdiv (mE.eval c ρ)) * (s : Int) + ke.eval c ρ = Rel.encSrc Fin.val ((Rel.axisFst n m s).fwd g k)
    simp only [Rel.axisFst, dite_eq_left (show k < s from hlt), Rel.encSrc, hi, hk, hm ρ,
      NumLean.KernelLang.Lemmas.natCast_tdiv]
    push_cast
    rfl
  eval_bcount ρ _ _ _ := hm ρ
  eval_bwd ρ je ke p k' hj hk hlt := by
    show (((je.eval c ρ).tdiv (s : Int)) * mE.eval c ρ + ke.eval c ρ) * (s : Int) + (je.eval c ρ).tmod (s : Int)
      = Rel.encSlot Fin.val s ((Rel.axisFst n m s).bwd p k')
    simp only [Rel.axisFst, dite_eq_left (show k' < m from hlt), Rel.encSlot, hj, hk, hm ρ,
      NumLean.KernelLang.Lemmas.natCast_tdiv, NumLean.KernelLang.Lemmas.natCast_tmod]
    push_cast
    rfl

/-- **The pattern of a read at the second coordinate computes its relation**, with the items and the entries
numbered by themselves, in every context in which `nmE` evaluates to the number of items and `mE` to the extent
of the second axis. -/
theorem AccessPattern.Lemmas.axisSnd_computes (s : Nat) (nmE mE : IntExpr S) (n m : Nat)
    (c : Ctx R S) (hnm : ∀ {Γ : List Ty} (ρ : Env R Γ), (nmE (Γ := Γ)).eval c ρ = ((n * m : Nat) : Int))
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval c ρ = (m : Int)) :
    (AccessPattern.axisSnd S s nmE mE).Computes (Rel.axisSnd n m s) Fin.val Fin.val c where
  transposed := Rel.Lemmas.axisSnd_transposed n m s
  fcount_le _ := Nat.le_refl _
  eval_fcount _ _ _ _ := rfl
  eval_fwd ρ ie ke g k hi hk hlt := by
    show ((ie.eval c ρ).tmod (mE.eval c ρ)) * (s : Int) + ke.eval c ρ = Rel.encSrc Fin.val ((Rel.axisSnd n m s).fwd g k)
    simp only [Rel.axisSnd, dite_eq_left (show k < s from hlt), Rel.encSrc, hi, hk, hm ρ,
      NumLean.KernelLang.Lemmas.natCast_tmod]
    push_cast
    rfl
  eval_bcount ρ _ p _ := by
    -- an entry exists, so the second axis is not empty
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => by
      have h : p.val < m * s := p.isLt
      generalize p.val = pv at h
      rw [e, Nat.zero_mul] at h
      exact absurd h (Nat.not_lt_zero _)
    show (nmE.eval c ρ).tdiv (mE.eval c ρ) = ((n : Nat) : Int)
    rw [hnm ρ, hm ρ, NumLean.KernelLang.Lemmas.natCast_tdiv, Nat.mul_div_cancel _ hm0]
  eval_bwd ρ je ke p k' hj hk hlt := by
    show (ke.eval c ρ * mE.eval c ρ + (je.eval c ρ).tdiv (s : Int)) * (s : Int) + (je.eval c ρ).tmod (s : Int)
      = Rel.encSlot Fin.val s ((Rel.axisSnd n m s).bwd p k')
    simp only [Rel.axisSnd, dite_eq_left (show k' < n from hlt), Rel.encSlot, hj, hk, hm ρ,
      NumLean.KernelLang.Lemmas.natCast_tdiv, NumLean.KernelLang.Lemmas.natCast_tmod]
    push_cast
    rfl

end NumLean.KernelLang
