/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternOffset

/-!
# One read through another: a neighbour that moves along both axes

A read whose index is found in two steps (the neighbour of the item in its row, and from there the neighbour
some rows away: a diagonal neighbour on a grid) is the composition of two patterns with one slot each. Forward
the second pattern is applied to what the first reads; backward the first to what the second names. Where
either step reads nothing, the composition reads nothing.

* `Rel.seq1 f₁ g₁ f₂ g₂`: **the relation of one slot that reads `f₂ (f₁ i)`**, with the backward map
  `g₁ (g₂ k)`. `Rel.Lemmas.seq1_transposed`: it is a relation with its transpose when `g₁` and `g₂` are the
  partial inverses of `f₁` and `f₂`.
* `AccessPattern.seq1 p q`: **its pattern**, and `AccessPattern.Lemmas.seq1_computes`: it computes the relation
  when `p` and `q`, with one slot each, compute theirs.
* `Rel.shiftGrid ny nx c₁ c₂`, `AccessPattern.shiftGrid`: **the neighbour `c₁` rows and `c₂` columns away on a
  grid**, nothing outside: the neighbour in the row (`AccessPattern.shiftSnd`), then the neighbour in the column
  (`AccessPattern.shiftFst`). `AccessPattern.Lemmas.shiftGrid_computes`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **The relation of one slot that reads through two partial maps**: the item `i` reads `f₂ (f₁ i)`, nothing
when either is nothing; the entry `k` is read by `g₁ (g₂ k)`. -/
def Rel.seq1 {I J K : Type} (f₁ : I → Option J) (g₁ : J → Option I) (f₂ : J → Option K) (g₂ : K → Option J) :
    Rel I K :=
  Rel.ofSlots 1 (fun _ i => (f₁ i).bind f₂) (fun _ k => (g₂ k).bind g₁)

/-- In a relation of one slot that is a relation with its transpose, the two maps are inverse to each other. -/
theorem Rel.Lemmas.ofSlots_one_iff {I J : Type} {f : I → Option J} {g : J → Option I}
    (h : (Rel.ofSlots 1 (fun _ => f) (fun _ => g)).Transposed) (i : I) (j : J) : f i = some j ↔ g j = some i := by
  constructor
  · intro hf
    obtain ⟨k', _, hb⟩ := h.complete i 0 j Nat.one_pos hf
    simp only [Rel.ofSlots, Option.map_eq_some_iff, Prod.mk.injEq] at hb
    obtain ⟨i', hg, rfl, _⟩ := hb
    exact hg
  · intro hg
    exact (h.sound j 0 i 0 Nat.one_pos (by simp only [Rel.ofSlots, hg, Option.map_some])).2

/-- The relation that reads through two partial maps is a relation with its transpose, when each map has its
partial inverse. -/
theorem Rel.Lemmas.seq1_transposed {I J K : Type} {f₁ : I → Option J} {g₁ : J → Option I} {f₂ : J → Option K}
    {g₂ : K → Option J} (h₁ : ∀ i j, f₁ i = some j ↔ g₁ j = some i) (h₂ : ∀ j k, f₂ j = some k ↔ g₂ k = some j) :
    (Rel.seq1 f₁ g₁ f₂ g₂).Transposed :=
  Rel.Lemmas.ofSlots_transposed _ _ _ fun _ _ i k => by
    simp only [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨j, hf₁, hf₂⟩
      exact ⟨j, (h₂ j k).mp hf₂, (h₁ i j).mp hf₁⟩
    · rintro ⟨j, hg₂, hg₁⟩
      exact ⟨j, (h₁ i j).mpr hg₁, (h₂ j k).mpr hg₂⟩

/-- **The pattern of one slot that reads through `p`, then through `q`** (each with one slot): the item `i`
reads what `q` reads at the entry that `p` reads at `i`, nothing (`-1`) when `p` reads nothing; backward the
same with `q` first. -/
def AccessPattern.seq1 (p q : AccessPattern S) : AccessPattern S where
  slots := 1
  fcount _ := .litInt 1
  fwd i _ :=
    .select (.icmp .lt (p.fwd i (.litInt 0)) (.litInt 0)) (.litInt (-1)) (q.fwd (p.fwd i (.litInt 0)) (.litInt 0))
  bcount _ := .litInt 1
  bwd k _ :=
    .select (.icmp .lt (q.bwd k (.litInt 0)) (.litInt 0)) (.litInt (-1)) (p.bwd (q.bwd k (.litInt 0)) (.litInt 0))

/-- **The pattern that reads through two patterns computes the relation that reads through their maps.** -/
theorem AccessPattern.Lemmas.seq1_computes {I J K : Type} {encI : I → Nat} {encJ : J → Nat} {encK : K → Nat}
    {p q : AccessPattern S} {c : Ctx R S} {f₁ : I → Option J} {g₁ : J → Option I} {f₂ : J → Option K}
    {g₂ : K → Option J}
    (hp : p.Computes (Rel.ofSlots 1 (fun _ => f₁) (fun _ => g₁)) encI encJ c)
    (hq : q.Computes (Rel.ofSlots 1 (fun _ => f₂) (fun _ => g₂)) encJ encK c)
    (hps : p.slots = 1) (hqs : q.slots = 1) :
    (p.seq1 q).Computes (Rel.seq1 f₁ g₁ f₂ g₂) encI encK c where
  transposed :=
    Rel.Lemmas.seq1_transposed (Rel.Lemmas.ofSlots_one_iff hp.transposed) (Rel.Lemmas.ofSlots_one_iff hq.transposed)
  fcount_le _ := Nat.le_refl 1
  eval_fcount _ _ _ _ := rfl
  eval_fwd ρ ie ke i k hi _ _ := by
    have h1 : (p.fwd ie (.litInt 0)).eval c ρ = Rel.encSrc encJ (f₁ i) :=
      hp.eval_fwd ρ ie (.litInt 0) i 0 hi rfl Nat.one_pos
    show (bif decide ((p.fwd ie (.litInt 0)).eval c ρ < (0 : Int)) then (-1 : Int)
        else (q.fwd (p.fwd ie (.litInt 0)) (.litInt 0)).eval c ρ) = Rel.encSrc encK ((f₁ i).bind f₂)
    cases hf : f₁ i with
    | none =>
      rw [hf] at h1
      rw [h1]
      rfl
    | some j =>
      rw [hf] at h1
      have h2 : (q.fwd (p.fwd ie (.litInt 0)) (.litInt 0)).eval c ρ = Rel.encSrc encK (f₂ j) :=
        hq.eval_fwd ρ (p.fwd ie (.litInt 0)) (.litInt 0) j 0 h1 rfl Nat.one_pos
      rw [h2, h1, show Rel.encSrc encJ (some j) = ((encJ j : Nat) : Int) from rfl,
        decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg (encJ j)))]
      rfl
  eval_bcount _ _ _ _ := rfl
  eval_bwd ρ je ke k k' hj _ hlt := by
    have hk : k' = 0 := by have : k' < 1 := hlt; omega
    subst hk
    have h1 : (q.bwd je (.litInt 0)).eval c ρ = Rel.encSlot encJ q.slots ((g₂ k).map fun j => (j, 0)) :=
      hq.eval_bwd ρ je (.litInt 0) k 0 hj rfl Nat.one_pos
    show (bif decide ((q.bwd je (.litInt 0)).eval c ρ < (0 : Int)) then (-1 : Int)
        else (p.bwd (q.bwd je (.litInt 0)) (.litInt 0)).eval c ρ)
      = Rel.encSlot encI 1 (((g₂ k).bind g₁).map fun i => (i, 0))
    cases hg : g₂ k with
    | none =>
      rw [hg] at h1
      rw [h1]
      rfl
    | some j =>
      rw [hg, hqs] at h1
      have h1' : (q.bwd je (.litInt 0)).eval c ρ = ((encJ j : Nat) : Int) :=
        h1.trans (congrArg Nat.cast (show encJ j * 1 + 0 = encJ j by omega))
      have h2 : (p.bwd (q.bwd je (.litInt 0)) (.litInt 0)).eval c ρ
          = Rel.encSlot encI p.slots ((g₁ j).map fun i => (i, 0)) :=
        hp.eval_bwd ρ (q.bwd je (.litInt 0)) (.litInt 0) j 0 h1' rfl Nat.one_pos
      rw [h2, h1', hps, decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg (encJ j)))]
      rfl

/-! ### A neighbour on a grid, along both axes -/

/-- **The relation of a read of the neighbour `c₁` rows and `c₂` columns away**, on a grid with `ny` rows of
`nx` points at their row-major positions: the neighbour in the row, then the point `c₁` rows from it; nothing
when the first leaves the row or the second the grid. -/
def Rel.shiftGrid (ny nx : Nat) (c₁ c₂ : Int) : Rel (Fin (ny * nx)) (Fin (ny * nx)) :=
  Rel.seq1 (Rel.rowShift ny nx c₂) (Rel.rowShift ny nx (-c₂)) (Rel.lineShift (ny * nx) (c₁ * (nx : Int)))
    (Rel.lineShift (ny * nx) (-(c₁ * (nx : Int))))

/-- **The pattern of a read of the neighbour `c₁` rows and `c₂` columns away** (`m`: the number of points of a
row, `nm`: the number of points, as expressions). -/
def AccessPattern.shiftGrid (S : Sig) (c₁ c₂ : Int) (m nm : IntExpr S) : AccessPattern S :=
  (AccessPattern.shiftSnd S c₂ m).seq1 (AccessPattern.shiftFst S c₁ m nm)

/-- **The pattern of a read of a neighbour along both axes computes its relation**, with the items and the
entries numbered by themselves, in every context in which `mE` evaluates to the number of points of a row and
`nmE` to the number of points. -/
theorem AccessPattern.Lemmas.shiftGrid_computes (c₁ c₂ : Int) (mE nmE : IntExpr S) (ny nx : Nat) (ctx : Ctx R S)
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval ctx ρ = (nx : Int))
    (hn : ∀ {Γ : List Ty} (ρ : Env R Γ), (nmE (Γ := Γ)).eval ctx ρ = ((ny * nx : Nat) : Int)) :
    (AccessPattern.shiftGrid S c₁ c₂ mE nmE).Computes (Rel.shiftGrid ny nx c₁ c₂) Fin.val Fin.val ctx :=
  AccessPattern.Lemmas.seq1_computes (AccessPattern.Lemmas.shiftSnd_computes c₂ mE ny nx ctx hm)
    (AccessPattern.Lemmas.shiftFst_computes c₁ mE nmE ny nx ctx hm hn) rfl rfl

/-- **The row-major position of the neighbour `c₁` rows and `c₂` columns from the point at the position `G`** of
a grid with `ny` rows of `nx` points, and `-1` when it is outside the row or the grid. -/
def Rel.gridPos (ny nx : Nat) (c₁ c₂ : Int) (G : Nat) : Int :=
  if (0 ≤ ((G % nx : Nat) : Int) + c₂ ∧ ((G % nx : Nat) : Int) + c₂ < (nx : Int)) ∧
      (0 ≤ (G : Int) + c₂ + c₁ * (nx : Int) ∧ (G : Int) + c₂ + c₁ * (nx : Int) < (ny : Int) * (nx : Int)) then
    (G : Int) + c₂ + c₁ * (nx : Int)
  else -1

/-- **The index that the pattern of a neighbour along both axes reads** at the item `G`: its position
(`Rel.gridPos`), where `mE` evaluates to the number of points of a row and `nmE` to the number of points. -/
theorem AccessPattern.Lemmas.eval_shiftGrid_fwd (c₁ c₂ : Int) (mE nmE : IntExpr S) (ctx : Ctx R S) {Γ : List Ty}
    (ρ : Env R Γ) (ie ke : Expr S Γ .int) (G ny nx : Nat) (hG : G < ny * nx) (hi : ie.eval ctx ρ = (G : Int))
    (hm : (mE (Γ := Γ)).eval ctx ρ = (nx : Int)) (hn : (nmE (Γ := Γ)).eval ctx ρ = ((ny * nx : Nat) : Int)) :
    ((AccessPattern.shiftGrid S c₁ c₂ mE nmE).fwd ie ke).eval ctx ρ = Rel.gridPos ny nx c₁ c₂ G := by
  have hnx : 0 < nx := Rel.Lemmas.pos_of_lt_mul hG
  have hr : ((G % nx : Nat) : Int) < (nx : Int) := Int.ofNat_lt.mpr (Nat.mod_lt G hnx)
  have hr0 : (0 : Int) ≤ ((G % nx : Nat) : Int) := Int.natCast_nonneg _
  have hdm : (G : Int) = (nx : Int) * ((G / nx : Nat) : Int) + ((G % nx : Nat) : Int) := by
    have := Nat.div_add_mod G nx
    rw [← Int.natCast_mul, ← Int.natCast_add, this]
  have hq : (nx : Int) * ((G / nx : Nat) : Int) + (nx : Int) ≤ (ny : Int) * (nx : Int) := by
    have h1 : G / nx < ny := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hG (Nat.mul_comm ny nx))
    have h2 : nx * (G / nx + 1) ≤ nx * ny := Nat.mul_le_mul_left nx h1
    rw [Nat.mul_succ, Nat.mul_comm nx ny] at h2
    have h3 := Int.ofNat_le.mpr h2
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at h3
    exact h3
  have hd0 : (0 : Int) ≤ (nx : Int) * ((G / nx : Nat) : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  rw [Int.natCast_mul] at hn
  unfold Rel.gridPos
  by_cases hc₂ : 0 ≤ c₂ <;> by_cases hc₁ : 0 ≤ c₁
  · have hcn : (0 : Int) ≤ c₁ * (nx : Int) := Int.mul_nonneg hc₁ (Int.natCast_nonneg _)
    simp only [AccessPattern.shiftGrid, AccessPattern.seq1, AccessPattern.shiftSnd, AccessPattern.shiftFst,
      AccessPattern.shiftBy, ite_eq_left hc₂, decide_eq_true hc₁, Bool.cond_true, Expr.eval, Cmp.evalInt, IBin.eval,
      hi, hm, hn, Rel.Lemmas.natCast_tmod, Bool.cond_decide]
    split_ifs <;> first | rfl | omega
  · have hcn : c₁ * (nx : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
    simp only [AccessPattern.shiftGrid, AccessPattern.seq1, AccessPattern.shiftSnd, AccessPattern.shiftFst,
      AccessPattern.shiftBy, ite_eq_left hc₂, decide_eq_false hc₁, Bool.cond_false, Expr.eval, Cmp.evalInt,
      IBin.eval, hi, hm, Rel.Lemmas.natCast_tmod, Bool.cond_decide]
    split_ifs <;> first | rfl | omega
  · have hcn : (0 : Int) ≤ c₁ * (nx : Int) := Int.mul_nonneg hc₁ (Int.natCast_nonneg _)
    simp only [AccessPattern.shiftGrid, AccessPattern.seq1, AccessPattern.shiftSnd, AccessPattern.shiftFst,
      AccessPattern.shiftBy, ite_eq_right hc₂, decide_eq_true hc₁, Bool.cond_true, Expr.eval, Cmp.evalInt, IBin.eval,
      hi, hm, hn, Rel.Lemmas.natCast_tmod, Bool.cond_decide]
    split_ifs <;> first | rfl | omega
  · have hcn : c₁ * (nx : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
    simp only [AccessPattern.shiftGrid, AccessPattern.seq1, AccessPattern.shiftSnd, AccessPattern.shiftFst,
      AccessPattern.shiftBy, ite_eq_right hc₂, decide_eq_false hc₁, Bool.cond_false, Expr.eval, Cmp.evalInt,
      IBin.eval, hi, hm, Rel.Lemmas.natCast_tmod, Bool.cond_decide]
    split_ifs <;> first | rfl | omega

end NumLean.KernelLang
