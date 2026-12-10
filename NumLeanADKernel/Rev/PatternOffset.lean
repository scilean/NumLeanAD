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

In a tensor with the entries of the launch, a read at a distance can be outside, and is zero there (the
neighbours `x[i + 1]` and `x[i - 1]` of a stencil under a guard):

* `Rel.shift1 n c`: the relation of the read at the distance `c`, of either sign, nothing when it is outside;
  `Rel.Lemmas.shift1_transposed`;
* `AccessPattern.shiftBy S up d nm`, `AccessPattern.Lemmas.shiftBy_computes`: its pattern, with the distance
  an expression `d` that goes the way `up` says; it checks the bound that the direction leaves open, with no
  division (the grid shift `AccessPattern.shiftN` of NumLean with one axis is the same relation, computed from
  the row-major position);
* `AccessPattern.shift1 S c nm`, `AccessPattern.Lemmas.shift1_computes`: the pattern at a literal distance.

On a grid with `ny` rows of `nx` points at their row-major positions (a launch with two axes), a neighbour along
an axis:

* `AccessPattern.shiftFst S c m nm`, `AccessPattern.Lemmas.shiftFst_computes`: the neighbour `c` rows away is
  the read at the distance `c * nx` on the line of the positions (`Rel.shift1 (ny * nx) (c * nx)`);
* `Rel.shiftSnd ny nx c`, `Rel.Lemmas.shiftSnd_transposed`: the neighbour at the distance `c` in the row, nothing
  when the column leaves the row (`Rel.rowShift`);
* `AccessPattern.shiftSnd S c m`, `AccessPattern.Lemmas.shiftSnd_computes`: its pattern, which checks the bound
  of the column `i mod nx` that the sign of `c` leaves open.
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

/-! ### A read at a distance in a tensor with the entries of the launch -/

/-- The point at the distance `c` from the point `i` of a line of `n` points, nothing when it is outside. -/
def Rel.lineShift (n : Nat) (c : Int) (i : Fin n) : Option (Fin n) :=
  if h : 0 ≤ (i.val : Int) + c ∧ (i.val : Int) + c < (n : Int) then
    some ⟨((i.val : Int) + c).toNat, by omega⟩
  else none

/-- The point at a distance exists exactly when the sum is its position. -/
theorem Rel.Lemmas.lineShift_eq_some_iff (n : Nat) (c : Int) (i j : Fin n) :
    Rel.lineShift n c i = some j ↔ (j.val : Int) = (i.val : Int) + c := by
  unfold Rel.lineShift
  split
  · rename_i h
    rw [Option.some.injEq, Fin.ext_iff]
    show ((i.val : Int) + c).toNat = j.val ↔ _
    omega
  · rename_i h
    refine ⟨fun e => (nomatch e), fun e => absurd ?_ h⟩
    have := j.isLt
    omega

/-- **The relation of a read at the distance `c`, in a tensor with the entries of the launch**: the one slot of
the item `i` reads the entry `i + c`, nothing when that is outside (`c` of either sign: the neighbours of a
stencil whose boundary reads are zero); the entry `j` is read by the item `j - c`. -/
def Rel.shift1 (n : Nat) (c : Int) : Rel (Fin n) (Fin n) :=
  Rel.ofSlots 1 (fun _ => Rel.lineShift n c) (fun _ => Rel.lineShift n (-c))

/-- The relation of a read at a distance is a relation with its transpose. -/
theorem Rel.Lemmas.shift1_transposed (n : Nat) (c : Int) : (Rel.shift1 n c).Transposed :=
  Rel.Lemmas.ofSlots_transposed _ _ _ fun _ _ i j => by
    rw [Rel.Lemmas.lineShift_eq_some_iff, Rel.Lemmas.lineShift_eq_some_iff]
    omega

/-- **The pattern of a read at a distance that is an expression**, in a tensor with the entries of the launch
(`nm`: their number): the one slot of the item `i` reads `i + d`, or nothing (`-1`) when that is outside; the one
backward slot of the entry `j` names the slot of the item `j - d`, or nothing. `up` says which way the distance
goes (`true`: `0 ≤ d`); of the two bounds, the one that this leaves open is checked. -/
def AccessPattern.shiftBy (S : Sig) (up : Bool) (d nm : IntExpr S) : AccessPattern S where
  slots := 1
  fcount _ := .litInt 1
  fwd i _ :=
    bif up then .select (.icmp .lt (.ibin .add i d) nm) (.ibin .add i d) (.litInt (-1))
    else .select (.icmp .le (.litInt 0) (.ibin .add i d)) (.ibin .add i d) (.litInt (-1))
  bcount _ := .litInt 1
  bwd j _ :=
    bif up then .select (.icmp .le (.litInt 0) (.ibin .sub j d)) (.ibin .sub j d) (.litInt (-1))
    else .select (.icmp .lt (.ibin .sub j d) nm) (.ibin .sub j d) (.litInt (-1))

/-- **The pattern of a read at the distance `c`, in a tensor with the entries of the launch** (`nm`: their
number, an expression): `shiftBy` at the literal `c`. -/
def AccessPattern.shift1 (S : Sig) (c : Int) (nm : IntExpr S) : AccessPattern S :=
  .shiftBy S (decide (0 ≤ c)) (fun {_} => .litInt c) nm

/-- **The pattern of a read at a distance computes its relation**, with the items and the entries numbered by
themselves, in every context in which `nmE` evaluates to the number of items and `dE` to the distance `D`, which
goes the way `up` says. -/
theorem AccessPattern.Lemmas.shiftBy_computes (up : Bool) (dE nmE : IntExpr S) (n : Nat) (D : Int) (ctx : Ctx R S)
    (hn : ∀ {Γ : List Ty} (ρ : Env R Γ), (nmE (Γ := Γ)).eval ctx ρ = (n : Int))
    (hd : ∀ {Γ : List Ty} (ρ : Env R Γ), (dE (Γ := Γ)).eval ctx ρ = D)
    (hup : up = true → 0 ≤ D) (hdn : up = false → D ≤ 0) :
    (AccessPattern.shiftBy S up dE nmE).Computes (Rel.shift1 n D) Fin.val Fin.val ctx where
  transposed := Rel.Lemmas.shift1_transposed n D
  fcount_le _ := Nat.le_refl _
  eval_fcount _ _ _ _ := rfl
  eval_fwd ρ ie ke g k hi _ _ := by
    have hg := g.isLt
    show (AccessPattern.fwd (AccessPattern.shiftBy S up dE nmE) ie ke).eval ctx ρ
      = Rel.encSrc Fin.val (Rel.lineShift n D g)
    cases up with
    | true =>
      have hD := hup rfl
      simp only [AccessPattern.shiftBy, Bool.cond_true, Expr.eval, Cmp.evalInt, IBin.eval, hi, hn ρ, hd ρ]
      by_cases h : (g.val : Int) + D < (n : Int)
      · rw [decide_eq_true h, Bool.cond_true, Rel.lineShift, dite_eq_left ⟨by omega, h⟩]
        exact (Int.toNat_of_nonneg (by omega)).symm
      · rw [decide_eq_false h, Bool.cond_false, Rel.lineShift, dite_eq_right (fun h' => h h'.2)]
        rfl
    | false =>
      have hD := hdn rfl
      simp only [AccessPattern.shiftBy, Bool.cond_false, Expr.eval, Cmp.evalInt, IBin.eval, hi, hd ρ]
      by_cases h : (0 : Int) ≤ (g.val : Int) + D
      · rw [decide_eq_true h, Bool.cond_true, Rel.lineShift, dite_eq_left ⟨h, by omega⟩]
        exact (Int.toNat_of_nonneg h).symm
      · rw [decide_eq_false h, Bool.cond_false, Rel.lineShift, dite_eq_right (fun h' => h h'.1)]
        rfl
  eval_bcount _ _ _ _ := rfl
  eval_bwd ρ je ke p k' hj _ hlt := by
    have hp := p.isLt
    have hk : k' = 0 := by have : k' < 1 := hlt; omega
    subst hk
    show (AccessPattern.bwd (AccessPattern.shiftBy S up dE nmE) je ke).eval ctx ρ
      = Rel.encSlot Fin.val 1 ((Rel.lineShift n (-D) p).map fun i => (i, 0))
    cases up with
    | true =>
      have hD := hup rfl
      simp only [AccessPattern.shiftBy, Bool.cond_true, Expr.eval, Cmp.evalInt, IBin.eval, hj, hd ρ]
      by_cases h : (0 : Int) ≤ (p.val : Int) - D
      · rw [decide_eq_true h, Bool.cond_true, Rel.lineShift, dite_eq_left ⟨by omega, by omega⟩]
        show _ = (((((p.val : Int) + -D).toNat * 1 + 0 : Nat)) : Int)
        omega
      · rw [decide_eq_false h, Bool.cond_false, Rel.lineShift, dite_eq_right (fun h' => h (by omega))]
        rfl
    | false =>
      have hD := hdn rfl
      simp only [AccessPattern.shiftBy, Bool.cond_false, Expr.eval, Cmp.evalInt, IBin.eval, hj, hn ρ, hd ρ]
      by_cases h : (p.val : Int) - D < (n : Int)
      · rw [decide_eq_true h, Bool.cond_true, Rel.lineShift, dite_eq_left ⟨by omega, by omega⟩]
        show _ = (((((p.val : Int) + -D).toNat * 1 + 0 : Nat)) : Int)
        omega
      · rw [decide_eq_false h, Bool.cond_false, Rel.lineShift, dite_eq_right (fun h' => h (by omega))]
        rfl

/-- **The pattern of a read at a literal distance computes its relation**, with the items and the entries
numbered by themselves, in every context in which `nmE` evaluates to the number of items. -/
theorem AccessPattern.Lemmas.shift1_computes (c : Int) (nmE : IntExpr S) (n : Nat) (ctx : Ctx R S)
    (hn : ∀ {Γ : List Ty} (ρ : Env R Γ), (nmE (Γ := Γ)).eval ctx ρ = (n : Int)) :
    (AccessPattern.shift1 S c nmE).Computes (Rel.shift1 n c) Fin.val Fin.val ctx :=
  AccessPattern.Lemmas.shiftBy_computes _ _ nmE n c ctx hn (fun _ => rfl) (fun h => of_decide_eq_true h)
    (fun h => by have := of_decide_eq_false h; omega)

/-! ### A neighbour in another row, on a grid -/

/-- **The pattern of a read of the neighbour at the distance `c` rows, on a grid at its row-major positions**
(`m`: the number of points of a row, `nm`: the number of points, expressions): the read at the distance `c * m`,
nothing outside the grid. -/
def AccessPattern.shiftFst (S : Sig) (c : Int) (m nm : IntExpr S) : AccessPattern S :=
  .shiftBy S (decide (0 ≤ c)) (fun {_} => .ibin .mul (.litInt c) m) nm

/-- **The pattern of a read of the neighbour at a distance in rows computes the relation of the read at the
distance in points**, on a grid with `ny` rows of `nx` points, in every context in which `mE` evaluates to the
number of points of a row and `nmE` to the number of points. -/
theorem AccessPattern.Lemmas.shiftFst_computes (c : Int) (mE nmE : IntExpr S) (ny nx : Nat) (ctx : Ctx R S)
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval ctx ρ = (nx : Int))
    (hn : ∀ {Γ : List Ty} (ρ : Env R Γ), (nmE (Γ := Γ)).eval ctx ρ = ((ny * nx : Nat) : Int)) :
    (AccessPattern.shiftFst S c mE nmE).Computes (Rel.shift1 (ny * nx) (c * (nx : Int))) Fin.val Fin.val ctx :=
  AccessPattern.Lemmas.shiftBy_computes _ _ nmE (ny * nx) (c * (nx : Int)) ctx hn
    (fun ρ => congrArg (c * ·) (hm ρ))
    (fun h => Int.mul_nonneg (of_decide_eq_true h) (Int.natCast_nonneg _))
    (fun h => Int.mul_nonpos_of_nonpos_of_nonneg (by have := of_decide_eq_false h; omega) (Int.natCast_nonneg _))

/-! ### A neighbour in the row of the item, on a grid -/

/-- A grid with a point has a point in every row. -/
theorem Rel.Lemmas.pos_of_lt_mul {a ny nx : Nat} (h : a < ny * nx) : 0 < nx :=
  Nat.pos_of_ne_zero fun h0 => by
    subst h0
    omega

/-- The point at the distance `c` in the row of the point at the row-major position `i` of a grid with `ny` rows
of `nx` points, nothing when it is outside the row. -/
def Rel.rowShift (ny nx : Nat) (c : Int) (i : Fin (ny * nx)) : Option (Fin (ny * nx)) :=
  if h : 0 ≤ ((i.val % nx : Nat) : Int) + c ∧ ((i.val % nx : Nat) : Int) + c < (nx : Int) then
    some ⟨((i.val : Int) + c).toNat, by
      have hi := i.isLt
      have hdm := Nat.div_add_mod i.val nx
      have hq : i.val / nx < ny := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hi (Nat.mul_comm ny nx))
      have h1 : nx * (i.val / nx + 1) ≤ nx * ny := Nat.mul_le_mul_left nx hq
      rw [Nat.mul_succ] at h1
      have h2 := Nat.mul_comm ny nx
      omega⟩
  else none

/-- The point at a distance in the row exists exactly when the sum is its position and stays in the row. -/
theorem Rel.Lemmas.rowShift_eq_some_iff (ny nx : Nat) (c : Int) (i j : Fin (ny * nx)) :
    Rel.rowShift ny nx c i = some j ↔
      (j.val : Int) = (i.val : Int) + c ∧
        0 ≤ ((i.val % nx : Nat) : Int) + c ∧ ((i.val % nx : Nat) : Int) + c < (nx : Int) := by
  unfold Rel.rowShift
  split
  · rename_i h
    rw [Option.some.injEq, Fin.ext_iff]
    show ((i.val : Int) + c).toNat = j.val ↔ _
    have := Nat.mod_le i.val nx
    omega
  · rename_i h
    exact ⟨fun e => (nomatch e), fun e => absurd e.2 h⟩

/-- The point at a distance in the row has the column of the item moved by the distance. -/
theorem Rel.Lemmas.rowShift_mod (nx : Nat) (c : Int) (i j : Nat) (hj : (j : Int) = (i : Int) + c)
    (h0 : 0 ≤ ((i % nx : Nat) : Int) + c) (h1 : ((i % nx : Nat) : Int) + c < (nx : Int)) :
    ((j % nx : Nat) : Int) = ((i % nx : Nat) : Int) + c := by
  have hdm := Nat.div_add_mod i nx
  have hj' : j = nx * (i / nx) + (((i % nx : Nat) : Int) + c).toNat := by omega
  have hlt : (((i % nx : Nat) : Int) + c).toNat < nx := by omega
  rw [hj', Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  omega

/-- **The relation of a read of a neighbour in the row of the item**, on a grid with `ny` rows of `nx` points at
their row-major positions: the one slot of the item `i` reads `i + c`, nothing when that leaves the row; the
entry `j` is read by the item `j - c`. -/
def Rel.shiftSnd (ny nx : Nat) (c : Int) : Rel (Fin (ny * nx)) (Fin (ny * nx)) :=
  Rel.ofSlots 1 (fun _ => Rel.rowShift ny nx c) (fun _ => Rel.rowShift ny nx (-c))

/-- The relation of a read of a neighbour in the row is a relation with its transpose. -/
theorem Rel.Lemmas.shiftSnd_transposed (ny nx : Nat) (c : Int) : (Rel.shiftSnd ny nx c).Transposed :=
  Rel.Lemmas.ofSlots_transposed _ _ _ fun _ _ i j => by
    rw [Rel.Lemmas.rowShift_eq_some_iff, Rel.Lemmas.rowShift_eq_some_iff]
    constructor
    · rintro ⟨hj, h0, h1⟩
      have hm := Rel.Lemmas.rowShift_mod nx c i.val j.val hj h0 h1
      have := Nat.mod_lt i.val (show 0 < nx by omega)
      omega
    · rintro ⟨hi, h0, h1⟩
      have hm := Rel.Lemmas.rowShift_mod nx (-c) j.val i.val hi h0 h1
      have := Nat.mod_lt j.val (show 0 < nx by omega)
      omega

/-- **The pattern of a read of a neighbour in the row of the item** (`m`: the number of points of a row, an
expression): the one slot of the item `i` reads `i + c`, or nothing (`-1`) when the column `i mod m` moved by `c`
leaves the row; backward the same with `-c`. Of the two bounds of the column, the one that the sign of `c` leaves
open is checked. -/
def AccessPattern.shiftSnd (S : Sig) (c : Int) (m : IntExpr S) : AccessPattern S where
  slots := 1
  fcount _ := .litInt 1
  fwd i _ :=
    if 0 ≤ c then
      .select (.icmp .lt (.ibin .add (.ibin .mod i m) (.litInt c)) m) (.ibin .add i (.litInt c)) (.litInt (-1))
    else
      .select (.icmp .le (.litInt 0) (.ibin .add (.ibin .mod i m) (.litInt c))) (.ibin .add i (.litInt c))
        (.litInt (-1))
  bcount _ := .litInt 1
  bwd j _ :=
    if 0 ≤ c then
      .select (.icmp .le (.litInt 0) (.ibin .sub (.ibin .mod j m) (.litInt c))) (.ibin .sub j (.litInt c))
        (.litInt (-1))
    else
      .select (.icmp .lt (.ibin .sub (.ibin .mod j m) (.litInt c)) m) (.ibin .sub j (.litInt c)) (.litInt (-1))

/-- The remainder of the kernel language, of two natural numbers. -/
theorem Rel.Lemmas.natCast_tmod (a b : Nat) : ((a : Int)).tmod (b : Int) = ((a % b : Nat) : Int) := by
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
  exact (Int.natCast_emod _ _).symm

/-- **The pattern of a read of a neighbour in the row computes its relation**, with the items and the entries
numbered by themselves, in every context in which `mE` evaluates to the number of points of a row. -/
theorem AccessPattern.Lemmas.shiftSnd_computes (c : Int) (mE : IntExpr S) (ny nx : Nat) (ctx : Ctx R S)
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval ctx ρ = (nx : Int)) :
    (AccessPattern.shiftSnd S c mE).Computes (Rel.shiftSnd ny nx c) Fin.val Fin.val ctx where
  transposed := Rel.Lemmas.shiftSnd_transposed ny nx c
  fcount_le _ := Nat.le_refl _
  eval_fcount _ _ _ _ := rfl
  eval_fwd ρ ie ke g k hi _ _ := by
    have hr := Nat.mod_le g.val nx
    show (AccessPattern.fwd (AccessPattern.shiftSnd S c mE) ie ke).eval ctx ρ
      = Rel.encSrc Fin.val (Rel.rowShift ny nx c g)
    by_cases hc : 0 ≤ c
    · simp only [AccessPattern.shiftSnd, ite_eq_left hc, Expr.eval, Cmp.evalInt, IBin.eval, hi, hm ρ,
        Rel.Lemmas.natCast_tmod]
      by_cases h : ((g.val % nx : Nat) : Int) + c < (nx : Int)
      · rw [decide_eq_true h, Bool.cond_true, Rel.rowShift, dite_eq_left ⟨by omega, h⟩]
        exact (Int.toNat_of_nonneg (by omega)).symm
      · rw [decide_eq_false h, Bool.cond_false, Rel.rowShift, dite_eq_right (fun h' => h h'.2)]
        rfl
    · simp only [AccessPattern.shiftSnd, ite_eq_right hc, Expr.eval, Cmp.evalInt, IBin.eval, hi, hm ρ,
        Rel.Lemmas.natCast_tmod]
      by_cases h : (0 : Int) ≤ ((g.val % nx : Nat) : Int) + c
      · have hlt : g.val % nx < nx := Nat.mod_lt _ (Rel.Lemmas.pos_of_lt_mul g.isLt)
        rw [decide_eq_true h, Bool.cond_true, Rel.rowShift, dite_eq_left ⟨h, by omega⟩]
        exact (Int.toNat_of_nonneg (by omega)).symm
      · rw [decide_eq_false h, Bool.cond_false, Rel.rowShift, dite_eq_right (fun h' => h h'.1)]
        rfl
  eval_bcount _ _ _ _ := rfl
  eval_bwd ρ je ke p k' hj _ hlt := by
    have hr := Nat.mod_le p.val nx
    have hlt' : p.val % nx < nx := Nat.mod_lt _ (Rel.Lemmas.pos_of_lt_mul p.isLt)
    have hk : k' = 0 := by have : k' < 1 := hlt; omega
    subst hk
    show (AccessPattern.bwd (AccessPattern.shiftSnd S c mE) je ke).eval ctx ρ
      = Rel.encSlot Fin.val 1 ((Rel.rowShift ny nx (-c) p).map fun i => (i, 0))
    by_cases hc : 0 ≤ c
    · simp only [AccessPattern.shiftSnd, ite_eq_left hc, Expr.eval, Cmp.evalInt, IBin.eval, hj, hm ρ,
        Rel.Lemmas.natCast_tmod]
      by_cases h : (0 : Int) ≤ ((p.val % nx : Nat) : Int) - c
      · rw [decide_eq_true h, Bool.cond_true, Rel.rowShift, dite_eq_left ⟨by omega, by omega⟩]
        show _ = (((((p.val : Int) + -c).toNat * 1 + 0 : Nat)) : Int)
        omega
      · rw [decide_eq_false h, Bool.cond_false, Rel.rowShift, dite_eq_right (fun h' => h (by omega))]
        rfl
    · simp only [AccessPattern.shiftSnd, ite_eq_right hc, Expr.eval, Cmp.evalInt, IBin.eval, hj, hm ρ,
        Rel.Lemmas.natCast_tmod]
      by_cases h : ((p.val % nx : Nat) : Int) - c < (nx : Int)
      · rw [decide_eq_true h, Bool.cond_true, Rel.rowShift, dite_eq_left ⟨by omega, by omega⟩]
        show _ = (((((p.val : Int) + -c).toNat * 1 + 0 : Nat)) : Int)
        omega
      · rw [decide_eq_false h, Bool.cond_false, Rel.rowShift, dite_eq_right (fun h' => h (by omega))]
        rfl

end NumLean.KernelLang
