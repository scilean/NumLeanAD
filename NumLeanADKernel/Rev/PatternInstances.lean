import NumLeanADKernel.Rev.PatternRev

/-!
# Access patterns on flat tensors

The theorem of reverse mode (`Rev/PatternRev.lean`) is stated for tensors `R^[n]` and a relation between `Fin m`
and `Fin n`, with the items and the sources numbered by their values. The patterns of NumLean compute relations
over other index types (the multi-indices of a grid, the points of a grid with two axes), numbered row-major.
This file moves `AccessPattern.Computes` along a renumbering and gives the patterns of the library in the flat
form:

* `Rel.relabel r eI eJ`: the relation `r` with its items and sources renamed along two equivalences;
  `Rel.Lemmas.relabel_transposed`; `AccessPattern.Lemmas.Computes.relabel`: a pattern that computes `r`
  computes the renamed relation, with the numberings composed;
* `Rel.shift1`, `AccessPattern.Lemmas.shift1_computes`: **the stencil on a line**, the grid shift with one axis
  between `Fin n` and `Fin m`;
* `Rel.shift2Flat`, `AccessPattern.Lemmas.shift2Flat_computes`: **the stencil on a grid with two axes**, between
  the row-major positions `Fin (ny * nx)` and `Fin (my * mx)`;
* a table is already flat (`AccessPattern.Lemmas.table_computes_of_check`); `table_computes_of_slots` is it
  for a pattern whose number of slots is a number of the program;
* `AccessPattern.block`, `Rel.block`, `AccessPattern.Lemmas.block_computes`: **a pattern of the user**, written
  here from the four expressions: the item `i` reads the `s` entries `i * s, …, i * s + s - 1` (the values of a
  matrix in ELL form, the coefficients of the cells of a mesh).
-/

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

namespace Rel

variable {I J I' J' : Type}

/-- **The relation with its items and sources renamed** along two equivalences. -/
def relabel (r : Rel I' J') (eI : I ≃ I') (eJ : J ≃ J') : Rel I J where
  fcount i := r.fcount (eI i)
  fwd i k := (r.fwd (eI i) k).map eJ.symm
  bcount j := r.bcount (eJ j)
  bwd j k := (r.bwd (eJ j) k).map fun p => (eI.symm p.1, p.2)

/-- A renamed relation with its transpose is a relation with its transpose. -/
theorem Lemmas.relabel_transposed {r : Rel I' J'} (h : r.Transposed) (eI : I ≃ I') (eJ : J ≃ J') :
    (r.relabel eI eJ).Transposed where
  sound j k' i k hk' hb := by
    obtain ⟨⟨i', k₀⟩, hp, e⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨h1, h2⟩ := h.sound (eJ j) k' i' k₀ hk' hp
    refine ⟨by simpa [relabel] using h1, ?_⟩
    simp [relabel, h2]
  complete i k j hk hf := by
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨k', hk', hb⟩ := h.complete (eI i) k j' hk hj'
    exact ⟨k', by simpa [relabel] using hk', by simp [relabel, hb]⟩
  inj j k₁ k₂ p h1 h2 hb1 hb2 := by
    obtain ⟨p1, hp1, e1⟩ := Option.map_eq_some_iff.mp hb1
    obtain ⟨p2, hp2, e2⟩ := Option.map_eq_some_iff.mp hb2
    have e : p1 = p2 := by
      have e3 := e1.trans e2.symm
      obtain ⟨e4, e5⟩ := Prod.mk.inj e3
      exact Prod.ext (eI.symm.injective e4) e5
    exact h.inj (eJ j) k₁ k₂ p1 h1 h2 hp1 (e ▸ hp2)

end Rel

namespace AccessPattern

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {I J I' J' : Type}

/-- **A pattern that computes a relation computes the renamed relation**, with the items numbered by `encI` and
the sources by `encJ`, when these are the numberings of `r` after the renaming. -/
theorem Lemmas.Computes.relabel {p : AccessPattern S} {r : KernelLang.Rel I' J'} {encI' : I' → Nat}
    {encJ' : J' → Nat} {c : Ctx R S} (h : p.Computes r encI' encJ' c) (eI : I ≃ I') (eJ : J ≃ J')
    (encI : I → Nat) (encJ : J → Nat) (hI : ∀ i, encI i = encI' (eI i)) (hJ : ∀ j, encJ j = encJ' (eJ j)) :
    p.Computes (r.relabel eI eJ) encI encJ c where
  transposed := Rel.Lemmas.relabel_transposed h.transposed eI eJ
  fcount_le i := h.fcount_le (eI i)
  eval_fcount ρ ie i hi := h.eval_fcount ρ ie (eI i) (by rw [hi, hI])
  eval_fwd ρ ie ke i k hi hk hlt := by
    rw [h.eval_fwd ρ ie ke (eI i) k (by rw [hi, hI]) hk hlt]
    show Rel.encSrc encJ' (r.fwd (eI i) k) = Rel.encSrc encJ ((r.fwd (eI i) k).map eJ.symm)
    cases r.fwd (eI i) k with
    | none => rfl
    | some j => simp [Rel.encSrc, hJ]
  eval_bcount ρ je j hj := h.eval_bcount ρ je (eJ j) (by rw [hj, hJ])
  eval_bwd ρ je ke j k' hj hk hlt := by
    rw [h.eval_bwd ρ je ke (eJ j) k' (by rw [hj, hJ]) hk hlt]
    show Rel.encSlot encI' p.slots (r.bwd (eJ j) k')
      = Rel.encSlot encI p.slots ((r.bwd (eJ j) k').map fun q => (eI.symm q.1, q.2))
    cases r.bwd (eJ j) k' with
    | none => rfl
    | some q => simp [Rel.encSlot, hI]

end AccessPattern

/-! ### The stencil on a line -/

/-- A point of a line as the multi-index of a grid with one axis. -/
def Rel.lineEquiv (n : Nat) : Fin n ≃ ((a : Fin 1) → Fin ((fun _ : Fin 1 => n) a)) where
  toFun i := fun _ => i
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun a => by rw [Subsingleton.elim a 0]

/-- **The stencil on a line**: slot `k < s` of the point `i` of a line of `n` points reads the point
`i + off k` of a line of `m` points, nothing when that is outside. -/
def Rel.shift1D (n m s : Nat) (off : Nat → Int) : Rel (Fin n) (Fin m) :=
  (Rel.shiftN (fun _ : Fin 1 => n) (fun _ : Fin 1 => m) s (fun k _ => off k)).relabel (Rel.lineEquiv n)
    (Rel.lineEquiv m)

/-- The row-major position of a point of a line is the point. -/
theorem Rel.Lemmas.encN_line (n : Nat) (i : Fin n) : Rel.encN (fun _ : Fin 1 => n) (Rel.lineEquiv n i) = i.val := by
  simp [Rel.encN, Rel.lineEquiv]

/-! ### The stencil on a grid with two axes -/

/-- A row-major position of a grid with two axes as a point of the grid. -/
def Rel.gridEquiv (ny nx : Nat) : Fin (ny * nx) ≃ Fin ny × Fin nx := finProdFinEquiv.symm

/-- **The stencil on a grid with two axes, on row-major positions**: slot `k < s` of the point at the position
`iy * nx + ix` of the grid `ny x nx` reads the point `(iy + (off k).1, ix + (off k).2)` of the grid `my x mx`,
at its row-major position; nothing when that is outside. -/
def Rel.shift2Flat (ny nx my mx s : Nat) (off : Nat → Int × Int) : Rel (Fin (ny * nx)) (Fin (my * mx)) :=
  (Rel.shift2 ny nx my mx s off).relabel (Rel.gridEquiv ny nx) (Rel.gridEquiv my mx)

/-- The row-major position of the point of a row-major position is the position. -/
theorem Rel.Lemmas.encPt_grid (ny nx : Nat) (i : Fin (ny * nx)) :
    Rel.encPt nx (Rel.gridEquiv ny nx i) = i.val := by
  show (finProdFinEquiv.symm i).1.val * nx + (finProdFinEquiv.symm i).2.val = i.val
  simp only [finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
  exact Nat.div_add_mod' i.val nx

namespace AccessPattern

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **The grid shift with one axis computes the stencil on a line**, with the points numbered by themselves:
the flat form of `shiftN_computes`. -/
theorem Lemmas.shift1D_computes (nE mE : IntExpr S) (s : Nat) (offE : Fin s → IntExpr S) (n m : Nat)
    (off : Nat → Int) (c : Ctx R S)
    (hn : ∀ {Γ : List Ty} (ρ : Env R Γ), (nE (Γ := Γ)).eval c ρ = (n : Int))
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval c ρ = (m : Int))
    (hoff : ∀ (q : Fin s) {Γ : List Ty} (ρ : Env R Γ), (offE q (Γ := Γ)).eval c ρ = off q.val) :
    (shiftN (d := 1) (fun _ => nE) (fun _ => mE) s (fun q _ => offE q)).Computes (Rel.shift1D n m s off)
      Fin.val Fin.val c :=
  Lemmas.Computes.relabel
    (Lemmas.shiftN_computes (d := 1) (fun _ => nE) (fun _ => mE) s (fun q _ => offE q) (fun _ => n) (fun _ => m)
      (fun k _ => off k) c (fun _ _ ρ => hn ρ) (fun _ _ ρ => hm ρ) (fun q _ _ ρ => hoff q ρ))
    (Rel.lineEquiv n) (Rel.lineEquiv m) Fin.val Fin.val (fun i => (Rel.Lemmas.encN_line n i).symm)
    (fun j => (Rel.Lemmas.encN_line m j).symm)

/-- **The grid shift with two axes computes the stencil on row-major positions**: the flat form of
`shift2_computes`. -/
theorem Lemmas.shift2Flat_computes (nyE nxE myE mxE : IntExpr S) (s : Nat) (dyE dxE : Fin s → IntExpr S)
    (ny nx my mx : Nat) (off : Nat → Int × Int) (c : Ctx R S)
    (hny : ∀ {Γ : List Ty} (ρ : Env R Γ), (nyE (Γ := Γ)).eval c ρ = (ny : Int))
    (hnx : ∀ {Γ : List Ty} (ρ : Env R Γ), (nxE (Γ := Γ)).eval c ρ = (nx : Int))
    (hmy : ∀ {Γ : List Ty} (ρ : Env R Γ), (myE (Γ := Γ)).eval c ρ = (my : Int))
    (hmx : ∀ {Γ : List Ty} (ρ : Env R Γ), (mxE (Γ := Γ)).eval c ρ = (mx : Int))
    (hdy : ∀ (q : Fin s) {Γ : List Ty} (ρ : Env R Γ), (dyE q (Γ := Γ)).eval c ρ = (off q.val).1)
    (hdx : ∀ (q : Fin s) {Γ : List Ty} (ρ : Env R Γ), (dxE q (Γ := Γ)).eval c ρ = (off q.val).2) :
    (shift2 nyE nxE myE mxE s dyE dxE).Computes (Rel.shift2Flat ny nx my mx s off) Fin.val Fin.val c :=
  Lemmas.Computes.relabel
    (Lemmas.shift2_computes nyE nxE myE mxE s dyE dxE ny nx my mx off c hny hnx hmy hmx hdy hdx)
    (Rel.gridEquiv ny nx) (Rel.gridEquiv my mx) Fin.val Fin.val (fun i => (Rel.Lemmas.encPt_grid ny nx i).symm)
    (fun j => (Rel.Lemmas.encPt_grid my mx j).symm)

/-- **The table pattern with `s` slots computes the relation of a checked `Table` with rows of `s` slots**:
`table_computes_of_check` for a pattern whose number of slots is a number of the program (the local function
has that many slot values), and a table that has it. -/
theorem Lemmas.table_computes_of_slots {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (t : Table)
    (h : t.check = true) (s : Nat) (hs : t.s = s) {connB ptrB itemsB : AnyBuf R .int} (hc : t.connBuf? = some connB)
    (hp : t.ptrBuf? = some ptrB) (hi : t.itemsBuf? = some itemsB) (mE nE : IntExpr S)
    (conn ptr items : Var S.bufs .int) (c : Ctx R S)
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval c ρ = (t.m : Int))
    (hn : ∀ {Γ : List Ty} (ρ : Env R Γ), (nE (Γ := Γ)).eval c ρ = (t.n : Int))
    (ec : c.bufs.get conn = connB.view) (ep : c.bufs.get ptr = ptrB.view) (ei : c.bufs.get items = itemsB.view) :
    (table s mE nE conn ptr items).Computes (Rel.table t.m s t.n connB.entry ptrB.entry itemsB.entry)
      Fin.val Fin.val c := by
  subst hs
  exact Lemmas.table_computes_of_check t h hc hp hi mE nE conn ptr items c hm hn ec ep ei

end AccessPattern

/-! ### A pattern written from its four expressions: the block -/

/-- **The block relation**: the item `i < m` reads, through its slot `k < s`, the source `i * s + k`; the source
`j` is read once, by the item `j / s` through its slot `j % s`. -/
def Rel.block (m s : Nat) : Rel (Fin m) (Fin (m * s)) where
  fcount _ := s
  fwd i k :=
    if h : k < s then
      some ⟨i.val * s + k, by
        calc i.val * s + k < i.val * s + s := Nat.add_lt_add_left h _
          _ = (i.val + 1) * s := (Nat.succ_mul _ _).symm
          _ ≤ m * s := Nat.mul_le_mul_right s i.isLt⟩
    else none
  bcount _ := 1
  bwd j _ := some (⟨j.val / s, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm m s))⟩, j.val % s)

/-- The block relation is a relation with its transpose. -/
theorem Rel.Lemmas.block_transposed (m s : Nat) : (Rel.block m s).Transposed where
  sound j k' i k _ hb := by
    have hpos : 0 < m * s := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hs : 0 < s := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.mul_zero] at hpos
      exact Nat.lt_irrefl _ hpos
    simp only [Rel.block, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨Nat.mod_lt _ hs, ?_⟩
    simp only [Rel.block, Nat.mod_lt _ hs, ↓reduceDIte, Option.some.injEq]
    exact Fin.ext (Nat.div_add_mod' j.val s)
  complete i k j hk hf := by
    have hk : k < s := hk
    simp only [Rel.block, hk, ↓reduceDIte, Option.some.injEq] at hf
    subst hf
    refine ⟨0, Nat.one_pos, ?_⟩
    have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
    have e1 : (i.val * s + k) / s = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hk, Nat.zero_add]
    have e2 : (i.val * s + k) % s = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    simp only [Rel.block, Option.some.injEq, Prod.mk.injEq]
    exact ⟨Fin.ext e1, e2⟩
  inj _ k₁ k₂ _ h1 h2 _ _ := by
    have e1 : k₁ = 0 := Nat.lt_one_iff.mp h1
    have e2 : k₂ = 0 := Nat.lt_one_iff.mp h2
    rw [e1, e2]

namespace AccessPattern

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **The block pattern**: the item `i` reads the `s` entries `i * s, …, i * s + s - 1` of the input, and the
entry `j` is read by one slot, whose position in the slot buffer is `j` itself. -/
def block (S : Sig) (s : Nat) : AccessPattern S where
  slots := s
  fcount _ := .litInt (s : Int)
  fwd i k := .ibin .add (.ibin .mul i (.litInt (s : Int))) k
  bcount _ := .litInt 1
  bwd j _ := j

/-- **The block pattern computes the block relation**, in every context. -/
theorem Lemmas.block_computes (m s : Nat) (c : Ctx R S) :
    (block S s).Computes (Rel.block m s) Fin.val Fin.val c where
  transposed := Rel.Lemmas.block_transposed m s
  fcount_le _ := Nat.le_refl _
  eval_fcount _ _ _ _ := rfl
  eval_fwd ρ ie ke i k hi hk hlt := by
    have hlt' : k < s := hlt
    show ie.eval c ρ * (s : Int) + ke.eval c ρ = Rel.encSrc Fin.val ((Rel.block m s).fwd i k)
    simp only [Rel.block, hlt', ↓reduceDIte, Rel.encSrc, hi, hk]
    push_cast
    rfl
  eval_bcount _ _ _ _ := rfl
  eval_bwd ρ je ke j k' hj _ _ := by
    show je.eval c ρ = Rel.encSlot Fin.val s ((Rel.block m s).bwd j k')
    simp only [Rel.block, Rel.encSlot, hj]
    exact_mod_cast (Nat.div_add_mod' j.val s).symm

end AccessPattern

end NumLean.KernelLang
