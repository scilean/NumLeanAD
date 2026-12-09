/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternRev

/-!
# Reverse mode of a pattern kernel in one launch

For a `PatternKernel` `K` (`Rev/Pattern.lean`), reverse mode in an input is two launches in
`Rev/PatternRev.lean`: launch A stores the cotangents of the slots of every item in a slot buffer, and launch B
gathers them, source by source. Here it is **one launch over the sources**, without the slot buffer: the work
item of the source `j` recomputes, for each of its backward slots, the cotangent of the slot that the backward
slot names, from the data of the item that reads `j`.

```
acc := dx[gid]
for k' in [0 : bcount(gid)]:
  pos := bwd(gid, k')                     -- i * p.slots + k, or -1 for nothing
  if 0 <= pos:
    V   := the slot values of the item i = pos / p.slots
    dV  := the direction of the slot off + pos % p.slots
    (the derivative statement of the local function, at the item i)
    acc := acc + dot(dres, w[i * outs + ·])
return acc
```

The slot values and the derivative statement are trees of the launch over the items: they name the work item
(`Expr.gid`, `Expr.gaxis`) and the extents of its launch (`Expr.odim`). They are placed at the item `i` of that
launch by NumLean's `Subst.atItemOf` (`K.oneSubst`): `gid` is the expression `pos / p.slots`, and the extent `k`
of the launch over the items is the extent `k` of the tensor `w` of the cotangents of the outputs below the rank
`r` of the index type of the items, and one beyond (`K.oneOd`). So the first `r` extents of `w` have to be those
of the items: true for `O = I` and for `O = I × Fin outs`; a hypothesis of the theorems (`hO`).

* `PatternKernel.oneK p off r`: **the program**, a per-element kernel of reals over the buffers
  `w :: dx :: xs ++ bufs` (`K.oneLoop`, `K.oneItem`, `K.oneCore` are its parts);
* `PatternKernel.pullOne p off … xs w dx I`: **the launch**, in place into `dx`
  (`ElemKernel.runInPlace`); its proposition is proved for every pattern (`Lemmas.oneK_inPlace`), so the caller
  gives no proof;
* `Lemmas.oneK_evalAt`: what an item of the program returns, over a scalar with the lawful classes;
* `Lemmas.getElem_pullOne_sum`: **an entry of the launch** is `dx[j]` plus the cotangents of the slots that
  read `j` (`K.cotOf`): what launch A followed by launch B computes;
* `Lemmas.hasAdjoint_tanRun_one`: **the launch from zero is the adjoint of the tangent launch** in that input
  (the statement of `hasAdjoint_tanRun`), and `Lemmas.pullOne_add`: the launch accumulates.

The trade against the two launches: no slot buffer (`nI * K.slots` scalars) and no launch over the items, but
the derivative of the local function of an item runs once per slot that is read, in the launch of the source
that the slot reads, and the slot values of the item are loaded again each time.

The loads (`oneK_inPlace` and what it uses) are in every model (`[ROps R]`); the values are over a scalar with
the lawful classes: a backward slot that names nothing adds nothing, where launch B adds a zero, and the
derivative of the local function is used.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor NumLeanAD

section Bufs

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The views behind the first views `Γ` of a tuple of views. -/
def Bufs.dropFront : (Γ : List Ty) → {Δ : List Ty} → Bufs R (Γ ++ Δ) → Bufs R Δ
  | [], _, b => b
  | _ :: Γ, _, b => Bufs.dropFront Γ b.2

/-- A view of the views behind the first is the view at its position in the tuple. -/
theorem Bufs.Lemmas.get_dropFront : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ) (b : Bufs R (Γ ++ Δ)),
    (Bufs.dropFront Γ b).get v = b.get (Var.inr Γ v)
  | [], _, _, _, _ => rfl
  | _ :: Γ, _, _, v, b => Bufs.Lemmas.get_dropFront Γ v b.2

/-- A program without writable buffers issues no store: two lists of stores are equal. -/
theorem Write.Lemmas.list_eq_of_outs_nil {outs : List Ty} (h : outs = []) (l l' : List (Write R outs)) : l = l' := by
  subst h
  have e : ∀ l : List (Write R []), l = [] := fun l => by
    cases l with
    | nil => rfl
    | cons w _ => exact nomatch w.target
  rw [e l, e l']

/-- The loads of a statement of a program without writable buffers do not depend on the stores issued before
it: there are none. -/
theorem Stmt.Lemmas.loads_ws_irrel [ROps R] {S : Sig} (h : S.outs = [])
    (P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) {Γ : List Ty}
    (s : Stmt S Γ) (ρ : Env R Γ) {ws ws' : List (Write R S.outs)} (hl : s.Loads P c ρ ws) : s.Loads P c ρ ws' := by
  rwa [Write.Lemmas.list_eq_of_outs_nil h ws' ws]

end Bufs

namespace PatternKernel

variable (K : PatternKernel)

/-- The buffers of the one-launch program in front of the buffers of the kernel: the cotangent `w` of the
outputs, the cotangent `dx` of the input, then the differentiated inputs. -/
@[reducible] def onePre : List Ty := .real :: .real :: K.xTys

/-- The signature of the one-launch program. -/
@[reducible] def oneSig : Sig := K.sigP K.onePre

/-- The locals of a round of the loop over the backward slots: the position `pos` that the backward slot names,
the backward slot `k'`, and the accumulator. -/
@[reducible] def oneCtx : List Ty := [.int, .int, .real]

/-- **The extent `k` of the launch over the items, as an expression of the one-launch program**: the extent `k`
of the tensor `w` of the cotangents of the outputs below the rank `r` of the index type of the items, one
beyond. -/
def oneOd (r : Nat) {Δ : List Ty} (k : Nat) : Expr K.oneSig Δ .int :=
  if k < r then .dim .here k else .litInt 1

/-- **The item that the position `pos = i * p.slots + k` names**, as an expression: `pos / p.slots`. -/
def oneItemE (p : AccessPattern K.base) {Δ : List Ty} (pos : Var Δ .int) : Expr K.oneSig Δ .int :=
  .ibin .div (.var pos) (.litInt (p.slots : Int))

/-- **The substitution that places a tree of the launch over the items at the item that `pos` names**
(`Subst.atItemOf`): the parameters and the buffers are kept, `gid` is `pos / p.slots`, and the extents of the
launch are those of `K.oneOd r`. -/
def oneSubst (p : AccessPattern K.base) (r : Nat) {Δ : List Ty} (pos : Var Δ .int) : Subst K.oneSig K.oneSig Δ :=
  (Subst.id K.oneSig Δ).atItemOf (K.oneItemE p pos) (K.oneOd r)

/-- **The direction of the slot that the position `pos = i * p.slots + k` names**: one at the slot `off + k` of
the item (`k = pos % p.slots`), zero at the others. -/
def oneSeedE (p : AccessPattern K.base) (off : Nat) {Δ : List Ty} (pos : Var Δ .int) :
    Expr K.oneSig Δ (.vec K.slots) :=
  .vofFn fun q =>
    .select (.icmp .eq (.ibin .add (.litInt (off : Int)) (.ibin .mod (.var pos) (.litInt (p.slots : Int))))
      (.litInt (q.val : Int))) (.litNat 1) (.litNat 0)

/-- **The core of the statement of a backward slot**, among the locals of the derivative statement
(`K.tanCtx`: the counter, the result and its tangent, the slot values and their tangent, the cotangents of the
slots) in front of the locals of the round: the derivative statement of the local function runs at the item
that `pos` names (it is placed there by `K.oneSubst`), and the dot product of the tangent of the result with the
cotangents `w[i * outs + ·]` of the outputs of that item is added to the accumulator. -/
def oneCore (p : AccessPattern K.base) (r : Nat) (rules : List PrimRule := []) (acts : Nat → Bool := allActive) :
    Stmt K.oneSig (.int :: .vec K.outs :: .vec K.outs :: .vec K.slots :: .vec K.slots :: .vec K.slots :: oneCtx) :=
  .seq ((K.tanStmtIn K.onePre rules acts).subst (K.oneSubst p r (Δ := oneCtx) .here)) <|
  .assign (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))
    (.rbin .add (.var (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))
      (.dot (.var (.there (.there .here)))
        (.loadv .here K.outs (K.oneItemE p (.there (.there (.there (.there (.there (.there .here))))))))))

/-- **The statement of a backward slot that names a pair** `(i, k)` at the position `pos = i * p.slots + k`
(the local number `0`): the slot values are those of the item `i`, the tangent of the slot values is the
direction of the slot `off + k`, the tangent of the result is zero, and `K.oneCore` runs: the derivative
statement of the local function at the item `i`, and the accumulation of the cotangent of the slot (into the
local number `2`). The slot values, a tree of the launch over the items, are placed at the item `i` by
`K.oneSubst`. -/
def oneItem (p : AccessPattern K.base) (off r : Nat) (rules : List PrimRule := [])
    (acts : Nat → Bool := allActive) : Stmt K.oneSig oneCtx :=
  .letMut (.vconst (.litNat 0)) <|                        -- (the cotangents of the slots: not used)
  .letMut (K.oneSeedE p off (.there .here)) <|            -- the tangent of the slot values
  .letMut ((K.slotE K.onePre (fun x => .there (.there x)) (Δ := [])).subst     -- the slot values
      (K.oneSubst p r (Δ := .vec K.slots :: .vec K.slots :: oneCtx) (.there (.there .here)))) <|
  .letMut (.vconst (.litNat 0)) <|                        -- the tangent of the result
  .letMut (.vconst (.litNat 0)) <|                        -- the result
  .letMut (.litInt 0) <|                                  -- (the counter: not used)
  K.oneCore p r rules acts

/-- **A round of the loop over the backward slots** of the source, for the backward slot `k'` (the loop
counter): the position that the slot names is computed, and the statement `K.oneItem` runs when it names a pair
(nothing is `-1`, and adds nothing). -/
def oneLoop (p : AccessPattern K.base) (off r : Nat) (rules : List PrimRule := []) (acts : Nat → Bool := allActive) :
    Stmt K.oneSig [.int, .real] :=
  .letMut ((p.lift (K.wk K.onePre)).bwd .gid (.var .here)) <|
  .ite (.icmp .le (.litInt 0) (.var .here)) (K.oneItem p off r rules acts) .skip

/-- **The one-launch program** of the cotangent of the input with the pattern `p`, whose slots start at `off`;
`r` is the number of axes of the launch over the items. The work item of the source `j` returns `dx[j]` plus, for
every backward slot of `j` that names a pair `(i, k)`, the cotangent of the slot `off + k` of the item `i`,
recomputed from the data of the item `i` (`K.oneItem`), added in the order of the backward slots. Its buffers
are the cotangent `w` of the outputs, the cotangent `dx` of the input, the inputs, then the buffers of the
kernel. It reads `dx` at its own position only, so its launch may store into `dx`
(`PatternKernel.Lemmas.oneK_inPlace`). -/
def oneK (p : AccessPattern K.base) (off r : Nat) (rules : List PrimRule := []) (acts : Nat → Bool := allActive) :
    ElemKernel .real where
  sig := K.oneSig
  body :=
    .letMut (.load (.there .here) .gid) <|
    .seq (.forRange (.litInt 0) ((p.lift (K.wk K.onePre)).bcount .gid) (K.oneLoop p off r rules acts)) <|
    .ret (.var .here)

namespace Lemmas

section Model

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A context of an assembled program agrees with the context of the patterns that has its buffers of the
kernel. -/
theorem wk_agree_drop (pre : List Ty) (c : Ctx R (K.sigP pre)) :
    (K.wk pre).Agree
      ({ params := c.params, bufs := Bufs.dropFront pre c.bufs, gid := c.gid, odims := c.odims } : Ctx R K.base)
      c () where
  param _ := rfl
  buf b := (Bufs.Lemmas.get_dropFront pre b c.bufs).symm
  gid := rfl
  gaxis _ _ := rfl
  odim _ := rfl

/-- **A tree of the patterns in an assembled program loads the buffers of the kernel only**: its loads satisfy
every condition that holds of the buffers behind the buffers `pre`. -/
theorem loads_subst_wk (pre : List Ty) (c : Ctx R (K.sigP pre))
    (P : {σ₁ : Ty} → Var (K.sigP pre).bufs σ₁ → Int → Prop)
    (hP : ∀ {σ₁ : Ty} (b : Var K.bufs σ₁) (q : Int), P (Var.inr pre b) q) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty}
    (e : Expr K.base Γ τ) : (e.subst (K.wk pre)).Loads P c (Env.append ρ ()) :=
  Expr.Lemmas.loads_subst (σ := K.wk pre) (P := fun {_} _ _ => True) (wk_agree_drop K pre c)
    (fun b i _ => hP b i) (fun _ => trivial) ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩ ρ e
    (Expr.Lemmas.loads_of_mem ρ e fun _ _ _ => trivial)

/-- **The slot values of the work item load nothing from the cotangent `dx`** (the buffer number `1` of the
one-launch program): the inputs are behind it, and the patterns load the buffers of the kernel. -/
theorem slotE_loads (c : Ctx R K.oneSig) {Δ : List Ty} (δ : Env R Δ) :
    (K.slotE K.onePre (fun x => .there (.there x)) (Δ := Δ)).Loads
      (fun {_} (b : Var K.oneSig.bufs _) _ => b.idx ≠ 1) c δ := by
  have hin : ∀ {σ₁ : Ty} (b : Var K.bufs σ₁) (_ : Int), (Var.inr K.onePre b).idx ≠ 1 := by
    intro _ b _
    simp [Var.inr, Var.idx]
  unfold slotE
  simp only [Expr.Loads]
  intro k
  rw [List.getD_eq_getElem?_getD]
  cases h : (K.slotList K.onePre (fun x => .there (.there x)) (Δ := Δ))[k.val]? with
  | none => trivial
  | some e =>
    have hm := List.mem_of_getElem? h
    unfold slotList at hm
    simp only [List.mem_flatMap, List.mem_map] at hm
    obtain ⟨px, -, q, -, rfl⟩ := hm
    unfold AccessPattern.slotE
    simp only [Option.getD_some, Expr.Loads, true_and, and_true]
    refine ⟨?_, ?_, ?_⟩
    · exact Expr.Lemmas.loads_inst (ρ := ((c.gid : Int), ())) (fun v => by cases v with
        | here => rfl
        | there v => exact nomatch v) (fun v => by cases v with
        | here => trivial
        | there v => exact nomatch v) _ (loads_subst_wk K K.onePre c _ hin (Γ := [.int]) (_, ()) _)
    · exact Expr.Lemmas.loads_inst (ρ := (((c.gid : Int), (q : Int), ()) : Env R [.int, .int])) (fun v => by
        rcases v with _ | v
        · rfl
        rcases v with _ | v
        · rfl
        · exact nomatch v) (fun v => by
        rcases v with _ | v
        · trivial
        rcases v with _ | v
        · trivial
        · exact nomatch v) _ (loads_subst_wk K K.onePre c _ hin (Γ := [.int, .int]) (_, _, ()) _)
    · simp [Var.inl, Var.idx]

/-- The contexts of the one-launch program at the source and at the item that the position `pos` names agree
along `K.oneSubst`: the item context has the position `pos / p.slots` and the first `r` extents of `w`. -/
theorem oneSubst_agree_loads (p : AccessPattern K.base) (r : Nat) (c : Ctx R K.oneSig) (pos : Int)
    (hpos : 0 ≤ pos) {Δ : List Ty} (v : Var Δ .int) (δ : Env R Δ) (hv : δ.get v = pos) :
    (K.oneSubst p r v).Agree
      (⟨c.params, c.bufs, (Int.tdiv pos (p.slots : Int)).toNat,
        (List.range r).map fun k => (c.bufs.1).dims.getD k 1⟩ : Ctx R K.oneSig) c δ := by
  refine Subst.Lemmas.agree_atItemOf _ _ (fun _ => rfl) (fun _ => rfl) ?_ fun k => ?_
  · show (δ.get v).tdiv (p.slots : Int) = _
    rw [hv, Int.toNat_of_nonneg (Int.tdiv_nonneg hpos (Int.natCast_nonneg _))]
  · unfold oneOd
    split
    · next hk =>
      show ((c.bufs.1.dims.getD k 1 : Nat) : Int) = _
      simp [List.getD_eq_getElem?_getD, hk]
    · next hk =>
      show (1 : Int) = _
      simp [List.getD_eq_getElem?_getD, hk]

/-- The expressions of the position of `K.oneSubst` perform no load. -/
theorem oneSubst_posLoads (p : AccessPattern K.base) (r : Nat) (c : Ctx R K.oneSig)
    (P : {σ₁ : Ty} → Var K.oneSig.bufs σ₁ → Int → Prop) {Δ : List Ty} (v : Var Δ .int) (δ : Env R Δ) :
    (K.oneSubst p r v).PosLoads P c δ := by
  refine Subst.Lemmas.posLoads_atItemOf _ _ _ _ _ _ ⟨trivial, trivial⟩ fun k => ?_
  unfold oneOd
  split <;> trivial

/-- **The core of the statement of a backward slot loads nothing from the cotangent `dx`** (the buffer number
`1`), whatever the locals hold (with a position that is not negative). -/
theorem oneCore_loads (p : AccessPattern K.base) (r : Nat) (rules : List PrimRule) (acts : Nat → Bool)
    (c : Ctx R K.oneSig)
    (ρ : Env R (.int :: .vec K.outs :: .vec K.outs :: .vec K.slots :: .vec K.slots :: .vec K.slots :: oneCtx))
    (hpos : 0 ≤ ρ.2.2.2.2.2.2.1) (ws : List (Write R K.oneSig.outs)) :
    (K.oneCore p r rules acts).Loads
      (fun _ {_} (b : Var K.oneSig.bufs _) q => b.idx = 1 → q = (c.gid : Int)) c ρ ws := by
  obtain ⟨n, d, dd, V, dV, o, pos, k', acc, ⟨⟩⟩ := ρ
  replace hpos : (0 : Int) ≤ pos := hpos
  have hin : ∀ {σ₁ : Ty} (b : Var K.bufs σ₁), (Var.inr K.onePre b).idx ≠ 1 := by
    intro _ b
    simp [Var.inr, Var.idx]
  have hl0 : ∀ (c0 : Ctx R K.oneSig) (ρ6 : Env R K.tanCtx), (K.tanStmtIn K.onePre rules acts).Loads
      (fun _ {_} (b : Var K.oneSig.bufs _) _ => b.idx ≠ 1) c0 ρ6 [] := fun c0 ρ6 =>
    Stmt.Lemmas.loads_ws_irrel rfl _ _ _ _ (Stmt.Lemmas.loads_subst (wk_agree_drop K K.onePre c0) []
      (P := fun _ {_} _ _ => True) (P' := fun _ {_} (b : Var K.oneSig.bufs _) _ => b.idx ≠ 1)
      (fun _ _ b _ _ => hin b) (fun _ _ _ => trivial)
      (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) (K.tanStmt rules acts) ρ6 []
      (Stmt.Lemmas.loads_of_mem _ _ _ fun _ _ _ _ _ => trivial))
  have htan := Stmt.Lemmas.loads_subst
      (σ := K.oneSubst p r (Δ := oneCtx) .here)
      (oneSubst_agree_loads K p r c pos hpos .here ((pos, k', acc, ()) : Env R oneCtx) rfl) []
      (P := fun _ {_} (b : Var K.oneSig.bufs _) _ => b.idx ≠ 1)
      (P' := fun _ {_} (b : Var K.oneSig.bufs _) q => b.idx = 1 → q = (c.gid : Int))
      (fun _ _ _ _ hb h1 => absurd h1 hb) (fun _ _ _ => trivial) (fun _ => oneSubst_posLoads K p r c _ _ _)
      (K.tanStmtIn K.onePre rules acts) ((n, d, dd, V, dV, o, ()) : Env R K.tanCtx) [] (hl0 _ _)
  unfold oneCore
  simp only [Stmt.Loads, Expr.Loads, true_and]
  exact ⟨Stmt.Lemmas.loads_ws_irrel rfl _ _ _ _ htan, ⟨trivial, trivial⟩, fun _ h => absurd h Nat.zero_ne_one⟩

/-- **The statement of a backward slot that names a pair loads nothing from the cotangent `dx`**, for every
pattern and whatever the locals hold (with a position that is not negative, which the program has tested). -/
theorem oneItem_loads (p : AccessPattern K.base) (off r : Nat) (rules : List PrimRule) (acts : Nat → Bool)
    (c : Ctx R K.oneSig) (ρ : Env R oneCtx) (hpos : 0 ≤ ρ.1) (ws : List (Write R K.oneSig.outs)) :
    (K.oneItem p off r rules acts).Loads
      (fun _ {_} (b : Var K.oneSig.bufs _) q => b.idx = 1 → q = (c.gid : Int)) c ρ ws := by
  obtain ⟨pos, k', acc, ⟨⟩⟩ := ρ
  replace hpos : (0 : Int) ≤ pos := hpos
  unfold oneItem
  simp only [Stmt.Loads, Expr.Loads, true_and]
  refine ⟨?_, ?_, oneCore_loads K p r rules acts c _ hpos ws⟩
  · simp [oneSeedE, Expr.Loads]
  · exact Expr.Lemmas.loads_subst (σ := K.oneSubst p r (Δ := .vec K.slots :: .vec K.slots :: oneCtx)
        (.there (.there .here))) (oneSubst_agree_loads K p r c pos hpos _ _ rfl)
      (P := fun {_} (b : Var K.oneSig.bufs _) _ => b.idx ≠ 1)
      (P' := fun {_} (b : Var K.oneSig.bufs _) q => b.idx = 1 → q = (c.gid : Int))
      (fun _ _ hb h1 => absurd h1 hb) (fun _ => trivial) (oneSubst_posLoads K p r c _ _ _) (Γ := []) () _
      (slotE_loads K _ (Δ := []) ())

/-- **A round of the loop over the backward slots loads nothing from the cotangent `dx`**, for every pattern
and whatever the locals hold. -/
theorem oneLoop_loads (p : AccessPattern K.base) (off r : Nat) (rules : List PrimRule) (acts : Nat → Bool)
    (c : Ctx R K.oneSig) (ρ : Env R [.int, .real]) (ws : List (Write R K.oneSig.outs)) :
    (K.oneLoop p off r rules acts).Loads
      (fun _ {_} (b : Var K.oneSig.bufs _) q => b.idx = 1 → q = (c.gid : Int)) c ρ ws := by
  obtain ⟨k', acc, ⟨⟩⟩ := ρ
  have hin : ∀ {σ₁ : Ty} (b : Var K.bufs σ₁) (q : Int), (Var.inr K.onePre b).idx = 1 → q = (c.gid : Int) := by
    intro _ b _ h
    simp [Var.inr, Var.idx] at h
  unfold oneLoop
  simp only [Stmt.Loads, Expr.Loads, true_and]
  refine ⟨?_, ?_⟩
  · exact Expr.Lemmas.loads_inst (ρ := (((c.gid : Int), k', ()) : Env R [.int, .int])) (fun v => by
      rcases v with _ | v
      · rfl
      rcases v with _ | v
      · rfl
      · exact nomatch v) (fun v => by
      rcases v with _ | v
      · trivial
      rcases v with _ | v
      · trivial
      · exact nomatch v) _ (loads_subst_wk K K.onePre c _ hin (Γ := [.int, .int]) (_, _, ()) _)
  · generalize ((p.lift (K.wk K.onePre)).bwd (Γ := [.int, .real]) .gid (.var .here)).eval c (k', acc, ()) = pos
    show (bif decide ((0 : Int) ≤ pos) then _ else True)
    by_cases h : (0 : Int) ≤ pos
    · rw [decide_eq_true h]
      exact oneItem_loads K p off r rules acts c (pos, k', acc, ()) h ws
    · rw [decide_eq_false h]
      trivial

/-- **The launch of `K.oneK` may store into `dx`**, its input buffer number `1`: an item loads `dx` at its own
position only; the trees that are placed at the items load the cotangent `w`, the inputs and the buffers of the
kernel. For every pattern. -/
theorem oneK_inPlace (p : AccessPattern K.base) (off r : Nat) (rules : List PrimRule) (acts : Nat → Bool)
    (params : Env R K.params) (bufs : Bufs R K.oneSig.bufs) (gdims : List Nat) (m : Nat) :
    (K.oneK p off r rules acts).toKernel.InPlace params bufs gdims 1 m := by
  refine ElemKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ fun c => ?_
  have hin : ∀ {σ₁ : Ty} (b : Var K.bufs σ₁) (q : Int), (Var.inr K.onePre b).idx = 1 → q = (c.gid : Int) := by
    intro _ b _ h
    simp [Var.inr, Var.idx] at h
  unfold oneK
  simp only [Body.Loads, Stmt.Loads, Expr.Loads, true_and, and_true]
  refine ⟨fun _ => rfl, ?_, fun j _ => oneLoop_loads K p off r rules acts c _ _⟩
  exact Expr.Lemmas.loads_inst (ρ := ((c.gid : Int), ())) (fun v => by cases v with
    | here => rfl
    | there v => exact nomatch v) (fun v => by cases v with
    | here => trivial
    | there v => exact nomatch v) _ (loads_subst_wk K K.onePre c _ hin (Γ := [.int]) (_, ()) _)

/-- **The contexts of the one-launch program at the source `j` and at the item `i` agree along `K.oneSubst`**,
when the local `v` holds a position `i * p.slots + k` of a slot of the item `i`, and the first `r` extents of the
tensor `w` are the extents `odI` of the launch over the items (`r` of them). -/
theorem oneSubst_agree (p : AccessPattern K.base) (r : Nat) (params : Env R K.params) (w dx : BufView R .real)
    (X : Bufs R K.xTys) (B : Bufs R K.bufs) (j : Nat) (od odI : List Nat) (i k : Nat) (hk : k < p.slots)
    (hlen : odI.length = r) (hw : ∀ a, a < r → w.dims.getD a 1 = odI.getD a 1) {Δ : List Ty} (v : Var Δ .int)
    (δ : Env R Δ) (hv : δ.get v = ((i * p.slots + k : Nat) : Int)) :
    (K.oneSubst p r v).Agree (K.pctx (K.bctx params B i odI) ((w, dx, X) : Bufs R K.onePre))
      (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre)) δ := by
  refine Subst.Lemmas.agree_atItemOf _ _ (fun _ => rfl) (fun _ => rfl) ?_ fun a => ?_
  · show (δ.get v).tdiv (p.slots : Int) = (i : Int)
    rw [hv]
    exact Rel.Lemmas.encSlot_tdiv (I := Nat) id p.slots i k hk
  · unfold oneOd
    split
    · next ha =>
      show ((w.dims.getD a 1 : Nat) : Int) = ((odI.getD a 1 : Nat) : Int)
      rw [hw a ha]
    · next ha =>
      show (1 : Int) = ((odI.getD a 1 : Nat) : Int)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl

end Model

section Deriv

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

attribute [local instance] nnfOfOps

/-- **The core of the statement of a backward slot**, run at the source `j` from locals that hold the position
`i * p.slots + k` of a slot of the item `i`, slot values `V` at which the local function of the item `i` is
smooth, a tangent `dV` of the slot values, and a zero tangent of the result: the accumulator gains the sum over
the outputs of the derivative of the output in the direction `dV` times the cotangent of the output of the item
`i`; the position and the backward slot stay. `φ'` is the derivative of the local function of the item `i` at
`V`. -/
theorem oneCore_eval (p : AccessPattern K.base) (r : Nat) (rules : List PrimRule) (acts : Nat → Bool)
    (hr : ∀ r ∈ rules, r.Correct) (hcl : K.closed rules acts = true) (params : Env R K.params)
    (w dx : BufView R .real) (X : Bufs R K.xTys) (B : Bufs R K.bufs) (j : Nat) (od odI : List Nat) (i k : Nat)
    (hk : k < p.slots) (hlen : odI.length = r) (hw : ∀ a, a < r → w.dims.getD a 1 = odI.getD a 1)
    (V : SmallTensor R h(K.slots)) (hs : K.SmoothAt rules acts (K.bctx params B i odI) V)
    (φ' : Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R)
    (hφ : ∀ q, HasFDerivAt (fun p => K.localFn (K.bctx params B i odI) p q) (φ' q) (fun s => V.getFlat s))
    (n : Int) (d dd : SmallTensor R h(K.outs)) (hdd : ∀ q, dd.getFlat q = 0) (dV o : SmallTensor R h(K.slots))
    (k' : Int) (acc : R) :
    ((K.oneCore p r rules acts).eval (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre))
        (n, d, dd, V, dV, o, ((i * p.slots + k : Nat) : Int), k', acc, ())).2.2.2.2.2.2
      = (((i * p.slots + k : Nat) : Int), k',
          acc + ∑ q : Fin (h(K.outs)).numel,
            φ' q (fun s => dV.getFlat s) * w.read ((K.outs * i + q.val : Nat) : Int), ()) := by
  have hag := oneSubst_agree K p r params w dx X B j od odI i k hk hlen hw (Δ := oneCtx) .here
    ((((i * p.slots + k : Nat) : Int), k', acc, ()) : Env R oneCtx) rfl
  have hE : ((K.tanStmtIn K.onePre rules acts).subst (K.oneSubst p r (Δ := oneCtx) .here)).eval
      (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre))
      (n, d, dd, V, dV, o, ((i * p.slots + k : Nat) : Int), k', acc, ())
      = Env.append ((K.tanStmt rules acts).eval (K.bctx params B i odI) (n, d, dd, V, dV, o, ()))
          ((((i * p.slots + k : Nat) : Int), k', acc, ()) : Env R oneCtx) :=
    (Stmt.Lemmas.eval_subst hag (K.tanStmtIn K.onePre rules acts) ((n, d, dd, V, dV, o, ()) : Env R K.tanCtx)).trans
      (by rw [eval_tanStmtIn K K.onePre rules acts (K.bctx params B i odI) ((w, dx, X) : Bufs R K.onePre)])
  obtain ⟨hT, -, -, -⟩ := tanStmt_correct K rules acts hr hcl (K.bctx params B i odI) n d dd hdd V dV o hs
  have hres : ∀ q, ((K.tanStmt rules acts).eval (K.bctx params B i odI) (n, d, dd, V, dV, o, ())).2.2.1.getFlat q
      = φ' q (fun s => dV.getFlat s) := by
    intro q
    obtain ⟨f', hf', hd⟩ := hT q
    rw [← hd, hf'.unique (hφ q)]
  generalize (K.tanStmt rules acts).eval (K.bctx params B i odI) (n, d, dd, V, dV, o, ()) = E at hE hres
  have hg : Int.tdiv ((i * p.slots + k : Nat) : Int) (p.slots : Int) = (i : Int) :=
    Rel.Lemmas.encSlot_tdiv (I := Nat) id p.slots i k hk
  unfold oneCore
  simp only [Stmt.eval]
  rw [hE]
  show (((i * p.slots + k : Nat) : Int), k',
      acc + vdot E.2.2.1 (SmallTensor.ofFlat fun q : Fin (h(K.outs)).numel =>
        w.read ((K.outs : Int) * Int.tdiv ((i * p.slots + k : Nat) : Int) (p.slots : Int) + (q.val : Int))), ()) = _
  rw [hg]
  refine congrArg (fun t : R => ((((i * p.slots + k : Nat) : Int), k', acc + t, ()) : Env R oneCtx)) ?_
  unfold vdot
  rw [NumLean.KernelLang.Lemmas.sumFn_eq_unrolledSum, SmallTensor.Lemmas.unrolledSum_eq_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hres q, SmallTensor.Lemmas.getFlat_ofFlat]
  push_cast
  rfl

/-- The direction that the one-launch program gives the derivative statement, for the position
`i * p.slots + k`: one at the slot `off + k`, zero at the others. -/
theorem eval_oneSeedE (p : AccessPattern K.base) (off : Nat) (c : Ctx R K.oneSig) (i k : Nat) (hk : k < p.slots)
    (o : SmallTensor R h(K.slots)) (k' : Int) (acc : R) :
    (fun s : Fin (h(K.slots)).numel =>
      ((K.oneSeedE p off (Δ := .vec K.slots :: oneCtx) (.there .here)).eval c
        (o, ((i * p.slots + k : Nat) : Int), k', acc, ())).getFlat s)
      = fun s => if s.val = off + k then 1 else 0 := by
  have hm : Int.tmod ((i * p.slots + k : Nat) : Int) (p.slots : Int) = (k : Int) :=
    Rel.Lemmas.encSlot_tmod (I := Nat) id p.slots i k hk
  funext s
  unfold oneSeedE
  simp only [Expr.eval, SmallTensor.Lemmas.getFlat_ofFlat, Cmp.evalInt, Env.get, IBin.eval, hm]
  by_cases hq : s.val = off + k
  · rw [ite_eq_left hq, hq]
    have : (((off : Nat) : Int) + ((k : Nat) : Int) == (((off + k : Nat) : Nat) : Int)) = true := by
      rw [beq_iff_eq]
      push_cast
      rfl
    rw [this]
    rfl
  · have hne : ((off : Nat) : Int) + ((k : Nat) : Int) ≠ ((s.val : Nat) : Int) := fun e => hq (by omega)
    rw [ite_eq_right hq, beq_eq_false_iff_ne.mpr hne]
    rfl

/-- **The statement of a backward slot that names the pair `(i, k)`**, run at the source `j` from the position
`i * p.slots + k`: the accumulator gains the cotangent of the slot `off + k` of the item `i`: the sum over the
outputs of the derivative of the output of the local function of the item `i`, at its slot values, in the
direction of the slot, times the cotangent of the output. The other locals stay. -/
theorem oneItem_eval (p : AccessPattern K.base) (off r : Nat) (rules : List PrimRule) (acts : Nat → Bool)
    (hr : ∀ r ∈ rules, r.Correct) (hcl : K.closed rules acts = true) (params : Env R K.params)
    (w dx : BufView R .real) (X : Bufs R K.xTys) (B : Bufs R K.bufs) (j : Nat) (od odI : List Nat) (i k : Nat)
    (hk : k < p.slots) (hlen : odI.length = r) (hw : ∀ a, a < r → w.dims.getD a 1 = odI.getD a 1)
    (hs : K.SmoothAt rules acts (K.bctx params B i odI) (K.slotVals (K.bctx params B i odI) X))
    (φ' : Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R)
    (hφ : ∀ q, HasFDerivAt (fun p => K.localFn (K.bctx params B i odI) p q) (φ' q)
      (fun s => (K.slotVals (K.bctx params B i odI) X).getFlat s))
    (k' : Int) (acc : R) :
    (K.oneItem p off r rules acts).eval (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre))
        (((i * p.slots + k : Nat) : Int), k', acc, ())
      = (((i * p.slots + k : Nat) : Int), k',
          acc + ∑ q : Fin (h(K.outs)).numel,
            φ' q (fun s => if s.val = off + k then 1 else 0) * w.read ((K.outs * i + q.val : Nat) : Int), ()) := by
  have hV : ∀ a b : SmallTensor R h(K.slots),
      ((K.slotE K.onePre (fun x => .there (.there x)) (Δ := [])).subst
        (K.oneSubst p r (Δ := .vec K.slots :: .vec K.slots :: oneCtx) (.there (.there .here)))).eval
        (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre))
        (a, b, ((i * p.slots + k : Nat) : Int), k', acc, ())
        = K.slotVals (K.bctx params B i odI) X := fun a b =>
    (Expr.Lemmas.eval_subst (oneSubst_agree K p r params w dx X B j od odI i k hk hlen hw
      (Δ := .vec K.slots :: .vec K.slots :: oneCtx) (.there (.there .here))
      (a, b, ((i * p.slots + k : Nat) : Int), k', acc, ()) rfl) (Γ := []) () _).trans
      (eval_slotE K K.onePre (fun x => .there (.there x)) (Δ := []) (K.bctx params B i odI)
        ((w, dx, X) : Bufs R K.onePre) X (fun _ => rfl) ())
  unfold oneItem
  simp only [Stmt.eval]
  rw [hV]
  refine (oneCore_eval K p r rules acts hr hcl params w dx X B j od odI i k hk hlen hw _ hs φ' hφ _ _ _
    (fun q => NumLean.KernelLang.Lemmas.getFlat_const _ q) _ _ k' acc).trans ?_
  rw [eval_oneSeedE K p off _ i k hk]

/-- **A round of the loop over the backward slots** of the source `jj`, for a backward slot `k'` of it: the
accumulator gains the backward term of the relation whose value at a pair `(i, k)` is the cotangent of the slot
`off + k` of the item `i` (zero for nothing). -/
theorem oneLoop_eval {I J : Type} (p : AccessPattern K.base) (off r : Nat) (rules : List PrimRule)
    (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct) (hcl : K.closed rules acts = true) (params : Env R K.params)
    (w dx : BufView R .real) (X : Bufs R K.xTys) (B : Bufs R K.bufs) (j : Nat) (od odI : List Nat)
    (rel : KernelLang.Rel I J) (encI : I → Nat) (encJ : J → Nat) (jj : J) (hj : j = encJ jj)
    (hC : p.Computes rel encI encJ (K.bctx params B j od))
    (hlen : odI.length = r) (hw : ∀ a, a < r → w.dims.getD a 1 = odI.getD a 1)
    (hs : ∀ i : I, K.SmoothAt rules acts (K.bctx params B (encI i) odI)
      (K.slotVals (K.bctx params B (encI i) odI) X))
    (φ' : I → Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R)
    (hφ : ∀ i q, HasFDerivAt (fun p => K.localFn (K.bctx params B (encI i) odI) p q) (φ' i q)
      (fun s => (K.slotVals (K.bctx params B (encI i) odI) X).getFlat s))
    (k' : Nat) (hk' : k' < rel.bcount jj) (acc : R) :
    ((K.oneLoop p off r rules acts).eval (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre))
        ((k' : Int), acc, ())).2
      = (acc + rel.bterm (fun i k _ => ∑ q : Fin (h(K.outs)).numel,
          φ' i q (fun s => if s.val = off + k then 1 else 0)
            * w.read ((K.outs * encI i + q.val : Nat) : Int)) jj k', ()) := by
  have hag := wk_agree K K.onePre (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre)
  have hC' := AccessPattern.Lemmas.Computes.lift hC hag
  have hbw := hC'.eval_bwd (Γ := [.int, .real]) ((k' : Int), acc, ()) .gid (.var .here) jj k'
    (by show ((j : Nat) : Int) = _; rw [hj]) rfl hk'
  unfold oneLoop
  simp only [Stmt.eval]
  rw [show ((p.lift (K.wk K.onePre)).bwd (Γ := [.int, .real]) .gid (.var .here)).eval
      (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre)) ((k' : Int), acc, ())
        = Rel.encSlot encI p.slots (rel.bwd jj k') from hbw]
  unfold Rel.bterm
  cases hb : rel.bwd jj k' with
  | none =>
    show (acc, ()) = _
    exact congrArg (fun t : R => ((t, ()) : Env R [.real])) (add_zero acc).symm
  | some ik =>
    obtain ⟨i, k⟩ := ik
    have hk : k < p.slots := AccessPattern.Lemmas.Computes.slot_lt hC hk' hb
    have hc : Cmp.evalInt .le (0 : Int) ((encI i * p.slots + k : Nat) : Int) = true :=
      decide_eq_true (Int.natCast_nonneg _)
    show (bif Cmp.evalInt .le (0 : Int) ((encI i * p.slots + k : Nat) : Int) then
        (K.oneItem p off r rules acts).eval (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre))
          (((encI i * p.slots + k : Nat) : Int), (k' : Int), acc, ())
      else _).2.2 = _
    rw [hc, Bool.cond_true, oneItem_eval K p off r rules acts hr hcl params w dx X B j od odI (encI i) k hk hlen hw
      (hs i) (φ' i) (hφ i) k' acc]

/-- **What the item `j` of the one-launch program returns**: `dx[j]` plus, over the backward slots of the
source, the cotangents of the slots that they name: for the pair `(i, k)`, the sum over the outputs of the
derivative of the output of the local function of the item `i`, at its slot values, in the direction of the slot
`off + k`, times the cotangent of the output (the entry `outs * i + q` of `w`). For a pattern that computes the
relation `rel` at the source, a tensor `w` whose first `r` extents are the extents `odI` of the launch over the
items, and a local function that is smooth at the slot values of every item; `φ'` are its derivatives there. -/
theorem oneK_evalAt {I J : Type} (p : AccessPattern K.base) (off r : Nat) (rules : List PrimRule)
    (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct) (hcl : K.closed rules acts = true) (params : Env R K.params)
    (w dx : BufView R .real) (X : Bufs R K.xTys) (B : Bufs R K.bufs) (j : Nat) (od odI : List Nat)
    (rel : KernelLang.Rel I J) (encI : I → Nat) (encJ : J → Nat) (jj : J) (hj : j = encJ jj)
    (hC : p.Computes rel encI encJ (K.bctx params B j od))
    (hlen : odI.length = r) (hw : ∀ a, a < r → w.dims.getD a 1 = odI.getD a 1)
    (hs : ∀ i : I, K.SmoothAt rules acts (K.bctx params B (encI i) odI)
      (K.slotVals (K.bctx params B (encI i) odI) X))
    (φ' : I → Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R)
    (hφ : ∀ i q, HasFDerivAt (fun p => K.localFn (K.bctx params B (encI i) odI) p q) (φ' i q)
      (fun s => (K.slotVals (K.bctx params B (encI i) odI) X).getFlat s)) :
    (K.oneK p off r rules acts).evalAt params (w, dx, Bufs.append X B) j od
      = dx.read (j : Int) + ∑ k' ∈ Finset.range (rel.bcount jj),
          rel.bterm (fun i k _ => ∑ q : Fin (h(K.outs)).numel,
            φ' i q (fun s => if s.val = off + k then 1 else 0)
              * w.read ((K.outs * encI i + q.val : Nat) : Int)) jj k' := by
  have hag := wk_agree K K.onePre (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre)
  have hC' := AccessPattern.Lemmas.Computes.lift hC hag
  have hb : ((p.lift (K.wk K.onePre)).bcount (Γ := [.real]) .gid).eval
      (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre)) (dx.read (j : Int), ()) = (rel.bcount jj : Int) :=
    hC'.eval_bcount (Γ := [.real]) (dx.read (j : Int), ()) .gid jj (by show ((j : Nat) : Int) = _; rw [hj])
  have hmain : (K.oneK p off r rules acts).evalAt params (w, dx, Bufs.append X B) j od
      = (forLoop (0 : Int) (rel.bcount jj) (fun i (ρ : Env R [.real]) =>
          ((K.oneLoop p off r rules acts).eval (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre))
            (i, ρ)).2) (dx.read (j : Int), ())).1 := by
    show (forLoop (0 : Int)
      (((p.lift (K.wk K.onePre)).bcount (Γ := [.real]) .gid).eval
        (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre)) (dx.read (j : Int), ()) - 0).toNat
      (fun i (ρ : Env R [.real]) =>
        ((K.oneLoop p off r rules acts).eval (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre))
          (i, ρ)).2) (dx.read (j : Int), ())).1 = _
    rw [hb, Int.sub_zero, Int.toNat_natCast]
  have hloop := NumLean.KernelLang.Lemmas.forLoop_inv_count
    (fun (n : Nat) (ρ : Env R [.real]) => ρ = (accSum (dx.read (j : Int))
      (rel.bterm (fun i k _ => ∑ q : Fin (h(K.outs)).numel,
        φ' i q (fun s => if s.val = off + k then 1 else 0)
          * w.read ((K.outs * encI i + q.val : Nat) : Int)) jj) n, ()))
    (0 : Int) (rel.bcount jj) (fun i (ρ : Env R [.real]) =>
      ((K.oneLoop p off r rules acts).eval (K.pctx (K.bctx params B j od) ((w, dx, X) : Bufs R K.onePre))
        (i, ρ)).2) (dx.read (j : Int), ()) rfl (fun k' ρ hk' hρ => by
      subst hρ
      rw [Int.zero_add]
      exact oneLoop_eval K p off r rules acts hr hcl params w dx X B j od odI rel encI encJ jj hj hC hlen hw hs
        φ' hφ k' hk' _)
  rw [hmain, hloop, NumLean.KernelLang.Lemmas.accSum_eq_sum]

/-- The cotangent of a slot, with the direction of the slot written by the positions: beyond the slots of the
item the direction is zero, and so is the cotangent. -/
theorem cotOf_eq_sum {I : Type} {nI : Nat} [IndexType I nI]
    (φ' : I → Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R) (w : BufView R .real) (i : I)
    (s : Nat) :
    K.cotOf φ' w i s = ∑ q : Fin (h(K.outs)).numel, φ' i q (fun s' => if s'.val = s then 1 else 0)
      * w.read ((K.outs * (IndexType.toFin i).val + q.val : Nat) : Int) := by
  unfold cotOf
  by_cases hs : s < (h(K.slots)).numel
  · rw [dite_eq_left hs]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e : (fun s' : Fin (h(K.slots)).numel => if s' = ⟨s, hs⟩ then (1 : R) else 0)
        = fun s' => if s'.val = s then 1 else 0 := funext fun s' => by simp only [Fin.ext_iff]
    rw [e]
  · rw [dite_eq_right hs]
    refine (Finset.sum_eq_zero fun q _ => ?_).symm
    have e : (fun s' : Fin (h(K.slots)).numel => if s'.val = s then (1 : R) else 0) = 0 :=
      funext fun s' => ite_eq_right fun h => absurd (h ▸ s'.isLt) hs
    rw [e, map_zero, zero_mul]

end Deriv

end Lemmas

section Launch

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The one launch of reverse mode** for the input with the pattern `p`, whose slots start at `off`: for every
entry `j` of `dx`, the cotangents of the slots that read `j` are added to `dx[j]`, in the order of the backward
slots, each recomputed from the data of the item that reads `j` (the inputs `xs` and the cotangent `w` of the
outputs): no slot buffer and no launch over the items. `I` is the index type of the items of the forward
launch; the first extents of `w` are those of `I` (`O = I` for one output, `O = I × Fin outs` in general). The
launch stores into the buffer of `dx`; its proposition is proved for every pattern (`Lemmas.oneK_inPlace`). The
number of axes of the items is the size `q.size` of the rank of `I`, so that the program is a closed term at a
call with a given index type, and its kernel object `obj` is built once by the compiled code. -/
def pullOne (p : AccessPattern K.base) (off : Nat) (rules : List PrimRule) (acts : Nat → Bool)
    (params : Env R K.params) (bufs : Ins R K.bufs) (xs : Ins R K.xTys) {O : Type} {nO : Nat} {qO : Rank}
    {shO : Shape qO} [IndexType O nO] [TensorIndexType O nO qO shO] (w : Tensor R O) {J : Type} {nJ : Nat}
    {qJ : Rank} {shJ : Shape qJ} [IndexType J nJ] [TensorIndexType J nJ qJ shJ] (dx : Tensor R J) (I : Type)
    {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh]
    (obj : Kernel := (K.oneK p off q.size rules acts).toKernel)
    (hobj : obj = (K.oneK p off q.size rules acts).toKernel := by rfl) : Tensor R J :=
  ((K.oneK p off q.size rules acts).runInPlace params
    (AnyBuf.ofTensor w, AnyBuf.ofTensor dx, Ins.append xs bufs) (.there .here)
    (Lemmas.oneK_inPlace K p off _ rules acts _ _ _ _) obj hobj).reindex (I := Fin nJ) (J := J) rfl

namespace Lemmas

/-- **An entry of the one launch**: what the item of the source returns, computed from the contents of the
buffers before the launch. -/
theorem getElem_pullOne (p : AccessPattern K.base) (off : Nat) (rules : List PrimRule) (acts : Nat → Bool)
    (params : Env R K.params) (bufs : Ins R K.bufs) (xs : Ins R K.xTys) {O : Type} {nO : Nat} {qO : Rank}
    {shO : Shape qO} [IndexType O nO] [TensorIndexType O nO qO shO] (w : Tensor R O) {J : Type} {nJ : Nat}
    {qJ : Rank} {shJ : Shape qJ} [IndexType J nJ] [TensorIndexType J nJ qJ shJ] (dx : Tensor R J) (I : Type)
    {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh] (j : J) :
    (K.pullOne p off rules acts params bufs xs w dx I)[j]
      = (K.oneK p off q.size rules acts).evalAt params
          ((AnyBuf.ofTensor w).view, (AnyBuf.ofTensor dx).view,
            Bufs.append (Ins.views K.xTys xs) (Ins.views K.bufs bufs)) (IndexType.toFin j).val [nJ] := by
  refine (ElemKernel.Lemmas.getElem_runInPlace (K.oneK p off q.size rules acts) params
    (AnyBuf.ofTensor w, AnyBuf.ofTensor dx, Ins.append xs bufs) (.there .here)
    (oneK_inPlace K p off _ rules acts _ _ _ _) (IndexType.toFin j)).trans ?_
  show (K.oneK p off q.size rules acts).evalAt params
    ((AnyBuf.ofTensor w).view, (AnyBuf.ofTensor dx).view, Ins.views (K.xTys ++ K.bufs) (Ins.append xs bufs))
    (IndexType.toFin j).val [nJ] = _
  rw [Ins.Lemmas.views_append]

end Lemmas

end Launch

namespace Lemmas

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [KernelOps R]

attribute [local instance] nnfOfOps

/-- **An entry of the one launch**, for a pattern that computes the relation `rel` with its transpose (the
items and the sources numbered row-major), a local function that is smooth at the slot values of every item, and
a tensor `w` whose first extents are those of the index type `I` of the items: `dx[j]` plus the cotangents of
the slots that the backward slots of `j` name (`K.cotOf`: the derivatives `φ'` of the outputs of the item in the
direction of the slot, times the cotangents of the outputs). What launch A followed by launch B computes
(`getElem_gather_sum`, `slotCot_evalAt`), in one launch. -/
theorem getElem_pullOne_sum (p : AccessPattern K.base) (off : Nat) (rules : List PrimRule) (acts : Nat → Bool)
    (hr : ∀ r ∈ rules, r.Correct) (hcl : K.closed rules acts = true) (params : Env R K.params)
    (bufs : Ins R K.bufs) (xs : Ins R K.xTys) {O : Type} {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO]
    [TensorIndexType O nO qO shO] (w : Tensor R O) {J : Type} {nJ : Nat} {qJ : Rank} {shJ : Shape qJ}
    [IndexType J nJ] [TensorIndexType J nJ qJ shJ] (dx : Tensor R J) (I : Type) {nI : Nat} [IndexType I nI]
    {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh]
    (hO : ∀ k, k < sh.toList.length → shO.toList.getD k 1 = sh.toList.getD k 1)
    (hS : K.SmoothRun rules acts params bufs xs I) (rel : KernelLang.Rel I J)
    (hC : ∀ (i : Nat) (od : List Nat), p.Computes rel (fun i : I => (IndexType.toFin i).val)
      (fun j : J => (IndexType.toFin j).val) (K.bctx params (Ins.views K.bufs bufs) i od))
    (φ' : I → Fin (h(K.outs)).numel → (Fin (h(K.slots)).numel → R) →L[R] R)
    (hφ : ∀ (i : I) (q : Fin (h(K.outs)).numel),
      HasFDerivAt (fun p => K.localFn (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin i).val sh.toList) p q)
        (φ' i q) (fun s => (K.slotVals (K.bctx params (Ins.views K.bufs bufs) (IndexType.toFin i).val sh.toList)
          (Ins.views K.xTys xs)).getFlat s)) (j : J) :
    (K.pullOne p off rules acts params bufs xs w dx I)[j]
      = dx[j] + ∑ k' ∈ Finset.range (rel.bcount j),
          rel.bterm (fun i k _ => K.cotOf φ' (AnyBuf.ofTensor w).view i (off + k)) j k' := by
  rw [getElem_pullOne, oneK_evalAt K p off _ rules acts hr hcl params _ _ _ _ _ [nJ] sh.toList rel
    (fun i : I => (IndexType.toFin i).val) (fun j : J => (IndexType.toFin j).val) j rfl (hC _ _) (HTuple.Lemmas.length_toList sh)
    (fun a ha => by
      rw [AnyBuf.Lemmas.view_dims]
      exact hO a (by rw [HTuple.Lemmas.length_toList]; exact ha)) (fun i => hS i) φ' hφ,
    AnyBuf.Lemmas.read_ofTensor_toFin dx j]
  simp only [cotOf_eq_sum]

variable [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

/-- **The one launch accumulates**: into a cotangent `dx` it gives `dx` plus what it gives into zero. -/
theorem pullOne_add (p : AccessPattern K.base) (off : Nat) (rules : List PrimRule) (acts : Nat → Bool)
    (hr : ∀ r ∈ rules, r.Correct) (hcl : K.closed rules acts = true) (params : Env R K.params)
    (bufs : Ins R K.bufs) (xs : Ins R K.xTys) {O : Type} {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO]
    [TensorIndexType O nO qO shO] (w : Tensor R O) {J : Type} {nJ : Nat} {qJ : Rank} {shJ : Shape qJ}
    [IndexType J nJ] [TensorIndexType J nJ qJ shJ] (dx : Tensor R J) (I : Type) {nI : Nat} [IndexType I nI]
    {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh]
    (hO : ∀ k, k < sh.toList.length → shO.toList.getD k 1 = sh.toList.getD k 1)
    (hS : K.SmoothRun rules acts params bufs xs I) (rel : KernelLang.Rel I J)
    (hC : ∀ (i : Nat) (od : List Nat), p.Computes rel (fun i : I => (IndexType.toFin i).val)
      (fun j : J => (IndexType.toFin j).val) (K.bctx params (Ins.views K.bufs bufs) i od)) :
    K.pullOne p off rules acts params bufs xs w dx I
      = dx + K.pullOne p off rules acts params bufs xs w 0 I := by
  choose φ' hφ using fun i : I => localFn_hasFDerivAt K rules acts hr hcl _ _ (hS i)
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_add,
    getElem_pullOne_sum K p off rules acts hr hcl params bufs xs w dx I hO hS rel hC φ' hφ j,
    getElem_pullOne_sum K p off rules acts hr hcl params bufs xs w 0 I hO hS rel hC φ' hφ j,
    Tensor.Lemmas.getElem_zero, zero_add]

/-- **Reverse mode of a launch that reads its inputs through access patterns, one input at a time, in one
launch.** The statement of `hasAdjoint_tanRun` with the pullback computed by the one launch `K.pullOne` over the
entries of the input, from zero: for the input number `a`, whose pattern `p` computes a relation `rel` with its
transpose, and tangents `D dx` of the inputs that are the tensor `dx` at that input and zero at the others. The
first extents of the tensor of the outputs are those of the index type of the items (`hO`: by `rfl` for
`O = I` and for `O = I × Fin outs`). -/
theorem hasAdjoint_tanRun_one (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (params : Env R K.params) (bufs : Ins R K.bufs) (xs : Ins R K.xTys)
    (I : Type) {nI : Nat} [IndexType I nI] {q : Rank} {sh : Shape q} [TensorIndexType I nI q sh] (O : Type)
    {nO : Nat} {qO : Rank} {shO : Shape qO} [IndexType O nO] [TensorIndexType O nO qO shO] (h : nI * K.outs = nO)
    (hO : ∀ k, k < sh.toList.length → shO.toList.getD k 1 = sh.toList.getD k 1)
    (hS : K.SmoothRun rules acts params bufs xs I)
    {a : Nat} {p : AccessPattern K.base} {x : Var K.xTys .real} (ha : K.inputs[a]? = some (p, x))
    {J : Type} {nJ : Nat} {qJ : Rank} {shJ : Shape qJ} [IndexType J nJ] [TensorIndexType J nJ qJ shJ]
    (rel : KernelLang.Rel I J)
    (hC : ∀ (i : Nat) (od : List Nat), p.Computes rel (fun i : I => (IndexType.toFin i).val)
      (fun j : J => (IndexType.toFin j).val) (K.bctx params (Ins.views K.bufs bufs) i od))
    (D : Tensor R J → Ins R K.xTys) (hD : ∀ dx, InsOnly x (D dx) (AnyBuf.ofTensor dx).view) :
    letI := rclikeOfOps R
    _root_.HasAdjoint R (fun dx : Tensor R J => K.tanRun rules acts params bufs xs (D dx) I O h)
      (fun w : Tensor R O => K.pullOne p (K.off a) rules acts params bufs xs w 0 I) := by
  refine hasAdjoint_tanRun_of_cot K rules acts hr hcl params bufs xs I O h hS ha rel hC D hD _ fun w φ' hφ j => ?_
  rw [getElem_pullOne_sum K p (K.off a) rules acts hr hcl params bufs xs w 0 I hO hS rel hC φ' hφ j,
    Tensor.Lemmas.getElem_zero, zero_add]

end Lemmas

end PatternKernel

end NumLean.KernelLang
