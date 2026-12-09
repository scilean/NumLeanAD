/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.ProgCorrect

/-!
# The derivative program computes the derivative

`Kernel.Lemmas.fwd_stores`: **the theorem of forward mode**, in every model `R` with the lawful classes (`ROps R`,
`ToReal R`, `LawfulROps R`). Take a work-group program `k`, the flags of the
parameters and of the buffers to differentiate, and a family of inputs: parameters and buffers that are functions
of a point `p` of any normed space. If the inputs of the derivative program `k.fwd` are the inputs at `p₀` and
their tangents in a direction `dp`, and the inputs that are not flagged are constant near `p₀` (`VMap.Rel`,
`VMap.BufsRel` through the maps of the flags), and the launch at
`p₀` meets no point without a derivative at a value that is differentiated (`Kernel.Smooth`), then the stores of the launch of `k.fwd` are the
stores of the launch of `k` at `p₀`, each followed by the store of its tangent (`WritesRel`).

`WritesRel.run` reads this at an output: the output of reals `b` of `k` after the launch, as a function of `p`,
has a Fréchet derivative at `p₀` in every entry, and its value in the direction `dp` is the entry of the tangent
output of `k.fwd` (`Kernel.Lemmas.fwd_run`).
-/

@[expose] public section

open Filter Topology

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

attribute [local instance] nnfOfOps

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace R P] {p₀ dp : P}
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-! ### The maps of the flags are well formed -/

namespace VMap

variable {Γ Γ' : List Ty}

theorem Wf.id_nil : (VMap.id : VMap [] []).Wf where
  prim_inj v := by cases v
  tan_ne_prim v := by cases v
  tan_inj v := by cases v

theorem Wf.cons {m : VMap Γ Γ'} (h : m.Wf) (τ : Ty) : (m.cons (allActive 0 && τ.isDiff) τ).Wf := by
  cases hτ : τ.isDiff with
  | true => exact h.dual τ
  | false => exact h.keep τ

/-- With every position marked, the map is well formed. -/
theorem Wf.ofMask_allActive : ∀ Γ : List Ty, (VMap.ofMask allActive Γ).Wf
  | [] => Wf.id_nil
  | τ :: Γ => (Wf.ofMask_allActive Γ).cons τ

theorem Full.dual {m : VMap Γ Γ'} (h : m.Full) (σ : Ty) : (m.dual σ).Full := by
  intro τ v e
  cases v with
  | here => simp [VMap.dual] at e
  | there v =>
    simp only [VMap.dual, Option.map_eq_none_iff] at e
    exact h v e

theorem Full.keep {m : VMap Γ Γ'} (h : m.Full) {σ : Ty} (hσ : σ.isDiff = false) : (m.keep σ).Full := by
  intro τ v e
  cases v with
  | here => exact hσ
  | there v =>
    simp only [VMap.keep, Option.map_eq_none_iff] at e
    exact h v e

theorem Full.cons {m : VMap Γ Γ'} (h : m.Full) (τ : Ty) : (m.cons (allActive 0 && τ.isDiff) τ).Full := by
  cases hτ : τ.isDiff with
  | true => exact h.dual τ
  | false => exact h.keep hτ

/-- With every position marked, every entry of a type that carries a derivative has a tangent. -/
theorem Full.ofMask_allActive : ∀ Γ : List Ty, (VMap.ofMask allActive Γ).Full
  | [] => fun v _ => by cases v
  | τ :: Γ => Full.cons (Full.ofMask_allActive Γ) τ

theorem counters_ty : ∀ {n : Nat} {τ : Ty}, Var (counters n) τ → τ.isDiff = false
  | _ + 1, _, .here => rfl
  | _ + 1, _, .there v => counters_ty v

/-- Nothing to differentiate among integers. -/
theorem Wf.id_counters (n : Nat) : (VMap.id : VMap (counters n) (counters n)).Wf where
  prim_inj _ _ e := e
  tan_ne_prim _ _ _ e := by simp [VMap.id] at e
  tan_inj _ _ _ _ e := by simp [VMap.id] at e

/-- An environment that does not depend on the point. -/
theorem Rel.id_const (ρ : Env R Γ) : (VMap.id : VMap Γ Γ).Rel p₀ dp (fun _ => ρ) ρ where
  prim _ := rfl
  tan _ := Eventually.of_forall fun _ => rfl

variable {m : VMap Γ Γ'} {B : P → Bufs R Γ} {B' : Bufs R Γ'}

/-- No buffers. -/
theorem BufsRel.nil : VMap.BufsRel (R := R) (Rt := Rt) p₀ dp (VMap.id : VMap [] []) (fun _ => ()) () where
  size b := by cases b
  dims b := by cases b
  prim b := by cases b
  tsize b := by cases b
  tan b := by cases b

/-- **A buffer that is differentiated**, before the others: the family of views `bv`, its view `bv'` at the
point and the view `dbv'` of the tangents of its elements. -/
theorem BufsRel.dual (h : m.BufsRel p₀ dp B B') {τ : Ty} {bv : P → BufView R τ} {bv' dbv' : BufView R τ}
    (hsize : ∀ᶠ p in 𝓝 p₀, (bv p).size = bv'.size) (hdims : ∀ᶠ p in 𝓝 p₀, (bv p).dims = bv'.dims)
    (hprim : ∀ j, j < bv'.size → bv'.get j = (bv p₀).get j) (htsize : dbv'.size = bv'.size)
    (htan : ∀ j, j < bv'.size → TyRel p₀ dp τ (fun p => (bv p).get j) (dbv'.get j)) :
    (m.dual τ).BufsRel p₀ dp (fun p => (bv p, B p)) (bv', dbv', B') where
  size b := by
    cases b with
    | here => exact hsize
    | there b => exact h.size b
  dims b := by
    cases b with
    | here => exact hdims
    | there b => exact h.dims b
  prim b j hj := by
    cases b with
    | here => exact hprim j hj
    | there b => exact h.prim b j hj
  tsize b db hb := by
    cases b with
    | here => simp only [VMap.dual, Option.some.injEq] at hb; subst hb; exact htsize
    | there b =>
      simp only [VMap.dual, Option.map_eq_some_iff] at hb
      obtain ⟨u, hu, rfl⟩ := hb
      exact h.tsize b u hu
  tan b j hj := by
    cases b with
    | here => exact htan j hj
    | there b =>
      have := h.tan b j hj
      unfold TanBufRel at this ⊢
      simp only [VMap.dual]
      cases ht : m.tan b with
      | some db => rw [ht] at this; exact this
      | none => rw [ht] at this; exact this

/-- **A buffer that is not differentiated**, before the others: it does not depend on the point. -/
theorem BufsRel.keep_const (h : m.BufsRel p₀ dp B B') {τ : Ty} (bv : BufView R τ) :
    (m.keep τ).BufsRel p₀ dp (fun p => (bv, B p)) (bv, B') where
  size b := by
    cases b with
    | here => exact .of_forall fun _ => rfl
    | there b => exact h.size b
  dims b := by
    cases b with
    | here => exact .of_forall fun _ => rfl
    | there b => exact h.dims b
  prim b j hj := by
    cases b with
    | here => rfl
    | there b => exact h.prim b j hj
  tsize b db hb := by
    cases b with
    | here => simp [VMap.keep] at hb
    | there b =>
      simp only [VMap.keep, Option.map_eq_some_iff] at hb
      obtain ⟨u, hu, rfl⟩ := hb
      exact h.tsize b u hu
  tan b j hj := by
    cases b with
    | here => exact Eventually.of_forall fun _ => rfl
    | there b =>
      have := h.tan b j hj
      unfold TanBufRel at this ⊢
      simp only [VMap.keep]
      cases ht : m.tan b with
      | some db => rw [ht] at this; exact this
      | none => rw [ht] at this; exact this

/-- A shared array of zeros and its tangent array of zeros, before the others. -/
theorem BufsRel.dual_zero (h : m.BufsRel p₀ dp B B') (τ : Ty) (n : Nat) :
    (m.dual τ).BufsRel p₀ dp (fun p => (({ size := n, get := fun _ => τ.zero } : BufView R τ), B p))
      (({ size := n, get := fun _ => τ.zero } : BufView R τ),
        ({ size := n, get := fun _ => τ.zero } : BufView R τ), B') :=
  h.dual (.of_forall fun _ => rfl) (.of_forall fun _ => rfl) (fun _ _ => rfl) rfl (fun _ _ => TyRel.const _)

/-- A shared array of zeros without a tangent array, before the others. -/
theorem BufsRel.keep_zero (h : m.BufsRel p₀ dp B B') (τ : Ty) (n : Nat) :
    (m.keep τ).BufsRel p₀ dp (fun p => (({ size := n, get := fun _ => τ.zero } : BufView R τ), B p))
      (({ size := n, get := fun _ => τ.zero } : BufView R τ), B') :=
  h.keep_const _

/-- **The shared arrays before the first step**: zeros, and zeros for their tangents. -/
theorem BufsRel.zerosN : ∀ (shared : List Ty) (sharedSizes : List Nat),
    (VMap.ofMask allActive shared).BufsRel p₀ dp (fun _ => (Bufs.zerosN shared sharedSizes : Bufs R shared))
      (Bufs.zerosN (dualList allActive shared) (dualSizes allActive shared sharedSizes))
  | [], _ =>
    { size := fun b => by cases b
      dims := fun b => by cases b
      prim := fun b => by cases b
      tsize := fun b => by cases b
      tan := fun b => by cases b }
  | τ :: shared, sharedSizes => by
    have ih : (VMap.ofMask allActive shared).BufsRel p₀ dp
        (fun _ => (Bufs.zerosN shared sharedSizes.tail : Bufs R shared))
        (Bufs.zerosN (dualList allActive shared) (dualSizes allActive shared sharedSizes.tail)) :=
      BufsRel.zerosN shared sharedSizes.tail
    cases τ with
    | real => exact ih.dual_zero .real (sharedSizes.headD 0)
    | arr s => exact ih.dual_zero (.arr s) (sharedSizes.headD 0)
    | int => exact ih.keep_zero .int (sharedSizes.headD 0)
    | bool => exact ih.keep_zero .bool (sharedSizes.headD 0)
    | uint b => exact ih.keep_zero (.uint b) (sharedSizes.headD 0)
    | iarr s => exact ih.keep_zero (.iarr s) (sharedSizes.headD 0)

end VMap

/-! ### An output after the stores -/

omit [ROps R] [ToReal R] [LawfulROps R] in
/-- The stores of scalars of a store depend on its target only through "it is the buffer number `j`". -/
theorem Write.scalarsAt_congr {O O' : List Ty} {j j' : Nat} {τ : Ty} (t : Var O τ) (t' : Var O' τ)
    (h : t.idx = j ↔ t'.idx = j') (i : Int) (v : τ.denote R) :
    Write.scalarsAt j ({ target := t, idx := i, val := v } : Write R O) =
      Write.scalarsAt j' ({ target := t', idx := i, val := v } : Write R O') := by
  cases τ <;> simp only [Write.scalarsAt, h]

/-- One store and the store of its tangent. -/
theorem HasTan.store {f : P → Nat → R} {df : Nat → R} (hf : ∀ j, HasTan p₀ dp (fun q => f q j) (df j)) (m : Nat)
    (i : Int) {x : P → R} {dx : R} (hx : HasTan p₀ dp x dx) (j : Nat) :
    HasTan p₀ dp (fun q => Stores.store m (f q) (i, x q) j) (Stores.store m df (i, dx) j) := by
  unfold Stores.store
  by_cases hin : Stores.InB m i
  · simp only [hin, ite_true, Function.update_apply]
    by_cases hj : j = i.toNat
    · simpa only [hj, ite_true] using hx
    · simpa only [hj, ite_false] using hf j
  · simpa only [hin, ite_false] using hf j

/-- **An output of reals after the stores, and its tangent output.** Along a family of lists of stores that the
stores of the derivative program follow, and from initial contents with their tangents: the output `b` of the
derivative program holds the output of the family at the point, and its tangent output `db` holds, in every
entry, the derivative of that entry in the direction `dp`. The stores to an output are its stores of scalars
(`Write.scalarsAt`); an output of reals receives stores of reals only. -/
theorem WritesRel.run {O O' : List Ty} {mo : VMap O O'} (hmo : mo.Wf) {ws : P → List (Write R O)}
    {ws' : List (Write R O')} (h : WritesRel p₀ dp mo ws ws') (b : Var O .real) (db : Var O' .real)
    (hdb : mo.tan b = some db) (m : Nat) :
    ∀ (f : P → Nat → R) (df : Nat → R), (∀ j, HasTan p₀ dp (fun q => f q j) (df j)) → ∀ j,
      Stores.run m (ws'.flatMap (Write.scalarsAt (mo.prim b).idx)) (f p₀) j =
        Stores.run m ((ws p₀).flatMap (Write.scalarsAt b.idx)) (f p₀) j ∧
      HasTan p₀ dp (fun q => Stores.run m ((ws q).flatMap (Write.scalarsAt b.idx)) (f q) j)
        (Stores.run m (ws'.flatMap (Write.scalarsAt db.idx)) df j) := by
  induction h with
  | nil hnil =>
    intro f df hf j
    have e0 := hnil.self_of_nhds
    refine ⟨by rw [e0]; rfl, ?_⟩
    exact HasTan.congr (g := fun q => f q j) (hnil.mono fun q hq => by simp only [hq]; rfl) (hf j)
  | @consT σ c dc hc i x dx ws rest rest' hcons hx hr ih =>
    intro f df hf j
    have e0 := hcons.self_of_nhds
    by_cases hcb : c.idx = b.idx
    · obtain ⟨hty, e⟩ := Var.Lemmas.eq_of_idx c b hcb
      cases hty
      subst e
      obtain rfl : dc = db := Option.some.inj (hc.symm.trans hdb)
      have hx' : HasTan p₀ dp x dx := hx
      obtain ⟨ih1, ih2⟩ := ih (fun q => Stores.store m (f q) (i, x q)) (Stores.store m df (i, dx))
        (fun j => HasTan.store hf m i hx' j) j
      have n1 : dc.idx ≠ (mo.prim c).idx := hmo.tan_ne_prim c dc c hc
      refine ⟨?_, ?_⟩
      · rw [e0]
        simp only [List.flatMap_cons, Write.Lemmas.scalarsAt_real, ite_true, n1, ite_false, List.nil_append,
          List.singleton_append, Stores.Lemmas.run_cons]
        exact ih1
      · refine HasTan.congr
          (g := fun q => Stores.run m ((rest q).flatMap (Write.scalarsAt c.idx)) (Stores.store m (f q) (i, x q)) j)
          (hcons.mono fun q hq => by
            simp only [hq, List.flatMap_cons, Write.Lemmas.scalarsAt_real, ite_true, List.singleton_append,
              Stores.Lemmas.run_cons]) ?_
        simp only [List.flatMap_cons, Write.Lemmas.scalarsAt_real, n1.symm, ite_false, ite_true, List.nil_append,
          List.singleton_append, Stores.Lemmas.run_cons]
        exact ih2
    · -- a store to another output: no store of the derivative program reaches `b` or `db`
      have h1 : ∀ y : σ.denote R, Write.scalarsAt b.idx ({ target := c, idx := i, val := y } : Write R O) = [] :=
        fun y => Write.Lemmas.scalarsAt_of_idx_ne _ _ hcb
      have h2 : ∀ y : σ.denote R,
          Write.scalarsAt (mo.prim b).idx ({ target := mo.prim c, idx := i, val := y } : Write R O') = [] :=
        fun y => Write.Lemmas.scalarsAt_of_idx_ne _ _ fun e => hcb (hmo.prim_inj c b e)
      have h3 : ∀ y : σ.denote R,
          Write.scalarsAt (mo.prim b).idx ({ target := dc, idx := i, val := y } : Write R O') = [] :=
        fun y => Write.Lemmas.scalarsAt_of_idx_ne _ _ (hmo.tan_ne_prim c dc b hc)
      have h4 : ∀ y : σ.denote R,
          Write.scalarsAt db.idx ({ target := mo.prim c, idx := i, val := y } : Write R O') = [] :=
        fun y => Write.Lemmas.scalarsAt_of_idx_ne _ _ (hmo.tan_ne_prim b db c hdb).symm
      have h5 : ∀ y : σ.denote R, Write.scalarsAt db.idx ({ target := dc, idx := i, val := y } : Write R O') = [] :=
        fun y => Write.Lemmas.scalarsAt_of_idx_ne _ _ fun e => hcb (hmo.tan_inj c dc b db hc hdb e)
      obtain ⟨ih1, ih2⟩ := ih f df hf j
      refine ⟨?_, ?_⟩
      · rw [e0]
        simp only [List.flatMap_cons, h1, h2, h3, List.nil_append]
        exact ih1
      · refine HasTan.congr (g := fun q => Stores.run m ((rest q).flatMap (Write.scalarsAt b.idx)) (f q) j)
          (hcons.mono fun q hq => by simp only [hq, List.flatMap_cons, h1, List.nil_append]) ?_
        simp only [List.flatMap_cons, h4, h5, List.nil_append]
        exact ih2
  | @consN σ c hc i x dx ws rest rest' hcons hx hr ih =>
    intro f df hf j
    have e0 := hcons.self_of_nhds
    have hcb : c.idx ≠ b.idx := fun hcb => by
      obtain ⟨hty, e⟩ := Var.Lemmas.eq_of_idx c b hcb
      cases hty
      subst e
      exact absurd (hc.symm.trans hdb) (by simp)
    have h1 : ∀ y : σ.denote R, Write.scalarsAt b.idx ({ target := c, idx := i, val := y } : Write R O) = [] :=
      fun y => Write.Lemmas.scalarsAt_of_idx_ne _ _ hcb
    have h2 : ∀ y : σ.denote R,
        Write.scalarsAt (mo.prim b).idx ({ target := mo.prim c, idx := i, val := y } : Write R O') = [] :=
      fun y => Write.Lemmas.scalarsAt_of_idx_ne _ _ fun e => hcb (hmo.prim_inj c b e)
    have h4 : ∀ y : σ.denote R,
        Write.scalarsAt db.idx ({ target := mo.prim c, idx := i, val := y } : Write R O') = [] :=
      fun y => Write.Lemmas.scalarsAt_of_idx_ne _ _ (hmo.tan_ne_prim b db c hdb).symm
    obtain ⟨ih1, ih2⟩ := ih f df hf j
    refine ⟨?_, ?_⟩
    · rw [e0]
      simp only [List.flatMap_cons, h1, h2, List.nil_append]
      exact ih1
    · refine HasTan.congr (g := fun q => Stores.run m ((rest q).flatMap (Write.scalarsAt b.idx)) (f q) j)
        (hcons.mono fun q hq => by simp only [hq, List.flatMap_cons, h1, List.nil_append]) ?_
      simp only [List.flatMap_cons, h4, List.nil_append]
      exact ih2

/-! ### The launch -/

namespace Kernel.Lemmas

variable (k : Kernel) (pa ba : List Bool) (rules : List PrimRule) (acts : Nat → Bool)
  {params : P → Env R k.sig.params} {bufs : P → Bufs R k.sig.bufs}
  {params' : Env R (k.fwd pa ba rules acts).sig.params} {bufs' : Bufs R (k.fwd pa ba rules acts).sig.bufs}

/-- The stores of one group. -/
theorem fwd_evalGroup (hr : ∀ r ∈ rules, r.Correct) (hcl : k.Closed pa ba rules acts = true)
    (hp : (VMap.ofMask (maskOf pa) k.sig.params).Rel p₀ dp params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsRel p₀ dp bufs bufs') (gdims : List Nat) (g : Nat)
    (hs : k.body.Smooth (k.amap pa ba rules) acts (VMap.ofMask allActive k.shared) k.groupSize gdims
      (params p₀) (bufs p₀) g VMap.id () k.initState) :
    WritesRel p₀ dp (VMap.ofMask allActive k.sig.outs) (fun q => k.evalGroup (params q) (bufs q) gdims g)
      ((k.fwd pa ba rules acts).evalGroup params' bufs' gdims g) := by
  have hinit : StRel p₀ dp (VMap.ofMask allActive k.shared) (VMap.ofMask allActive k.sig.outs)
      (VMap.id : VMap (counters k.groupAxes.length) (counters k.groupAxes.length))
      (fun _ : P => (k.initState : GroupState R k.shared k.sig.outs k.groupSize _))
      ((k.fwd pa ba rules acts).initState : GroupState R (k.fwd pa ba rules acts).shared (k.fwd pa ba rules acts).sig.outs k.groupSize _) :=
    { sh := VMap.BufsRel.zerosN k.shared k.sharedSizes
      pv := fun _ => VMap.Rel.id_const _
      outs := .nil (.of_forall fun _ => rfl) }
  exact (Prog.fwd_correct (σ := k.amap pa ba rules) (params := params) (bufs := bufs)
    (params' := params') (bufs' := bufs') hr hp hb
    (VMap.Wf.ofMask_allActive k.shared) (VMap.Full.ofMask_allActive k.shared) acts k.groupSize gdims g k.body VMap.id
    (VMap.Wf.id_counters _) hcl ()
    (fun _ => k.initState) _ hinit hs).outs

/-- **The derivative program computes the derivative.** Along a family of inputs whose values at `p₀` and
tangents in the direction `dp` are the inputs of `k.fwd`, and when the launch at `p₀` meets no point without a
derivative, the stores of the launch of `k.fwd` are the stores of the launch of `k`, each followed by the store of
its tangent. -/
theorem fwd_stores (hr : ∀ r ∈ rules, r.Correct) (hcl : k.Closed pa ba rules acts = true)
    (hp : (VMap.ofMask (maskOf pa) k.sig.params).Rel p₀ dp params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsRel p₀ dp bufs bufs') (gdims : List Nat)
    (hs : k.Smooth (params p₀) (bufs p₀) gdims pa ba rules acts) :
    WritesRel p₀ dp (VMap.ofMask allActive k.sig.outs) (fun q => k.stores (params q) (bufs q) gdims)
      ((k.fwd pa ba rules acts).stores params' bufs' gdims) :=
  WritesRel.flatMap _ _ _ fun g hg => fwd_evalGroup k pa ba rules acts hr hcl hp hb gdims g (hs g (List.mem_range.mp hg))

/-- **An output of the launch and its tangent output.** Under the hypotheses of `fwd_stores`, for an output of
reals `b` of `k` and its tangent output `db` of `k.fwd`, from initial contents `f` with the tangents `df`: the
output `b` of `k.fwd` after the launch is the output of `k` at `p₀`, and every entry of the output of `k`, as a
function of the point, has a derivative at `p₀` whose value in the direction `dp` is the entry of the output
`db` of `k.fwd`. -/
theorem fwd_run (hr : ∀ r ∈ rules, r.Correct) (hcl : k.Closed pa ba rules acts = true)
    (hp : (VMap.ofMask (maskOf pa) k.sig.params).Rel p₀ dp params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsRel p₀ dp bufs bufs') (gdims : List Nat)
    (hs : k.Smooth (params p₀) (bufs p₀) gdims pa ba rules acts) (b : Var k.sig.outs .real) (db : Var (k.fwd pa ba rules acts).sig.outs .real)
    (hdb : (VMap.ofMask allActive k.sig.outs).tan b = some db) (m : Nat) (f : P → Nat → R) (df : Nat → R)
    (hf : ∀ j, HasTan p₀ dp (fun q => f q j) (df j)) (j : Nat) :
    Stores.run m ((k.fwd pa ba rules acts).outStores params' bufs' gdims ((VMap.ofMask allActive k.sig.outs).prim b).idx)
        (f p₀) j = Stores.run m (k.outStores (params p₀) (bufs p₀) gdims b.idx) (f p₀) j ∧
    HasTan p₀ dp (fun q => Stores.run m (k.outStores (params q) (bufs q) gdims b.idx) (f q) j)
      (Stores.run m ((k.fwd pa ba rules acts).outStores params' bufs' gdims db.idx) df j) :=
  (fwd_stores k pa ba rules acts hr hcl hp hb gdims hs).run (VMap.Wf.ofMask_allActive _) b db hdb m f df hf j

end Kernel.Lemmas

/-! ### Derivatives of a real variable -/

/-- The variable itself has the tangent `dp`. -/
theorem HasTan.id {P : Type} [NormedAddCommGroup P] [NormedSpace R P] {p₀ dp : P} (f : P →L[R] R) :
    HasTan p₀ dp (fun p => f p) (f dp) := ⟨f, f.hasFDerivAt, rfl⟩

/-- A real variable has the tangent `dp`. -/
theorem HasTan.self (a da : R) : HasTan a da (fun a : R => a) da :=
  ⟨ContinuousLinearMap.id R R, hasFDerivAt_id a, rfl⟩

/-- Along the real line in the direction `1`, a tangent is the derivative. -/
theorem HasTan.hasDerivAt {f : R → R} {a dv : R} (h : HasTan a 1 f dv) : HasDerivAt f dv a := by
  obtain ⟨f', hf, rfl⟩ := h
  exact hf.hasDerivAt

end NumLean.KernelLang
