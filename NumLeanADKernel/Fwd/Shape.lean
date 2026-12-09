/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.KernelCorrect

/-!
# The derivative program follows the program, in every model

The theorem of forward mode is about the reals (a lawful scalar) and a run without a point without a derivative.
This file is about what holds **for every scalar `R` with the operations only** (floats included), every input and
every choice of the active variables, by the structure of the derivative program alone:

* the derivative program computes the values of the program: its variables, its shared arrays, the conditions and
  the bounds of its loops (`VMap.PrimEq`, `VMap.BufsSh`, `Expr.prim_eval_sh`);
* its stores are the stores of the program, with the same values at the same indices, each followed by a store at
  the same index of the tangent array or output (`WritesSh`, `Stmt.fwd_sh`, `Prog.fwd_sh`,
  `Kernel.Lemmas.fwd_stores_sh`).

So the output of the derivative program is the output of the program (`WritesSh.scalarsAt_prim`), and the
destinations of its stores are those of the program: `Fwd/Independent.lean` gets the independence of the
derivative program from this.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

variable {R : Type} [ROps R]
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
variable {S S' : Sig} {Γ Γ' : List Ty}

/-! ### Environments and buffers -/

namespace VMap

variable {m : VMap Γ Γ'} {ρ : Env R Γ} {ρ' : Env R Γ'}

/-- The environment of the derivative program has the values of the environment of the program. -/
structure PrimEq (m : VMap Γ Γ') (ρ : Env R Γ) (ρ' : Env R Γ') : Prop where
  get : ∀ {τ : Ty} (v : Var Γ τ), ρ'.get (m.prim v) = ρ.get v

omit [ROps R] in
theorem PrimEq.set (hw : m.Wf) (h : m.PrimEq ρ ρ') {τ : Ty} (v : Var Γ τ) (x : τ.denote R) :
    m.PrimEq (ρ.set v x) (ρ'.set (m.prim v) x) := by
  refine ⟨fun {σ} w => ?_⟩
  by_cases e : v.idx = w.idx
  · obtain ⟨hty, e'⟩ := Var.Lemmas.eq_of_idx v w e
    cases hty
    subst e'
    rw [Env.Lemmas.get_set_self, Env.Lemmas.get_set_self]
  · rw [Env.Lemmas.get_set_ne _ _ _ _ e, Env.Lemmas.get_set_ne _ _ _ _ (fun e' => e (hw.prim_inj _ _ e')), h.get]

omit [ROps R] in
/-- An assignment to a tangent changes no value of the program. -/
theorem PrimEq.set_tan (hw : m.Wf) (h : m.PrimEq ρ ρ') {τ : Ty} (v : Var Γ τ) (dv : Var Γ' τ)
    (ht : m.tan v = some dv) (y : τ.denote R) : m.PrimEq ρ (ρ'.set dv y) := by
  refine ⟨fun {σ} w => ?_⟩
  rw [Env.Lemmas.get_set_ne _ _ _ _ (hw.tan_ne_prim v dv w ht), h.get]

omit [ROps R] in
theorem PrimEq.dual (h : m.PrimEq ρ ρ') {τ : Ty} (x dx : τ.denote R) :
    (m.dual τ).PrimEq (R := R) (x, ρ) (x, dx, ρ') := by
  refine ⟨fun {σ} w => ?_⟩
  cases w with
  | here => rfl
  | there w => exact h.get w

omit [ROps R] in
theorem PrimEq.keep (h : m.PrimEq ρ ρ') {τ : Ty} (x : τ.denote R) : (m.keep τ).PrimEq (R := R) (x, ρ) (x, ρ') := by
  refine ⟨fun {σ} w => ?_⟩
  cases w with
  | here => rfl
  | there w => exact h.get w

omit [ROps R] in
theorem PrimEq.weaken (h : m.PrimEq ρ ρ') {τ : Ty} (y : τ.denote R) : (m.weaken τ).PrimEq (R := R) ρ (y, ρ') :=
  ⟨fun w => h.get w⟩

omit [ROps R] in
theorem PrimEq.tail_dual {τ : Ty} {E : Env R (τ :: Γ)} {E' : Env R (τ :: τ :: Γ')} (h : (m.dual τ).PrimEq E E') :
    m.PrimEq E.2 E'.2.2 := ⟨fun w => h.get (.there w)⟩

omit [ROps R] in
theorem PrimEq.tail_keep {τ : Ty} {E : Env R (τ :: Γ)} {E' : Env R (τ :: Γ')} (h : (m.keep τ).PrimEq E E') :
    m.PrimEq E.2 E'.2 := ⟨fun w => h.get (.there w)⟩

omit [ROps R] in
theorem PrimEq.id (ρ : Env R Γ) : (VMap.id : VMap Γ Γ).PrimEq ρ ρ := ⟨fun _ => rfl⟩

omit [ROps R] in
/-- A prefix that is kept (the loop counters before the parameters). -/
theorem PrimEq.pre (h : m.PrimEq ρ ρ') : ∀ (Δ : List Ty) (δ : Env R Δ),
    (VMap.pre Δ m).PrimEq (Env.append δ ρ) (Env.append δ ρ')
  | [], _ => h
  | _ :: Δ, δ => (PrimEq.pre h Δ δ.2).keep δ.1

variable {B : Bufs R Γ} {B' : Bufs R Γ'}

/-- **The buffers of the derivative program are the buffers of the program**: the same sizes, extents and
elements; and a tangent buffer has the size of its buffer. -/
structure BufsSh (m : VMap Γ Γ') (B : Bufs R Γ) (B' : Bufs R Γ') : Prop where
  size : ∀ {τ : Ty} (b : Var Γ τ), (B'.get (m.prim b)).size = (B.get b).size
  dims : ∀ {τ : Ty} (b : Var Γ τ), (B'.get (m.prim b)).dims = (B.get b).dims
  prim : ∀ {τ : Ty} (b : Var Γ τ) (j : Nat), j < (B.get b).size → (B'.get (m.prim b)).get j = (B.get b).get j
  tsize : ∀ {τ : Ty} (b : Var Γ τ) (db : Var Γ' τ), m.tan b = some db → (B'.get db).size = (B.get b).size

theorem BufsSh.read (h : m.BufsSh B B') {τ : Ty} (b : Var Γ τ) (i : Int) :
    (B'.get (m.prim b)).read i = (B.get b).read i := by
  simp only [BufView.read, h.size b]
  by_cases hin : 0 ≤ i ∧ i.toNat < (B.get b).size
  · simp only [hin, and_self, ite_true, h.prim b _ hin.2]
  · simp only [hin, ite_false]

omit [ROps R] in
theorem BufsSh.nil : VMap.BufsSh (R := R) (Rt := Rt) (VMap.id : VMap [] []) () () where
  size b := by cases b
  dims b := by cases b
  prim b := by cases b
  tsize b := by cases b

omit [ROps R] in
/-- A buffer with a tangent buffer of the same size. -/
theorem BufsSh.dual (h : m.BufsSh B B') {τ : Ty} (bv dbv : BufView R τ) (hs : dbv.size = bv.size) :
    (m.dual τ).BufsSh (R := R) (bv, B) (bv, dbv, B') where
  size b := by
    cases b with
    | here => rfl
    | there b => exact h.size b
  dims b := by
    cases b with
    | here => rfl
    | there b => exact h.dims b
  prim b j hj := by
    cases b with
    | here => rfl
    | there b => exact h.prim b j hj
  tsize b db hb := by
    cases b with
    | here =>
      simp only [VMap.dual, Option.some.injEq] at hb
      subst hb
      exact hs
    | there b =>
      simp only [VMap.dual, Option.map_eq_some_iff] at hb
      obtain ⟨u, hu, rfl⟩ := hb
      exact h.tsize b u hu

omit [ROps R] in
/-- A buffer without a tangent buffer. -/
theorem BufsSh.keep (h : m.BufsSh B B') {τ : Ty} (bv : BufView R τ) : (m.keep τ).BufsSh (R := R) (bv, B) (bv, B') where
  size b := by
    cases b with
    | here => rfl
    | there b => exact h.size b
  dims b := by
    cases b with
    | here => rfl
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

/-- The shared arrays of the two programs before the first step. -/
theorem BufsSh.zerosN : ∀ (shared : List Ty) (sharedSizes : List Nat),
    (VMap.ofMask allActive shared).BufsSh (Bufs.zerosN shared sharedSizes : Bufs R shared)
      (Bufs.zerosN (dualList allActive shared) (dualSizes allActive shared sharedSizes))
  | [], _ =>
    { size := fun b => by cases b
      dims := fun b => by cases b
      prim := fun b => by cases b
      tsize := fun b => by cases b }
  | τ :: shared, sharedSizes => by
    have ih : (VMap.ofMask allActive shared).BufsSh (Bufs.zerosN shared sharedSizes.tail : Bufs R shared)
        (Bufs.zerosN (dualList allActive shared) (dualSizes allActive shared sharedSizes.tail)) :=
      BufsSh.zerosN shared sharedSizes.tail
    cases τ with
    | real =>
      exact ih.dual ({ size := sharedSizes.headD 0, get := fun _ => Ty.zero .real } : BufView R .real)
        { size := sharedSizes.headD 0, get := fun _ => Ty.zero .real } rfl
    | arr s =>
      exact ih.dual ({ size := sharedSizes.headD 0, get := fun _ => Ty.zero (.arr s) } : BufView R (.arr s))
        { size := sharedSizes.headD 0, get := fun _ => Ty.zero (.arr s) } rfl
    | int => exact ih.keep ({ size := sharedSizes.headD 0, get := fun _ => Ty.zero .int } : BufView R .int)
    | bool => exact ih.keep ({ size := sharedSizes.headD 0, get := fun _ => Ty.zero .bool } : BufView R .bool)
    | uint b => exact ih.keep ({ size := sharedSizes.headD 0, get := fun _ => Ty.zero (.uint b) } : BufView R (.uint b))
    | iarr s => exact ih.keep ({ size := sharedSizes.headD 0, get := fun _ => Ty.zero (.iarr s) } : BufView R (.iarr s))

variable {Δ Δ' : List Ty} {m₁ : VMap Γ Γ'} {m₂ : VMap Δ Δ'}

omit [ROps R] in
/-- The shared arrays before the buffers. -/
theorem BufsSh.append {A : Bufs R Γ} {A' : Bufs R Γ'} {B : Bufs R Δ} {B' : Bufs R Δ'} (h₁ : m₁.BufsSh A A')
    (h₂ : m₂.BufsSh B B') : (m₁.append m₂).BufsSh (Bufs.append A B) (Bufs.append A' B') where
  size b := by
    rcases Var.split_spec Γ b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simpa only [append_prim_inl, Bufs.get_append_inl] using h₁.size u
    · simpa only [append_prim_inr, Bufs.get_append_inr] using h₂.size u
  dims b := by
    rcases Var.split_spec Γ b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simpa only [append_prim_inl, Bufs.get_append_inl] using h₁.dims u
    · simpa only [append_prim_inr, Bufs.get_append_inr] using h₂.dims u
  prim b j := by
    rcases Var.split_spec Γ b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simpa only [append_prim_inl, Bufs.get_append_inl] using h₁.prim u j
    · simpa only [append_prim_inr, Bufs.get_append_inr] using h₂.prim u j
  tsize b db hb := by
    rcases Var.split_spec Γ b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [append_tan_inl] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      simpa only [Bufs.get_append_inl] using h₁.tsize u du hdu
    · rw [append_tan_inr] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      simpa only [Bufs.get_append_inr] using h₂.tsize u du hdu

end VMap

/-- **What the derivative program sees is what the program sees.** -/
structure CtxSh (σ : SMap S S') (c : Ctx R S) (c' : Ctx R S') : Prop where
  params : σ.params.PrimEq c.params c'.params
  bufs : σ.bufs.BufsSh c.bufs c'.bufs
  gid : c.gid = c'.gid
  odims : c.odims = c'.odims

variable {σ : SMap S S'} {c : Ctx R S} {c' : Ctx R S'} {m : VMap Γ Γ'} {ρ : Env R Γ} {ρ' : Env R Γ'}

/-- **The expression of the derivative program for the value has the value of the expression.** -/
theorem Expr.prim_eval_sh (hc : CtxSh σ c c') (hρ : m.PrimEq ρ ρ') {τ : Ty} (e : Expr S Γ τ) :
    (e.prim σ m).eval c' ρ' = e.eval c ρ := by
  induction e with
  | var v => exact hρ.get v
  | param v => exact hc.params.get v
  | gid => simp only [Expr.prim, Expr.eval, hc.gid]
  | len b => simp only [Expr.prim, Expr.eval, hc.bufs.size b]
  | dim b k => simp only [Expr.prim, Expr.eval, hc.bufs.dims b]
  | odim k => simp only [Expr.prim, Expr.eval, hc.odims]
  | gaxis r k => simp only [Expr.prim, Expr.eval, hc.odims, hc.gid]
  | load b i ih => simp only [Expr.prim, Expr.eval, ih, hc.bufs.read]
  | loadv b n i ih => simp only [Expr.prim, Expr.eval, ih, hc.bufs.read]
  | litInt | litNat | litSci | litBool => rfl
  | runa op a ih => simp only [Expr.prim, Expr.eval, ih]
  | rbin op a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | ineg a ih => simp only [Expr.prim, Expr.eval, ih]
  | ibin op a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | rcmp op a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | icmp op a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | not a ih => simp only [Expr.prim, Expr.eval, ih]
  | and a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | or a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | select k a b ihk iha ihb => simp only [Expr.prim, Expr.eval, ihk, iha, ihb]
  | toReal a ih => simp only [Expr.prim, Expr.eval, ih]
  | vofFn f ih => simp only [Expr.prim, Expr.eval, ih]
  | vconst a ih => simp only [Expr.prim, Expr.eval, ih]
  | vuna op a ih => simp only [Expr.prim, Expr.eval, ih]
  | vbin op a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]
  | @comp r s a k iha ihk => simp only [Expr.prim, Expr.eval, iha, ihk]
  | call f xs ih => simp only [Expr.prim, Expr.eval, ih]
  | dot a b iha ihb => simp only [Expr.prim, Expr.eval, iha, ihb]

/-! ### Stores -/

/-- **The stores of the derivative program are the stores of the program, each followed by a store at the same
index of the tangent** (for an output with a tangent). -/
inductive WritesSh {O O' : List Ty} (mo : VMap O O') : List (Write R O) → List (Write R O') → Prop where
  | nil : WritesSh mo [] []
  | consT {τ : Ty} (b : Var O τ) (db : Var O' τ) (hb : mo.tan b = some db) (i : Int) (x dx : τ.denote R)
      {rest : List (Write R O)} {rest' : List (Write R O')} (hr : WritesSh mo rest rest') :
      WritesSh mo ({ target := b, idx := i, val := x } :: rest)
        ({ target := mo.prim b, idx := i, val := x } :: { target := db, idx := i, val := dx } :: rest')
  | consN {τ : Ty} (b : Var O τ) (hb : mo.tan b = none) (i : Int) (x : τ.denote R)
      {rest : List (Write R O)} {rest' : List (Write R O')} (hr : WritesSh mo rest rest') :
      WritesSh mo ({ target := b, idx := i, val := x } :: rest) ({ target := mo.prim b, idx := i, val := x } :: rest')

namespace WritesSh

variable {O O' : List Ty} {mo : VMap O O'}

omit [ROps R] in
theorem append {a b : List (Write R O)} {a' b' : List (Write R O')} (ha : WritesSh mo a a') (hb : WritesSh mo b b') :
    WritesSh mo (a ++ b) (a' ++ b') := by
  induction ha with
  | nil => exact hb
  | consT v dv hv i x dx _ ih => exact .consT v dv hv i x dx ih
  | consN v hv i x _ ih => exact .consN v hv i x ih

omit [ROps R] in
/-- The stores of the elements of a list, one after the other. -/
theorem flatMap {ι : Type} (l : List ι) (f : ι → List (Write R O)) (f' : ι → List (Write R O'))
    (h : ∀ i ∈ l, WritesSh mo (f i) (f' i)) : WritesSh mo (l.flatMap f) (l.flatMap f') := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simpa only [List.flatMap_cons] using
      (h a List.mem_cons_self).append (ih fun i hi => h i (List.mem_cons_of_mem a hi))

omit [ROps R] in
/-- **The output of the derivative program is the output of the program**: the stores of scalars to the output
`b`, with their values (an output of reals or of small arrays). -/
theorem scalarsAt_prim (hmo : mo.Wf) {ws : List (Write R O)} {ws' : List (Write R O')} (h : WritesSh mo ws ws')
    {τ : Ty} (b : Var O τ) :
    ws'.flatMap (Write.scalarsAt (mo.prim b).idx) = ws.flatMap (Write.scalarsAt b.idx) := by
  have key : ∀ {σ : Ty} (c : Var O σ), (mo.prim c).idx = (mo.prim b).idx ↔ c.idx = b.idx := fun c =>
    ⟨fun e => hmo.prim_inj c b e, fun hcb => by
      obtain ⟨hty, e⟩ := Var.Lemmas.eq_of_idx c b hcb
      cases hty
      subst e
      rfl⟩
  induction h with
  | nil => rfl
  | @consT σ c dc hc i x dx rest rest' hr ih =>
    have n2 : dc.idx ≠ (mo.prim b).idx := hmo.tan_ne_prim c dc b hc
    simp only [List.flatMap_cons]
    rw [Write.Lemmas.scalarsAt_of_idx_ne _ { target := dc, idx := i, val := dx } n2, List.nil_append, ih,
      Write.scalarsAt_congr (mo.prim c) c (key c)]
  | @consN σ c hc i x rest rest' hr ih =>
    simp only [List.flatMap_cons]
    rw [ih, Write.scalarsAt_congr (mo.prim c) c (key c)]

end WritesSh

/-! ### Statements -/

/-- **The derivative statement follows the statement**: it leaves the values of the variables of the statement,
and issues its stores, each followed by the store of a tangent. -/
theorem Stmt.fwd_sh (hc : CtxSh σ c c') (acts : Nat → Bool) {Γ : List Ty} (s : Stmt S Γ) :
    ∀ {Γ' : List Ty} (m : VMap Γ Γ') (_ : m.Wf) (ρ : Env R Γ) (ρ' : Env R Γ'), m.PrimEq ρ ρ' →
      m.PrimEq (s.eval c ρ) ((s.fwd σ acts m).eval c' ρ') ∧
      WritesSh σ.outs (s.writes c ρ) ((s.fwd σ acts m).writes c' ρ') := by
  induction s with
  | skip =>
    intro Γ' m hw ρ ρ' h
    exact ⟨h, .nil⟩
  | seq a b iha ihb =>
    intro Γ' m hw ρ ρ' h
    obtain ⟨h1, w1⟩ := iha m hw ρ ρ' h
    obtain ⟨h2, w2⟩ := ihb m hw _ _ h1
    exact ⟨h2, w1.append w2⟩
  | @assign Γ τ v e =>
    intro Γ' m hw ρ ρ' h
    cases ht : m.tan v with
    | some dv =>
      have hev : (Stmt.assign v e).fwd σ acts m =
          .seq (.assign dv (e.tan σ m)) (.assign (m.prim v) (e.prim σ m)) := by
        simp only [Stmt.fwd, ht]
      have h1 := h.set_tan hw v dv ht ((e.tan σ m).eval c' ρ')
      rw [hev]
      simp only [Stmt.eval, Stmt.writes, List.append_nil, Expr.prim_eval_sh hc h1]
      exact ⟨h1.set hw v _, .nil⟩
    | none =>
      have hev : (Stmt.assign v e).fwd σ acts m = .assign (m.prim v) (e.prim σ m) := by
        simp only [Stmt.fwd, ht]
      rw [hev]
      simp only [Stmt.eval, Stmt.writes, Expr.prim_eval_sh hc h]
      exact ⟨h.set hw v _, .nil⟩
  | setComp v k e =>
    intro Γ' m hw ρ ρ' h
    cases ht : m.tan v with
    | some dv =>
      have hev : (Stmt.setComp v k e).fwd σ acts m =
          .seq (.setComp dv (k.prim σ m) (e.tan σ m)) (.setComp (m.prim v) (k.prim σ m) (e.prim σ m)) := by
        simp only [Stmt.fwd, ht]
      have h1 := h.set_tan hw v dv ht (vset (ρ'.get dv) (k.eval c ρ) ((e.tan σ m).eval c' ρ'))
      have hv := h1.get v
      rw [hev]
      simp only [Stmt.eval, Stmt.writes, List.append_nil, Expr.prim_eval_sh hc h, Expr.prim_eval_sh hc h1, hv]
      exact ⟨h1.set hw v _, .nil⟩
    | none =>
      have hev : (Stmt.setComp v k e).fwd σ acts m = .setComp (m.prim v) (k.prim σ m) (e.prim σ m) := by
        simp only [Stmt.fwd, ht]
      have hv := h.get v
      rw [hev]
      simp only [Stmt.eval, Stmt.writes, Expr.prim_eval_sh hc h, hv]
      exact ⟨h.set hw v _, .nil⟩
  | @letMut Γ τ e rest ih =>
    intro Γ' m hw ρ ρ' h
    cases hD : (τ.isDiff && acts Γ.length) with
    | true =>
      obtain ⟨h3, w3⟩ := ih (m.dual τ) (hw.dual τ) _ _ (h.dual (e.eval c ρ) ((e.tan σ m).eval c' ρ'))
      have hev : (Stmt.letMut e rest).fwd σ acts m =
          .letMut (e.tan σ m) (.letMut (e.prim σ (m.weaken τ)) (rest.fwd σ acts (m.dual τ))) := by
        simp only [Stmt.fwd, hD]
      rw [hev]
      simp only [Stmt.eval, Stmt.writes]
      rw [Expr.prim_eval_sh hc (m := m.weaken τ) (ρ' := ((e.tan σ m).eval c' ρ', ρ')) (ρ := ρ) (h.weaken _)]
      exact ⟨h3.tail_dual, w3⟩
    | false =>
      obtain ⟨h3, w3⟩ := ih (m.keep τ) (hw.keep τ) _ _ (h.keep (e.eval c ρ))
      have hev : (Stmt.letMut e rest).fwd σ acts m = .letMut (e.prim σ m) (rest.fwd σ acts (m.keep τ)) := by
        simp only [Stmt.fwd, hD]
      rw [hev]
      simp only [Stmt.eval, Stmt.writes]
      rw [Expr.prim_eval_sh hc h]
      exact ⟨h3.tail_keep, w3⟩
  | ite k t e iht ihe =>
    intro Γ' m hw ρ ρ' h
    have hk := Expr.prim_eval_sh hc h k
    cases hkv : k.eval c ρ with
    | true =>
      obtain ⟨h1, w1⟩ := iht m hw ρ ρ' h
      simp only [Stmt.fwd, Stmt.eval, Stmt.writes, hk, hkv, Bool.cond_true]
      exact ⟨h1, w1⟩
    | false =>
      obtain ⟨h1, w1⟩ := ihe m hw ρ ρ' h
      simp only [Stmt.fwd, Stmt.eval, Stmt.writes, hk, hkv, Bool.cond_false]
      exact ⟨h1, w1⟩
  | forRange lo hi body ih =>
    intro Γ' m hw ρ ρ' h
    have key : ∀ n : Nat,
        m.PrimEq
          (forLoop (lo.eval c ρ) n
            (fun i (st : Env R _ × List (Write R S.outs)) =>
              ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1))) (ρ, [])).1
          (forLoop (lo.eval c ρ) n
            (fun i (st : Env R _ × List (Write R S'.outs)) =>
              (((body.fwd σ acts (m.keep .int)).eval c' (i, st.1)).2,
                st.2 ++ (body.fwd σ acts (m.keep .int)).writes c' (i, st.1))) (ρ', [])).1 ∧
        WritesSh σ.outs
          (forLoop (lo.eval c ρ) n
            (fun i (st : Env R _ × List (Write R S.outs)) =>
              ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1))) (ρ, [])).2
          (forLoop (lo.eval c ρ) n
            (fun i (st : Env R _ × List (Write R S'.outs)) =>
              (((body.fwd σ acts (m.keep .int)).eval c' (i, st.1)).2,
                st.2 ++ (body.fwd σ acts (m.keep .int)).writes c' (i, st.1))) (ρ', [])).2 := by
      intro n
      induction n with
      | zero => exact ⟨h, .nil⟩
      | succ n ihn =>
        obtain ⟨h1, w1⟩ := ihn
        obtain ⟨h3, w3⟩ := ih (m.keep .int) (hw.keep .int) _ _ (h1.keep (τ := .int) (lo.eval c ρ + n))
        simp only [Lemmas.forLoop_succ]
        exact ⟨h3.tail_keep, w1.append w3⟩
    obtain ⟨h1, w1⟩ := key (hi.eval c ρ - lo.eval c ρ).toNat
    have hev : ((Stmt.forRange lo hi body).fwd σ acts m).eval c' ρ' =
          (forLoop (lo.eval c ρ) (hi.eval c ρ - lo.eval c ρ).toNat
            (fun i (st : Env R _ × List (Write R S'.outs)) =>
              (((body.fwd σ acts (m.keep .int)).eval c' (i, st.1)).2,
                st.2 ++ (body.fwd σ acts (m.keep .int)).writes c' (i, st.1))) (ρ', [])).1 ∧
        ((Stmt.forRange lo hi body).fwd σ acts m).writes c' ρ' =
          (forLoop (lo.eval c ρ) (hi.eval c ρ - lo.eval c ρ).toNat
            (fun i (st : Env R _ × List (Write R S'.outs)) =>
              (((body.fwd σ acts (m.keep .int)).eval c' (i, st.1)).2,
                st.2 ++ (body.fwd σ acts (m.keep .int)).writes c' (i, st.1))) (ρ', [])).2 := by
      simp only [Stmt.fwd, Stmt.eval, Stmt.writes, Expr.prim_eval_sh hc h]
      exact ⟨(Stmt.Lemmas.writes_loop_fst _ _ (fun i ρ => ((body.fwd σ acts (m.keep .int)).eval c' (i, ρ)).2)
        (fun i ρ => (body.fwd σ acts (m.keep .int)).writes c' (i, ρ)) _ _).symm, trivial⟩
    have hev0 : (Stmt.forRange lo hi body).eval c ρ =
        (forLoop (lo.eval c ρ) (hi.eval c ρ - lo.eval c ρ).toNat
          (fun i (st : Env R _ × List (Write R S.outs)) =>
            ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1))) (ρ, [])).1 := by
      simp only [Stmt.eval]
      exact (Stmt.Lemmas.writes_loop_fst _ _ (fun i ρ => (body.eval c (i, ρ)).2)
        (fun i ρ => body.writes c (i, ρ)) _ _).symm
    rw [hev.1, hev.2, hev0]
    exact ⟨h1, w1⟩
  | store b i e =>
    intro Γ' m hw ρ ρ' h
    cases ht : σ.outs.tan b with
    | some db =>
      have hev : (Stmt.store b i e).fwd σ acts m =
          .seq (.store (σ.outs.prim b) (i.prim σ m) (e.prim σ m)) (.store db (i.prim σ m) (e.tan σ m)) := by
        simp only [Stmt.fwd, ht]
      rw [hev]
      simp only [Stmt.eval, Stmt.writes, Expr.prim_eval_sh hc h, List.singleton_append]
      exact ⟨h, .consT b db ht _ _ _ .nil⟩
    | none =>
      have hev : (Stmt.store b i e).fwd σ acts m = .store (σ.outs.prim b) (i.prim σ m) (e.prim σ m) := by
        simp only [Stmt.fwd, ht]
      rw [hev]
      simp only [Stmt.eval, Stmt.writes, Expr.prim_eval_sh hc h]
      exact ⟨h, .consN b ht _ _ .nil⟩

/-! ### The shared arrays after the stores of a step -/

section Shared

variable {shared shared' : List Ty} {shm : VMap shared shared'} {mo : VMap S.outs S'.outs}

omit [ROps R] in
/-- **What a shared array of the derivative program holds after the stores of a step**: what the array of the
program holds. -/
theorem WritesSh.valueAt (hsh : shm.Wf) {ws : List (Write R (shared ++ S.outs))}
    {ws' : List (Write R (shared' ++ S'.outs))} (h : WritesSh (shm.append mo) ws ws') {τ : Ty}
    (v : Var shared τ) (p : Nat) :
    ∀ old : τ.denote R, Write.valueAt (shm.prim v) p old ws' = Write.valueAt v p old ws := by
  induction h with
  | nil => intro old; rfl
  | @consT σ b db hb i x dx rest rest' hr ih =>
    intro old
    rcases Var.split_spec shared b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [VMap.append_tan_inl] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      by_cases hip : i = (p : Int)
      · by_cases huv : u.idx = v.idx
        · obtain ⟨rfl, rfl⟩ := Var.Lemmas.eq_of_idx u v huv
          have a1 : ∀ y : σ.denote R, Write.at? (S := S) u p { target := Var.inl u, idx := i, val := y } = some y :=
            fun y => by simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_self]
          have a2 : ∀ y : σ.denote R, Write.at? (S := S') (shm.prim u) p
              { target := (shm.append mo).prim (Var.inl u), idx := i, val := y } = some y := fun y => by
            simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_self]
          have a3 : ∀ y : σ.denote R,
              Write.at? (S := S') (shm.prim u) p { target := Var.inl du, idx := i, val := y } = none := fun y => by
            simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true,
              Var.castTo?_ne _ _ _ (hsh.tan_ne_prim u du u hdu)]
          simp only [Write.valueAt_cons, a1, a2, a3, Option.getD_some, Option.getD_none]
          exact ih x
        · have h1 : ∀ y : σ.denote R, Write.at? (S := S) v p { target := Var.inl u, idx := i, val := y } = none :=
            fun y => by simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_ne _ _ _ huv]
          have h2 : ∀ y : σ.denote R, Write.at? (S := S') (shm.prim v) p
              { target := (shm.append mo).prim (Var.inl u), idx := i, val := y } = none := fun y => by
            simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_true,
              Var.castTo?_ne _ _ _ (fun e => huv (hsh.prim_inj u v e))]
          have h3 : ∀ y : σ.denote R,
              Write.at? (S := S') (shm.prim v) p { target := Var.inl du, idx := i, val := y } = none := fun y => by
            simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true,
              Var.castTo?_ne _ _ _ (hsh.tan_ne_prim u du v hdu)]
          simp only [Write.valueAt_cons, h1, h2, h3, Option.getD_none]
          exact ih old
      · have h1 : ∀ y : σ.denote R, Write.at? (S := S) v p { target := Var.inl u, idx := i, val := y } = none :=
          fun y => by simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_false]
        have h2 : ∀ y : σ.denote R, Write.at? (S := S') (shm.prim v) p
            { target := (shm.append mo).prim (Var.inl u), idx := i, val := y } = none := fun y => by
          simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_false]
        have h3 : ∀ y : σ.denote R,
            Write.at? (S := S') (shm.prim v) p { target := Var.inl du, idx := i, val := y } = none := fun y => by
          simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_false]
        simp only [Write.valueAt_cons, h1, h2, h3, Option.getD_none]
        exact ih old
    · rw [VMap.append_tan_inr] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      have h1 : ∀ y : σ.denote R,
          Write.at? (S := S) v p { target := Var.inr shared u, idx := i, val := y } = none :=
        fun y => by simp only [Write.at?_eq, Var.split_inr_eq]
      have h2 : ∀ y : σ.denote R, Write.at? (S := S') (shm.prim v) p
          { target := (shm.append mo).prim (Var.inr shared u), idx := i, val := y } = none := fun y => by
        simp only [VMap.append_prim_inr, Write.at?_eq, Var.split_inr_eq]
      have h3 : ∀ y : σ.denote R,
          Write.at? (S := S') (shm.prim v) p { target := Var.inr shared' du, idx := i, val := y } = none :=
        fun y => by simp only [Write.at?_eq, Var.split_inr_eq]
      simp only [Write.valueAt_cons, h1, h2, h3, Option.getD_none]
      exact ih old
  | @consN σ b hb i x rest rest' hr ih =>
    intro old
    rcases Var.split_spec shared b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · by_cases hip : i = (p : Int)
      · by_cases huv : u.idx = v.idx
        · obtain ⟨rfl, rfl⟩ := Var.Lemmas.eq_of_idx u v huv
          have a1 : ∀ y : σ.denote R, Write.at? (S := S) u p { target := Var.inl u, idx := i, val := y } = some y :=
            fun y => by simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_self]
          have a2 : ∀ y : σ.denote R, Write.at? (S := S') (shm.prim u) p
              { target := (shm.append mo).prim (Var.inl u), idx := i, val := y } = some y := fun y => by
            simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_self]
          simp only [Write.valueAt_cons, a1, a2, Option.getD_some]
          exact ih x
        · have h1 : ∀ y : σ.denote R, Write.at? (S := S) v p { target := Var.inl u, idx := i, val := y } = none :=
            fun y => by simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_true, Var.castTo?_ne _ _ _ huv]
          have h2 : ∀ y : σ.denote R, Write.at? (S := S') (shm.prim v) p
              { target := (shm.append mo).prim (Var.inl u), idx := i, val := y } = none := fun y => by
            simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_true,
              Var.castTo?_ne _ _ _ (fun e => huv (hsh.prim_inj u v e))]
          simp only [Write.valueAt_cons, h1, h2, Option.getD_none]
          exact ih old
      · have h1 : ∀ y : σ.denote R, Write.at? (S := S) v p { target := Var.inl u, idx := i, val := y } = none :=
          fun y => by simp only [Write.at?_eq, Var.split_inl_eq, hip, ite_false]
        have h2 : ∀ y : σ.denote R, Write.at? (S := S') (shm.prim v) p
            { target := (shm.append mo).prim (Var.inl u), idx := i, val := y } = none := fun y => by
          simp only [VMap.append_prim_inl, Write.at?_eq, Var.split_inl_eq, hip, ite_false]
        simp only [Write.valueAt_cons, h1, h2, Option.getD_none]
        exact ih old
    · have h1 : ∀ y : σ.denote R,
          Write.at? (S := S) v p { target := Var.inr shared u, idx := i, val := y } = none :=
        fun y => by simp only [Write.at?_eq, Var.split_inr_eq]
      have h2 : ∀ y : σ.denote R, Write.at? (S := S') (shm.prim v) p
          { target := (shm.append mo).prim (Var.inr shared u), idx := i, val := y } = none := fun y => by
        simp only [VMap.append_prim_inr, Write.at?_eq, Var.split_inr_eq]
      simp only [Write.valueAt_cons, h1, h2, Option.getD_none]
      exact ih old

omit [ROps R] in
/-- The stores to the outputs of the launch, among the stores of a step. -/
theorem WritesSh.toOuts {ws : List (Write R (shared ++ S.outs))} {ws' : List (Write R (shared' ++ S'.outs))}
    (h : WritesSh (shm.append mo) ws ws') : WritesSh mo (Write.toOuts (S := S) ws) (Write.toOuts (S := S') ws') := by
  induction h with
  | nil => exact .nil
  | consT b db hb i x dx hr ih =>
    rcases Var.split_spec shared b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [VMap.append_tan_inl] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [VMap.append_prim_inl, Write.toOuts_cons_inl, Write.toOuts_cons_inl, Write.toOuts_cons_inl]
      exact ih
    · rw [VMap.append_tan_inr] at hb
      obtain ⟨du, hdu, rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [VMap.append_prim_inr, Write.toOuts_cons_inr, Write.toOuts_cons_inr, Write.toOuts_cons_inr]
      exact .consT u du hdu i x dx ih
  | consN b hb i x hr ih =>
    rcases Var.split_spec shared b with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [VMap.append_prim_inl, Write.toOuts_cons_inl, Write.toOuts_cons_inl]
      exact ih
    · rw [VMap.append_tan_inr] at hb
      have hdu : mo.tan u = none := by simpa using hb
      rw [VMap.append_prim_inr, Write.toOuts_cons_inr, Write.toOuts_cons_inr]
      exact .consN u hdu i x ih

end Shared

/-! ### The synchronised part -/

variable {shared shared' : List Ty}

/-- **The state of a group of the derivative program has the state of the group of the program**: the shared
arrays, the private variables of every work item, and the stores to the outputs. -/
structure StSh {O O' Γ Γ' : List Ty} {groupSize : Nat} (shm : VMap shared shared') (mo : VMap O O') (m : VMap Γ Γ')
    (st : GroupState R shared O groupSize Γ) (st' : GroupState R shared' O' groupSize Γ') : Prop where
  sh : shm.BufsSh st.sh st'.sh
  pv : ∀ lid : Fin groupSize, m.PrimEq st.pv[lid] st'.pv[lid]
  outs : WritesSh mo st.out st'.out

variable {shm : VMap shared shared'} {params : Env R S.params} {params' : Env R S'.params}
  {bufs : Bufs R S.bufs} {bufs' : Bufs R S'.bufs}

omit [ROps R] in
/-- What a work item sees. -/
theorem CtxSh.stepCtx (hp : σ.params.PrimEq params params') (hb : σ.bufs.BufsSh bufs bufs') {sh : Bufs R shared}
    {sh' : Bufs R shared'} (hs : shm.BufsSh sh sh') (gdims : List Nat) (g : Nat) {d : Nat} (δ : Env R (counters d)) (lid : Nat) :
    CtxSh (σ.work shm d) (NumLean.KernelLang.stepCtx gdims params bufs g δ sh lid)
      (NumLean.KernelLang.stepCtx gdims params' bufs' g δ sh' lid) where
  params := (hp.pre (counters d) δ).keep (τ := .int) (lid : Int)
  bufs := hs.append hb
  gid := rfl
  odims := rfl

omit [ROps R] in
/-- What a uniform expression sees. -/
theorem CtxSh.uniformCtx (hp : σ.params.PrimEq params params') (hb : σ.bufs.BufsSh bufs bufs') (gdims : List Nat) (g : Nat) {d : Nat}
    (δ : Env R (counters d)) :
    CtxSh (σ.uniform d) (NumLean.KernelLang.uniformCtx gdims params bufs g δ) (NumLean.KernelLang.uniformCtx gdims params' bufs' g δ) where
  params := hp.pre (counters d) δ
  bufs := hb
  gid := rfl
  odims := rfl

set_option linter.getElemSetElemLhs false

/-- **The derivative of the synchronised statements follows the statements**: the state of the group after them
has the state of the group of the program. -/
theorem Prog.fwd_sh (hp : σ.params.PrimEq params params') (hb : σ.bufs.BufsSh bufs bufs') (hsh : shm.Wf)
    (acts : Nat → Bool) (groupSize : Nat) (gdims : List Nat) (g : Nat) {d : Nat} {Γ : List Ty} (w : Prog S shared d Γ) :
    ∀ {Γ' : List Ty} (m : VMap Γ Γ') (_ : m.Wf) (δ : Env R (counters d))
      (st : GroupState R shared S.outs groupSize Γ) (st' : GroupState R shared' S'.outs groupSize Γ'),
      StSh shm σ.outs m st st' →
      StSh shm σ.outs m (w.eval groupSize gdims params bufs g δ st) ((w.fwd σ acts shm m).eval groupSize gdims params' bufs' g δ st') := by
  induction w with
  | skip =>
    intro Γ' m hw δ st st' h
    exact h
  | seq a b iha ihb =>
    intro Γ' m hw δ st st' h
    exact ihb m hw δ _ _ (iha m hw δ st st' h)
  | @step d Γ s =>
    intro Γ' m hw δ st st' h
    have hctx := fun lid : Fin groupSize => CtxSh.stepCtx (σ := σ) hp hb h.sh gdims g δ lid.val
    have hst := fun lid : Fin groupSize => Stmt.fwd_sh (σ := σ.work shm d) (hctx lid) acts s m hw _ _ (h.pv lid)
    have hW := WritesSh.flatMap (List.finRange groupSize) _ _ fun lid _ => (hst lid).2
    change StSh shm σ.outs m _ ((Prog.step (s.fwd (σ.work shm d) acts m)).eval groupSize gdims params' bufs' g δ st')
    refine { sh := { size := ?_, dims := ?_, prim := ?_, tsize := ?_ }, pv := ?_, outs := ?_ }
    · intro τ b
      show (Bufs.get (shm.prim b) ((Prog.step (s.fwd (σ.work shm d) acts m)).eval groupSize gdims params' bufs' g δ st').sh).size =
        (Bufs.get b ((Prog.step s).eval groupSize gdims params bufs g δ st).sh).size
      rw [Prog.Lemmas.size_sh_eval, Prog.Lemmas.size_sh_eval]
      exact h.sh.size b
    · intro τ b
      show (Bufs.get (shm.prim b) ((Prog.step (s.fwd (σ.work shm d) acts m)).eval groupSize gdims params' bufs' g δ st').sh).dims =
        (Bufs.get b ((Prog.step s).eval groupSize gdims params bufs g δ st).sh).dims
      rw [Prog.Lemmas.dims_sh_step, Prog.Lemmas.dims_sh_step]
      exact h.sh.dims b
    · intro τ b j hj
      have hj0 : j < (Bufs.get b st.sh).size := by rwa [Prog.Lemmas.size_sh_eval] at hj
      have hj' : j < (Bufs.get (shm.prim b) st'.sh).size := by rw [h.sh.size b]; exact hj0
      show (Bufs.get (shm.prim b) ((Prog.step (s.fwd (σ.work shm d) acts m)).eval groupSize gdims params' bufs' g δ st').sh).get j =
        (Bufs.get b ((Prog.step s).eval groupSize gdims params bufs g δ st).sh).get j
      rw [(Prog.Lemmas.get_sh_step _ _ _ _ _ (s.fwd (σ.work shm d) acts m) δ st' (shm.prim b) j hj').2,
        (Prog.Lemmas.get_sh_step _ _ _ _ _ s δ st b j hj0).2, h.sh.prim b j hj0]
      exact hW.valueAt hsh b j _
    · intro τ b db hdb
      show (Bufs.get db ((Prog.step (s.fwd (σ.work shm d) acts m)).eval groupSize gdims params' bufs' g δ st').sh).size =
        (Bufs.get b ((Prog.step s).eval groupSize gdims params bufs g δ st).sh).size
      rw [Prog.Lemmas.size_sh_eval, Prog.Lemmas.size_sh_eval]
      exact h.sh.tsize b db hdb
    · intro lid
      simp only [Prog.Lemmas.pv_step]
      exact (hst lid).1
    · simp only [Prog.Lemmas.out_eval_step]
      exact h.outs.append (WritesSh.flatMap _ _ _ fun lid _ => (hst lid).2.toOuts)
  | @letMut d Γ τ e rest ih =>
    intro Γ' m hw δ st st' h
    have hctx := fun lid : Fin groupSize => CtxSh.stepCtx (σ := σ) hp hb h.sh gdims g δ lid.val
    cases hD : (τ.isDiff && acts Γ.length) with
    | true =>
      have hev : (Prog.letMut e rest).fwd σ acts shm m =
          .letMut (e.tan (σ.work shm d) m)
            (.letMut (e.prim (σ.work shm d) (m.weaken τ)) (rest.fwd σ acts shm (m.dual τ))) := by
        simp only [Prog.fwd, hD]
      rw [hev]
      have h2 : StSh shm σ.outs (m.dual τ)
          { st with pv := Vector.ofFn fun lid : Fin groupSize =>
            (e.eval (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
          { st' with pv := Vector.ofFn fun lid : Fin groupSize =>
            ((e.prim (σ.work shm d) (m.weaken τ)).eval (stepCtx gdims params' bufs' g δ st'.sh lid.val)
                (Vector.ofFn fun lid : Fin groupSize =>
                  ((e.tan (σ.work shm d) m).eval (stepCtx gdims params' bufs' g δ st'.sh lid.val) st'.pv[lid],
                    st'.pv[lid]))[lid],
              (Vector.ofFn fun lid : Fin groupSize =>
                  ((e.tan (σ.work shm d) m).eval (stepCtx gdims params' bufs' g δ st'.sh lid.val) st'.pv[lid],
                    st'.pv[lid]))[lid]) } :=
        { sh := h.sh
          outs := h.outs
          pv := fun lid => by
            have := (h.pv lid).dual (e.eval (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid])
              ((e.tan (σ.work shm d) m).eval (stepCtx gdims params' bufs' g δ st'.sh lid.val) st'.pv[lid])
            have e1 := Expr.prim_eval_sh (hctx lid) (m := m.weaken τ)
              (ρ' := ((e.tan (σ.work shm d) m).eval (stepCtx gdims params' bufs' g δ st'.sh lid.val) st'.pv[lid.val],
                st'.pv[lid.val]))
              (ρ := st.pv[lid.val]) ((h.pv lid).weaken _) e
            simp only [Fin.getElem_fin, Vector.getElem_ofFn] at this ⊢
            rw [e1]
            exact this }
      have h3 := ih (m.dual τ) (hw.dual τ) δ _ _ h2
      refine { sh := h3.sh, pv := fun lid => ?_, outs := h3.outs }
      have := (h3.pv lid).tail_dual
      simpa only [Prog.Lemmas.eval_letMut, Fin.getElem_fin, Vector.getElem_map] using this
    | false =>
      have hev : (Prog.letMut e rest).fwd σ acts shm m =
          .letMut (e.prim (σ.work shm d) m) (rest.fwd σ acts shm (m.keep τ)) := by
        simp only [Prog.fwd, hD]
      rw [hev]
      have h2 : StSh shm σ.outs (m.keep τ)
          { st with pv := Vector.ofFn fun lid : Fin groupSize =>
            (e.eval (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
          { st' with pv := Vector.ofFn fun lid : Fin groupSize =>
            ((e.prim (σ.work shm d) m).eval (stepCtx gdims params' bufs' g δ st'.sh lid.val) st'.pv[lid],
              st'.pv[lid]) } :=
        { sh := h.sh
          outs := h.outs
          pv := fun lid => by
            have := (h.pv lid).keep (e.eval (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid])
            have e1 := Expr.prim_eval_sh (hctx lid) (m := m) (ρ' := st'.pv[lid.val]) (ρ := st.pv[lid.val])
              (h.pv lid) e
            simp only [Fin.getElem_fin, Vector.getElem_ofFn] at this ⊢
            rw [e1]
            exact this }
      have h3 := ih (m.keep τ) (hw.keep τ) δ _ _ h2
      refine { sh := h3.sh, pv := fun lid => ?_, outs := h3.outs }
      have := (h3.pv lid).tail_keep
      simpa only [Prog.Lemmas.eval_letMut, Fin.getElem_fin, Vector.getElem_map] using this
  | @forRange d Γ lo hi body ih =>
    intro Γ' m hw δ st st' h
    have hu := CtxSh.uniformCtx (σ := σ) hp hb gdims g δ
    have hnil : (VMap.id : VMap [] []).PrimEq (R := R) (Rt := Rt) () () := ⟨fun v => by cases v⟩
    have el : (lo.prim (σ.uniform d) VMap.id).eval (uniformCtx gdims params' bufs' g δ) () =
        lo.eval (uniformCtx gdims params bufs g δ) () := Expr.prim_eval_sh hu hnil lo
    have eh : (hi.prim (σ.uniform d) VMap.id).eval (uniformCtx gdims params' bufs' g δ) () =
        hi.eval (uniformCtx gdims params bufs g δ) () := Expr.prim_eval_sh hu hnil hi
    have key : ∀ n : Nat,
        StSh shm σ.outs m
          (forLoop (lo.eval (uniformCtx gdims params bufs g δ) ()) n
            (fun i st => body.eval groupSize gdims params bufs g (i, δ) st) st)
          (forLoop (lo.eval (uniformCtx gdims params bufs g δ) ()) n
            (fun i st => (body.fwd σ acts shm m).eval groupSize gdims params' bufs' g (i, δ) st) st') := by
      intro n
      induction n with
      | zero => exact h
      | succ n ihn =>
        simp only [Lemmas.forLoop_succ]
        exact ih m hw (_, δ) _ _ ihn
    show StSh shm σ.outs m
      (forLoop (lo.eval (uniformCtx gdims params bufs g δ) ())
        (hi.eval (uniformCtx gdims params bufs g δ) () - lo.eval (uniformCtx gdims params bufs g δ) ()).toNat _ st)
      (forLoop ((lo.prim (σ.uniform d) VMap.id).eval (uniformCtx gdims params' bufs' g δ) ())
        ((hi.prim (σ.uniform d) VMap.id).eval (uniformCtx gdims params' bufs' g δ) () -
          (lo.prim (σ.uniform d) VMap.id).eval (uniformCtx gdims params' bufs' g δ) ()).toNat _ st')
    rw [el, eh]
    exact key _

/-! ### The launch -/

namespace Kernel.Lemmas

variable (k : Kernel) (pa ba : List Bool) (rules : List PrimRule) (acts : Nat → Bool)
  {params : Env R k.sig.params} {bufs : Bufs R k.sig.bufs}
  {params' : Env R (k.fwd pa ba rules acts).sig.params} {bufs' : Bufs R (k.fwd pa ba rules acts).sig.bufs}

/-- The states of a group of the two programs before the first step. -/
theorem initState_sh :
    StSh (VMap.ofMask allActive k.shared) (VMap.ofMask allActive k.sig.outs)
      (VMap.id : VMap (counters k.groupAxes.length) (counters k.groupAxes.length))
      (k.initState : GroupState R k.shared k.sig.outs k.groupSize _)
      ((k.fwd pa ba rules acts).initState :
        GroupState R (k.fwd pa ba rules acts).shared (k.fwd pa ba rules acts).sig.outs k.groupSize _) :=
  { sh := VMap.BufsSh.zerosN k.shared k.sharedSizes
    pv := fun _ => VMap.PrimEq.id _
    outs := .nil }

/-- **The stores of a group of the derivative program are the stores of the group of the program, each followed
by a store at the same index of the tangent output.** For every input whose values are the inputs of the
program, in every model. -/
theorem fwd_evalGroup_sh (hp : (VMap.ofMask (maskOf pa) k.sig.params).PrimEq params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsSh bufs bufs') (gdims : List Nat) (g : Nat) :
    WritesSh (VMap.ofMask allActive k.sig.outs) (k.evalGroup params bufs gdims g)
      ((k.fwd pa ba rules acts).evalGroup params' bufs' gdims g) :=
  (Prog.fwd_sh (σ := k.amap pa ba rules) (params := params) (bufs := bufs) (params' := params') (bufs' := bufs')
    hp hb (VMap.Wf.ofMask_allActive k.shared)
    acts k.groupSize gdims g k.body VMap.id (VMap.Wf.id_counters _) () k.initState _ (initState_sh k pa ba rules acts)).outs

/-- **The stores of the launch of the derivative program are the stores of the launch of the program, each
followed by a store at the same index of the tangent output**, in every model. -/
theorem fwd_stores_sh (hp : (VMap.ofMask (maskOf pa) k.sig.params).PrimEq params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsSh bufs bufs') (gdims : List Nat) :
    WritesSh (VMap.ofMask allActive k.sig.outs) (k.stores params bufs gdims)
      ((k.fwd pa ba rules acts).stores params' bufs' gdims) :=
  WritesSh.flatMap _ _ _ fun g _ => fwd_evalGroup_sh k pa ba rules acts hp hb gdims g

/-- **The output of the derivative program is the output of the program**: the same stores of scalars, in every
model (an output of reals or of small arrays). -/
theorem fwd_outStores_prim (hp : (VMap.ofMask (maskOf pa) k.sig.params).PrimEq params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsSh bufs bufs') (gdims : List Nat) {τ : Ty}
    (b : Var k.sig.outs τ) :
    (k.fwd pa ba rules acts).outStores params' bufs' gdims ((VMap.ofMask allActive k.sig.outs).prim b).idx =
      k.outStores params bufs gdims b.idx :=
  (fwd_stores_sh k pa ba rules acts hp hb gdims).scalarsAt_prim (VMap.Wf.ofMask_allActive _) b

end Kernel.Lemmas

end NumLean.KernelLang
