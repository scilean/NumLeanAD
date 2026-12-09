/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.Pattern
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Run.SharedLemmas
public import NumLean.Kernel.IR.SubstLemmas

/-!
# What the programs of a pattern kernel compute, in every model

For a `PatternKernel` `K` (`Rev/Pattern.lean`), with `c` the context of the patterns at an item (its parameters,
its buffers, the position of the item) and `X` the buffers of the differentiated inputs:

* `AccessPattern.slotVal p c x k`: the value of the slot `k` of the item through the pattern `p` from the buffer
  `x`; `Lemmas.slotVal_eq`: for a pattern that computes a relation, it is the forward term of the relation;
* `PatternKernel.slotVals K c X`: the slot values of the item over all the inputs;
  `Lemmas.slotVals_block`: the slot `k` of the input number `a` is at `K.off a + k`; `Lemmas.slot_cases`: every
  slot is a slot of an input;
* `PatternKernel.localVal K c V`: the value of the local function at the slot values `V`;
* `Lemmas.forward_evalAt`: the item of `K.forward` computes `localVal (slotVals X)`;
* `Lemmas.gatherT_evalAt`: the item `j` of `K.gatherT p off` returns `dx[j]` plus the entries of the slot buffer
  at the positions of the pairs that its backward slots name, added in the order of the slots (`accSum`), for a
  pattern that computes a relation;
* `Lemmas.gatherT_inPlace`: its launch may store into `dx`, for every pattern.

Nothing here is about derivatives: `[ROps R]` only, floats included.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

/-! ### Lists of blocks -/

namespace PatternKernel.Lemmas

variable {α : Type 2} {β : Type}

/-- The entry `k` of the block number `a` of a list of blocks, the block of `y` having `len y` entries. -/
theorem getD_blocks (len : α → Nat) (f : α → Nat → β) (d : β) :
    ∀ (l : List α) (a : Nat) (x : α), l[a]? = some x → ∀ k, k < len x →
      (l.flatMap fun y => (List.range (len y)).map (f y)).getD (((l.take a).map len).sum + k) d = f x k
  | [], a, x, h, _, _ => by simp at h
  | y :: l, 0, x, h, k, hk => by
    obtain rfl : y = x := by simpa using h
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hk]
  | y :: l, a + 1, x, h, k, hk => by
    have ih := getD_blocks len f d l a x (by simpa using h) k hk
    rw [← ih]
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp; omega)]
    congr 2
    simp
    omega

/-- The number of entries of a list of blocks. -/
theorem length_blocks (len : α → Nat) (f : α → Nat → β) :
    ∀ l : List α, (l.flatMap fun y => (List.range (len y)).map (f y)).length = (l.map len).sum
  | [] => rfl
  | y :: l => by simp [length_blocks len f l]

/-- An entry of a block is an entry of the list. -/
theorem blocks_lt (len : α → Nat) :
    ∀ (l : List α) (a : Nat) (x : α), l[a]? = some x → ∀ k, k < len x →
      ((l.take a).map len).sum + k < (l.map len).sum
  | [], a, x, h, _, _ => by simp at h
  | y :: l, 0, x, h, k, hk => by
    obtain rfl : y = x := by simpa using h
    simp
    omega
  | y :: l, a + 1, x, h, k, hk => by
    have ih := blocks_lt len l a x (by simpa using h) k hk
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    omega

/-- Every entry of a list of blocks is an entry of a block. -/
theorem blocks_cases (len : α → Nat) :
    ∀ (l : List α) (q : Nat), q < (l.map len).sum →
      ∃ a x k, l[a]? = some x ∧ k < len x ∧ q = ((l.take a).map len).sum + k
  | [], q, h => by simp at h
  | y :: l, q, h => by
    by_cases hq : q < len y
    · exact ⟨0, y, q, by simp, hq, by simp⟩
    · obtain ⟨a, x, k, ha, hk, e⟩ := blocks_cases len l (q - len y) (by simp at h; omega)
      refine ⟨a + 1, x, k, by simpa using ha, hk, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

end PatternKernel.Lemmas

/-! ### Tuples of inputs, one after the other -/

section Ins

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- Two tuples of inputs, one after the other. -/
def Ins.append : {Γ Δ : List Ty} → Ins R Γ → Ins R Δ → Ins R (Γ ++ Δ)
  | [], _, _, d => d
  | _ :: _, _, g, d => (g.1, Ins.append g.2 d)

/-- The views of two tuples of inputs, one after the other. -/
theorem Ins.Lemmas.views_append : ∀ {Γ Δ : List Ty} (a : Ins R Γ) (b : Ins R Δ),
    Ins.views (Γ ++ Δ) (Ins.append a b) = Bufs.append (Ins.views Γ a) (Ins.views Δ b)
  | [], _, _, _ => rfl
  | _ :: _, _, a, b => congrArg (Prod.mk a.1.view) (Ins.Lemmas.views_append a.2 b)

omit [ROps R] in
/-- An input of the second of two tuples. -/
theorem Ins.Lemmas.get_append_inr : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ) (a : Ins R Γ)
    (b : Ins R Δ), (Ins.append a b).get (Var.inr Γ v) = b.get v
  | [], _, _, _, _, _ => rfl
  | _ :: Γ, _, _, v, a, b => Ins.Lemmas.get_append_inr Γ v a.2 b

end Ins

section Model

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A body with its returned expression mapped returns the mapped value. -/
theorem Body.Lemmas.eval_mapRet {S : Sig} {τ τ' : Ty} (f : {Γ : List Ty} → Expr S Γ τ → Expr S Γ τ')
    (g : τ.denote R → τ'.denote R) (c : Ctx R S)
    (hf : ∀ {Γ : List Ty} (ρ : Env R Γ) (e : Expr S Γ τ), (f e).eval c ρ = g (e.eval c ρ)) :
    ∀ {Γ : List Ty} (b : Body S Γ τ) (ρ : Env R Γ), (b.mapRet f).eval c ρ = g (b.eval c ρ)
  | _, .ret e, ρ => hf ρ e
  | _, .letMut _ rest, _ => Body.Lemmas.eval_mapRet f g c hf rest _
  | _, .seq _ rest, _ => Body.Lemmas.eval_mapRet f g c hf rest _

/-! ### The value of a slot -/

/-- **The value of the slot `k` of an item** through the pattern `p`, from the buffer `x`: the entry of `x` at
the index of the slot below the number of slots of the item (zero where the slot reads nothing), zero beyond. -/
def AccessPattern.slotVal {S : Sig} (p : AccessPattern S) (c : Ctx R S) (x : BufView R .real) (k : Nat) : R :=
  bif Cmp.evalInt .lt (k : Int) ((p.fcount (Γ := [.int]) (.var .here)).eval c ((c.gid : Int), ())) then
    x.read ((p.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).eval c ((c.gid : Int), (k : Int), ()))
  else 0

/-- The number of slots of a lifted pattern at an argument: the expression of the pattern at the value of the
argument. -/
theorem AccessPattern.Lemmas.eval_lift_fcount {S S' : Sig} (p : AccessPattern S) {σ : Subst S S' []}
    {c : Ctx R S} {c' : Ctx R S'} (h : σ.Agree c c' ()) {Γ : List Ty} (ρ : Env R Γ) (i : Expr S' Γ .int) :
    ((p.lift σ).fcount i).eval c' ρ = (p.fcount (Γ := [.int]) (.var .here)).eval c (i.eval c' ρ, ()) :=
  (Expr.Lemmas.eval_inst (ρ := ((i.eval c' ρ, ()) : Env R [.int])) (fun v => by cases v with
    | here => rfl
    | there v => exact nomatch v) _).trans
    (Expr.Lemmas.eval_subst h (Γ := [.int]) (i.eval c' ρ, ()) _)

/-- The forward index of a lifted pattern at its arguments. -/
theorem AccessPattern.Lemmas.eval_lift_fwd {S S' : Sig} (p : AccessPattern S) {σ : Subst S S' []}
    {c : Ctx R S} {c' : Ctx R S'} (h : σ.Agree c c' ()) {Γ : List Ty} (ρ : Env R Γ) (i k : Expr S' Γ .int) :
    ((p.lift σ).fwd i k).eval c' ρ
      = (p.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).eval c (i.eval c' ρ, k.eval c' ρ, ()) :=
  (Expr.Lemmas.eval_inst (ρ := ((i.eval c' ρ, k.eval c' ρ, ()) : Env R [.int, .int])) (fun v => by
    rcases v with _ | v
    · rfl
    rcases v with _ | v
    · rfl
    · exact nomatch v) _).trans
    (Expr.Lemmas.eval_subst h (Γ := [.int, .int]) (i.eval c' ρ, k.eval c' ρ, ()) _)

/-- The number of backward slots of a lifted pattern at an argument. -/
theorem AccessPattern.Lemmas.eval_lift_bcount {S S' : Sig} (p : AccessPattern S) {σ : Subst S S' []}
    {c : Ctx R S} {c' : Ctx R S'} (h : σ.Agree c c' ()) {Γ : List Ty} (ρ : Env R Γ) (j : Expr S' Γ .int) :
    ((p.lift σ).bcount j).eval c' ρ = (p.bcount (Γ := [.int]) (.var .here)).eval c (j.eval c' ρ, ()) :=
  (Expr.Lemmas.eval_inst (ρ := ((j.eval c' ρ, ()) : Env R [.int])) (fun v => by cases v with
    | here => rfl
    | there v => exact nomatch v) _).trans
    (Expr.Lemmas.eval_subst h (Γ := [.int]) (j.eval c' ρ, ()) _)

/-- The backward position of a lifted pattern at its arguments. -/
theorem AccessPattern.Lemmas.eval_lift_bwd {S S' : Sig} (p : AccessPattern S) {σ : Subst S S' []}
    {c : Ctx R S} {c' : Ctx R S'} (h : σ.Agree c c' ()) {Γ : List Ty} (ρ : Env R Γ) (j k : Expr S' Γ .int) :
    ((p.lift σ).bwd j k).eval c' ρ
      = (p.bwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).eval c (j.eval c' ρ, k.eval c' ρ, ()) :=
  (Expr.Lemmas.eval_inst (ρ := ((j.eval c' ρ, k.eval c' ρ, ()) : Env R [.int, .int])) (fun v => by
    rcases v with _ | v
    · rfl
    rcases v with _ | v
    · rfl
    · exact nomatch v) _).trans
    (Expr.Lemmas.eval_subst h (Γ := [.int, .int]) (j.eval c' ρ, k.eval c' ρ, ()) _)

/-- **The expression of a slot computes its value**, in a context that agrees with the context of the pattern. -/
theorem AccessPattern.Lemmas.eval_slotE {S S' : Sig} (p : AccessPattern S) {σ : Subst S S' []} {c : Ctx R S}
    {c' : Ctx R S'} (h : σ.Agree c c' ()) (hgid : c'.gid = c.gid) {Δ : List Ty} (δ : Env R Δ)
    (x : Var S'.bufs .real) (k : Nat) :
    (p.slotE σ x k).eval c' δ = p.slotVal c (c'.bufs.get x) k := by
  unfold AccessPattern.slotE AccessPattern.slotVal
  simp only [Expr.eval, AccessPattern.Lemmas.eval_lift_fcount p h, AccessPattern.Lemmas.eval_lift_fwd p h, hgid]
  rfl

/-- **The value of a slot is the forward term of the relation**, for a pattern that computes it. -/
theorem AccessPattern.Lemmas.slotVal_eq {S : Sig} {I J : Type} {p : AccessPattern S} {r : KernelLang.Rel I J}
    {encI : I → Nat} {encJ : J → Nat} {c : Ctx R S} (hC : p.Computes r encI encJ c) (i : I)
    (hi : c.gid = encI i) (x : BufView R .real) (k : Nat) :
    p.slotVal c x k = if k < r.fcount i then r.fterm (fun _ _ j => x.read (encJ j : Int)) i k else 0 := by
  unfold AccessPattern.slotVal
  have hg : (Expr.var (S := S) (.here : Var [.int] .int)).eval c (((c.gid : Nat) : Int), ()) = (encI i : Int) := by
    show ((c.gid : Nat) : Int) = _
    rw [hi]
  rw [hC.eval_fcount (Γ := [.int]) _ (.var .here) i hg]
  by_cases hk : k < r.fcount i
  · rw [ite_eq_left hk]
    have hd : Cmp.evalInt .lt ((k : Nat) : Int) ((r.fcount i : Nat) : Int) = true := by
      simp only [Cmp.evalInt, decide_eq_true_eq]
      exact_mod_cast hk
    rw [hd]
    exact AccessPattern.Lemmas.Computes.read_fwd hC x (Γ := [.int, .int]) (((c.gid : Nat) : Int), (k : Int), ())
      (.var .here) (.var (.there .here)) i k (by show ((c.gid : Nat) : Int) = _; rw [hi]) rfl hk
  · rw [ite_eq_right hk]
    have hd : Cmp.evalInt .lt ((k : Nat) : Int) ((r.fcount i : Nat) : Int) = false := by
      simp only [Cmp.evalInt, decide_eq_false_iff_not]
      exact_mod_cast hk
    rw [hd]
    rfl

/-! ### Slices of a small array -/

/-- **The slices of a small array**: the values of the variables of `sliceE`. -/
def sliceEnv {α : Type 2} (sl : α → Nat) {n : Nat} (V : SmallTensor R h(n)) :
    (ps : List α) → (off : Nat) → Env R (ps.map fun p => Ty.vec (sl p))
  | [], _ => ()
  | p :: ps, off =>
    ((SmallTensor.ofFlat fun k => vcomp V ((off + k.val : Nat) : Int) : SmallTensor R h(sl p)),
      sliceEnv sl V ps (off + sl p))

/-- The expression of a slice computes the slice. -/
theorem Lemmas.eval_sliceE {S : Sig} {Δ : List Ty} {n : Nat} {α : Type 2} (sl : α → Nat) (c : Ctx R S)
    (δ : Env R Δ) (v : Expr S Δ (.vec n)) :
    ∀ (ps : List α) (off : Nat) {τ : Ty} (u : Var (ps.map fun p => Ty.vec (sl p)) τ),
      (sliceE sl v ps off u).eval c δ = (sliceEnv sl (v.eval c δ) ps off).get u
  | _ :: _, _, _, .here => rfl
  | _ :: ps, _, _, .there u => Lemmas.eval_sliceE sl c δ v ps _ u

end Model

namespace PatternKernel

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (K : PatternKernel)

/-- The context of the patterns at the item at the position `i` of a launch with the extents `od`. -/
@[reducible] def bctx (params : Env R K.params) (B : Bufs R K.bufs) (i : Nat) (od : List Nat) : Ctx R K.base :=
  { params := params, bufs := B, gid := i, odims := od }

/-- The context of an assembled program: the buffers `P` in front of the buffers of the context `c` of the
patterns. -/
@[reducible] def pctx {pre : List Ty} (c : Ctx R K.base) (P : Bufs R pre) : Ctx R (K.sigP pre) :=
  { params := c.params, bufs := Bufs.append P c.bufs, gid := c.gid, odims := c.odims }

/-- The slot values of an item over all the inputs, as a list. -/
def slotValList (c : Ctx R K.base) (X : Bufs R K.xTys) : List R :=
  K.inputs.flatMap fun px => (List.range px.1.slots).map fun k => px.1.slotVal c (X.get px.2) k

/-- **The slot values of an item**, over all the inputs: the slots of the first input, then those of the
second, … -/
def slotVals (c : Ctx R K.base) (X : Bufs R K.xTys) : SmallTensor R h(K.slots) :=
  SmallTensor.ofFlat fun k => (K.slotValList c X).getD k.val 0

/-- The context of the local function at the slot values `V`: its slot arrays are the slices of `V`. -/
@[reducible] def lctx (c : Ctx R K.base) (V : SmallTensor R h(K.slots)) : Ctx R K.lsig :=
  { params := Env.append (sliceEnv AccessPattern.slots V K.pats 0) c.params, bufs := c.bufs, gid := c.gid,
    odims := c.odims }

/-- **The value of the local function** of an item at the slot values `V`: its outputs. -/
def localVal (c : Ctx R K.base) (V : SmallTensor R h(K.slots)) : SmallTensor R h(K.outs) :=
  K.fn.eval (K.lctx c V) ()

namespace Lemmas

/-- The context of an assembled program agrees with the context of the patterns. -/
theorem wk_agree (pre : List Ty) (c : Ctx R K.base) (P : Bufs R pre) : (K.wk pre).Agree c (K.pctx c P) () where
  param _ := rfl
  buf b := Bufs.Lemmas.get_append_inr pre b P c.bufs
  gid := rfl
  gaxis _ _ := rfl
  odim _ := rfl

/-- The local function in an assembled program agrees with the local function at the slot values that the
local `slot` holds. -/
theorem fnSubst_agree (pre : List Ty) {Δ : List Ty} (slot : Var Δ (.vec K.slots)) (c : Ctx R K.base)
    (P : Bufs R pre) (δ : Env R Δ) :
    (K.fnSubst pre slot).Agree (K.lctx c (δ.get slot)) (K.pctx c P) δ where
  param v := by
    rcases Var.Lemmas.split_spec K.slotTys v with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simp only [fnSubst, Var.Lemmas.split_inl_eq]
      exact (NumLean.KernelLang.Lemmas.eval_sliceE AccessPattern.slots (K.pctx c P) δ (.var slot) K.pats 0 u).trans
        (Env.Lemmas.get_append_inl u _ _).symm
    · simp only [fnSubst, Var.Lemmas.split_inr_eq]
      exact (Env.Lemmas.get_append_inr K.slotTys u _ _).symm
  buf b := Bufs.Lemmas.get_append_inr pre b P c.bufs
  gid := rfl
  gaxis _ _ := rfl
  odim _ := rfl

/-- **The expression of the slot values computes them**, in the context of an assembled program in which the
buffer of the input `x` is at `emb x`. -/
theorem eval_slotE (pre : List Ty) (emb : Var K.xTys .real → Var pre .real) {Δ : List Ty} (c : Ctx R K.base)
    (P : Bufs R pre) (X : Bufs R K.xTys) (hX : ∀ x, P.get (emb x) = X.get x) (δ : Env R Δ) :
    (K.slotE pre emb).eval (K.pctx c P) δ = K.slotVals c X := by
  unfold slotE slotVals slotValList slotList
  simp only [Expr.eval]
  congr 1
  funext k
  have e : ∀ l : List (Expr (K.sigP pre) Δ .real),
      (l.getD k.val (.litNat 0)).eval (K.pctx c P) δ = (l.map fun e => e.eval (K.pctx c P) δ).getD k.val 0 := by
    intro l
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[k.val]? <;> rfl
  rw [e, List.map_flatMap]
  congr 2
  funext px
  rw [List.map_map]
  congr 1
  funext q
  show (px.1.slotE (K.wk pre) (Var.inl (emb px.2)) q).eval (K.pctx c P) δ = _
  rw [AccessPattern.Lemmas.eval_slotE px.1 (wk_agree K pre c P) rfl δ]
  show px.1.slotVal c (Bufs.get (Var.inl (emb px.2)) (Bufs.append P c.bufs)) q = _
  rw [Bufs.Lemmas.get_append_inl, hX]

/-- A component of the slot values. -/
theorem getFlat_slotVals (c : Ctx R K.base) (X : Bufs R K.xTys) (k : Fin (h(K.slots)).numel) :
    (K.slotVals c X).getFlat k = (K.slotValList c X).getD k.val 0 :=
  SmallTensor.Lemmas.getFlat_ofFlat _ k

omit [ROps R] [SmallTensorOps R Rt] in
/-- The slots of an input are among the slots of the item. -/
theorem off_add_lt {a : Nat} {p : AccessPattern K.base} {x : Var K.xTys .real} (ha : K.inputs[a]? = some (p, x))
    {k : Nat} (hk : k < p.slots) : K.off a + k < K.slots :=
  blocks_lt (fun px : AccessPattern K.base × Var K.xTys .real => px.1.slots) K.inputs a (p, x) ha k hk

omit [ROps R] [SmallTensorOps R Rt] in
/-- **Every slot of an item is a slot of an input.** -/
theorem slot_cases (q : Nat) (hq : q < K.slots) :
    ∃ (a : Nat) (p : AccessPattern K.base) (x : Var K.xTys .real) (k : Nat),
      K.inputs[a]? = some (p, x) ∧ k < p.slots ∧ q = K.off a + k := by
  obtain ⟨a, ⟨p, x⟩, k, ha, hk, e⟩ :=
    blocks_cases (fun px : AccessPattern K.base × Var K.xTys .real => px.1.slots) K.inputs q hq
  exact ⟨a, p, x, k, ha, hk, e⟩

/-- **The slot `k` of the input number `a`** is the slot `K.off a + k` of the item. -/
theorem slotVals_block (c : Ctx R K.base) (X : Bufs R K.xTys) {a : Nat} {p : AccessPattern K.base}
    {x : Var K.xTys .real} (ha : K.inputs[a]? = some (p, x)) {k : Nat} (hk : k < p.slots) :
    (K.slotVals c X).getFlat ⟨K.off a + k, off_add_lt K ha hk⟩ = p.slotVal c (X.get x) k :=
  (getFlat_slotVals K c X _).trans
    (getD_blocks (fun px : AccessPattern K.base × Var K.xTys .real => px.1.slots)
      (fun px k => px.1.slotVal c (X.get px.2) k) 0 K.inputs a (p, x) ha k hk)

/-- **What an item of the forward program computes**: the local function at the slot values of the item. -/
theorem forward_evalAt (params : Env R K.params) (X : Bufs R K.xTys) (B : Bufs R K.bufs) (i : Nat)
    (od : List Nat) :
    K.forward.evalAt params (Bufs.append X B) i od
      = K.localVal (K.bctx params B i od) (K.slotVals (K.bctx params B i od) X) := by
  have hs := eval_slotE K K.xTys id (K.bctx params B i od) X X (fun _ => rfl) (Δ := []) ()
  have ha := fnSubst_agree K K.xTys (Δ := [.vec K.outs, .vec K.slots]) (.there .here) (K.bctx params B i od) X
    ((SmallTensor.const (0 : R) : SmallTensor R h(K.outs)), K.slotVals (K.bctx params B i od) X, ())
  have e := Body.Lemmas.eval_toAssign_nil ha (.here : Var [.vec K.outs, .vec K.slots] (.vec K.outs)) K.fn
  unfold ElemKernel.evalAt forward
  simp only [Body.eval, Expr.eval]
  rw [show (K.slotE K.xTys (Δ := []) id).eval
      ({ params := params, bufs := Bufs.append X B, gid := i, odims := od } : Ctx R (K.sigP K.xTys)) ()
        = K.slotVals (K.bctx params B i od) X from hs]
  rw [show (litNatVal 0 : R) = 0 from rfl, e]
  rfl

/-! ### Launch B -/

/-- The position in the slot buffer of the launch of the position `i * s + k` of a pattern with `s` slots. -/
theorem eval_slotPosE {S' : Sig} {Γ : List Ty} (c' : Ctx R S') (ρ : Env R Γ) (s S off : Nat)
    (e : Expr S' Γ .int) (i k : Nat) (hk : k < s) (he : e.eval c' ρ = ((i * s + k : Nat) : Int)) :
    (slotPosE s S off e).eval c' ρ = ((i * S + off + k : Nat) : Int) := by
  have h1 := Rel.Lemmas.encSlot_tdiv (I := Nat) id s i k hk
  have h2 := Rel.Lemmas.encSlot_tmod (I := Nat) id s i k hk
  have e0 : Rel.encSlot (I := Nat) id s (some (i, k)) = ((i * s + k : Nat) : Int) := rfl
  rw [e0] at h1 h2
  unfold slotPosE
  simp only [Expr.eval, he, IBin.eval, Cmp.evalInt, h1, h2]
  have : decide (((i * s + k : Nat) : Int) < 0) = false := by
    rw [decide_eq_false_iff_not]
    omega
  rw [this]
  show _ = _
  simp only [Bool.cond_false, id]
  push_cast
  ring

/-- Nothing stays nothing. -/
theorem eval_slotPosE_neg {S' : Sig} {Γ : List Ty} (c' : Ctx R S') (ρ : Env R Γ) (s S off : Nat)
    (e : Expr S' Γ .int) (he : e.eval c' ρ = -1) : (slotPosE s S off e).eval c' ρ = -1 := by
  unfold slotPosE
  simp only [Expr.eval, he, Cmp.evalInt]
  rfl

/-- **What the item `j` of launch B returns**: `dx[j]` plus the entries of the slot buffer `a` at the positions
of the pairs that the backward slots of `j` name, added in the order of the slots; for a pattern that computes
the relation `r`. -/
theorem gatherT_evalAt {I J : Type} (p : AccessPattern K.base) (off : Nat) (params : Env R K.params)
    (a dx : BufView R .real) (B : Bufs R K.bufs) (j : Nat) (od : List Nat) (r : KernelLang.Rel I J)
    (encI : I → Nat) (encJ : J → Nat) (jj : J) (hj : j = encJ jj)
    (hC : p.Computes r encI encJ (K.bctx params B j od)) :
    (K.gatherT p off).evalAt params (a, dx, B) j od
      = accSum (dx.read (j : Int))
          (r.bterm (fun i k _ => a.read ((encI i * K.slots + off + k : Nat) : Int)) jj) (r.bcount jj) := by
  have hag := wk_agree K [.real, .real] (K.bctx params B j od) (a, dx, ())
  have hC' := AccessPattern.Lemmas.Computes.lift hC hag
  have hb : ∀ acc : R, ((p.lift (K.wk [.real, .real])).bcount (Γ := [.real]) .gid).eval
      (K.pctx (K.bctx params B j od) (a, dx, ())) (acc, ()) = (r.bcount jj : Int) :=
    fun acc => hC'.eval_bcount (Γ := [.real]) (acc, ()) .gid jj (by show ((j : Nat) : Int) = _; rw [hj])
  -- the term of a round of the loop
  let f : Int → R := fun k => a.read ((slotPosE (S' := K.sigP [.real, .real]) (Γ := [.int]) p.slots K.slots off
    (.var .here)).eval (K.pctx (K.bctx params B j od) (a, dx, ()))
      (((p.lift (K.wk [.real, .real])).bwd (Γ := [.int]) .gid (.var .here)).eval
        (K.pctx (K.bctx params B j od) (a, dx, ())) (k, ()), ()))
  have hstep : ∀ (k : Int) (ρ : Env R [.real]),
      ((Stmt.letMut ((p.lift (K.wk [.real, .real])).bwd (Γ := [.int, .real]) .gid (.var .here))
        (.assign (.there (.there .here))
          (.rbin .add (.var (.there (.there .here)))
            (.load .here (slotPosE p.slots K.slots off (.var .here)))))).eval
        (K.pctx (K.bctx params B j od) (a, dx, ())) (k, ρ)).2 = (ρ.1 + f k, ρ.2) := by
    intro k ρ
    have e1 : ((p.lift (K.wk [.real, .real])).bwd (Γ := [.int, .real]) .gid (.var .here)).eval
        (K.pctx (K.bctx params B j od) (a, dx, ())) (k, ρ)
          = ((p.lift (K.wk [.real, .real])).bwd (Γ := [.int]) .gid (.var .here)).eval
            (K.pctx (K.bctx params B j od) (a, dx, ())) (k, ()) := by
      rw [AccessPattern.Lemmas.eval_lift_bwd p hag, AccessPattern.Lemmas.eval_lift_bwd p hag]
      rfl
    simp only [Stmt.eval, Expr.eval, e1]
    rfl
  have key := NumLean.KernelLang.Lemmas.forLoop_acc_fst (β := Unit) 0 (r.bcount jj) f (dx.read (j : Int), ())
  simp only [Int.zero_add] at key
  have hmain : (K.gatherT p off).evalAt params (a, dx, B) j od
      = accSum (dx.read (j : Int)) (fun k => f (k : Nat)) (r.bcount jj) := by
    show (forLoop (0 : Int)
      (((p.lift (K.wk [.real, .real])).bcount (Γ := [.real]) .gid).eval
        (K.pctx (K.bctx params B j od) (a, dx, ())) (dx.read (j : Int), ()) - 0).toNat
      (fun i (ρ : Env R [.real]) =>
        ((Stmt.letMut ((p.lift (K.wk [.real, .real])).bwd (Γ := [.int, .real]) .gid (.var .here))
          (.assign (.there (.there .here))
            (.rbin .add (.var (.there (.there .here)))
              (.load .here (slotPosE p.slots K.slots off (.var .here)))))).eval
          (K.pctx (K.bctx params B j od) (a, dx, ())) (i, ρ)).2) (dx.read (j : Int), ())).1 = _
    simp only [hb, hstep, Int.sub_zero, Int.toNat_natCast]
    exact congrArg Prod.fst key
  rw [hmain]
  refine NumLean.KernelLang.Lemmas.accSum_congr _ _ fun k' hk' => ?_
  have hbw := hC'.eval_bwd (Γ := [.int]) ((k' : Int), ()) .gid (.var .here) jj k'
    (by show ((j : Nat) : Int) = _; rw [hj]) rfl hk'
  show a.read _ = _
  unfold Rel.bterm
  cases hr : r.bwd jj k' with
  | none =>
    rw [hr] at hbw
    rw [eval_slotPosE_neg _ _ _ _ _ _ (by exact hbw)]
    exact Rel.Lemmas.read_neg_one a
  | some ik =>
    obtain ⟨i, k⟩ := ik
    rw [hr] at hbw
    have hk : k < p.slots := AccessPattern.Lemmas.Computes.slot_lt hC hk' hr
    rw [eval_slotPosE _ _ _ _ _ _ (encI i) k hk (by exact hbw)]

/-- **The launch of `K.gatherT` may store into `dx`**, its input buffer number `1`: an item loads `dx` at its
own position only, and the pattern loads the buffers of the kernel. For every pattern. -/
theorem gatherT_inPlace (p : AccessPattern K.base) (off : Nat) (params : Env R K.params)
    (bufs : Bufs R (K.sigP [.real, .real]).bufs) (gdims : List Nat) (m : Nat) :
    (K.gatherT p off).toKernel.InPlace params bufs gdims 1 m := by
  refine ElemKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ fun c => ?_
  have hag : (K.wk [.real, .real]).Agree
      ({ params := c.params, bufs := c.bufs.2.2, gid := c.gid, odims := c.odims } : Ctx R K.base) c () :=
    ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  -- the loads of the pattern are from the buffers of the kernel, which are behind `a` and `dx`
  have hp : ∀ {Γ : List Ty} (ρ : Env R Γ) (e : Expr K.base Γ .int),
      (e.subst (K.wk [.real, .real])).Loads
        (fun {_} (b : Var (K.sigP [.real, .real]).bufs _) q => b.idx = 1 → q = (c.gid : Int)) c
        (Env.append ρ ()) := by
    intro Γ ρ e
    refine Expr.Lemmas.loads_subst (σ := K.wk [.real, .real]) (P := fun {_} _ _ => True) hag
      (fun b i _ hb => ?_) (fun _ => trivial) ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩ ρ e
      (Expr.Lemmas.loads_of_mem ρ e fun _ _ _ => trivial)
    simp [wk, Var.inr, Var.idx] at hb
  unfold gatherT
  simp only [Body.Loads, Stmt.Loads, Expr.Loads, true_and, and_true]
  refine ⟨fun _ => rfl, ⟨?_, fun k _ => ⟨?_, ?_⟩⟩⟩
  · exact Expr.Lemmas.loads_inst (ρ := ((c.gid : Int), ())) (fun v => by cases v with
      | here => rfl
      | there v => exact nomatch v) (fun v => by cases v with
      | here => trivial
      | there v => exact nomatch v) _ (hp (Γ := [.int]) (_, ()) _)
  · exact Expr.Lemmas.loads_inst (ρ := (((c.gid : Int), _, ()) : Env R [.int, .int])) (fun v => by
      rcases v with _ | v
      · rfl
      rcases v with _ | v
      · rfl
      · exact nomatch v) (fun v => by
      rcases v with _ | v
      · trivial
      rcases v with _ | v
      · trivial
      · exact nomatch v) _ (hp (Γ := [.int, .int]) (_, _, ()) _)
  · unfold slotPosE
    simp [Expr.Loads, Var.idx]

end Lemmas

end PatternKernel

end NumLean.KernelLang
