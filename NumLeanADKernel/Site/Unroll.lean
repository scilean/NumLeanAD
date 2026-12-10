/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Site.Literals
public import NumLean.Kernel.IR.EvalLemmas

/-!
# The loops of a kernel with literal bounds, as their iterations

A fold over a row with a fixed number of entries, `Fin.foldl 3 fun s k => s + x[i, k] * x[i, k]`, compiles to a
loop `for k in [0, 3)` whose reads are `load x (k + 3 * gid)`: where in the row a read is depends on the loop
variable, so a transformation that looks at the index expression of a read does not see it (`Site/Reads.lean`).
This file writes such a loop as its iterations, each with its index as a literal:

* `Expr.known Lk e`: the expression with the locals that hold a known integer (`Lk`, a `ParamLit` for every
  local) replaced by the literal;
* `Stmt.unroll Lk`, `Body.unroll Lk`, `ElemKernel.unroll`: **the program with every loop whose bounds are literals
  (`Expr.litVal?`) and that has at most `unrollMax` iterations replaced by its iterations**: iteration `k` is
  the body under the declaration of its index as the literal `lo + k`, and in the body the index is that literal.
  A loop inside an unrolled loop whose bounds are the index of the outer one is unrolled too;
* `Stmt.unrollOk`: the check that a local which is known is not assigned (the index of a loop that is unrolled),
  and `Stmt.Lemmas.eval_unroll`, `Body.Lemmas.eval_unroll`: a program that passes it computes the same;
* `ElemKernel.Lemmas.run_unroll`: the launches are the same, and `Tensor.Lemmas.ofFnK_eq_launch_lits_unroll`:
  **a site is the launch of its kernel with the literals of the site in the program and its loops unrolled**.

In every model, with no law of the scalar.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- The expression of a local: the local, or the literal that it holds. -/
def ParamLit.localExpr {Γ : List Ty} : {τ : Ty} → ParamLit τ → Var Γ τ → Expr S Γ τ
  | _, .keep, v => .var v
  | _, .lit n, _ => .litInt n

/-- Nothing is known. -/
def ParamLit.isKeep : {τ : Ty} → ParamLit τ → Bool
  | _, .keep => true
  | _, .lit _ => false

/-- **The expression with the locals that hold a known integer replaced by the literal.** -/
def Expr.known {Γ : List Ty} (Lk : {τ : Ty} → Var Γ τ → ParamLit τ) {τ : Ty} (e : Expr S Γ τ) : Expr S Γ τ :=
  e.inst fun v => (Lk v).localExpr v

/-- The integer of a literal. (`Expr.constInt?` also takes an expression made of literals, but it does not
evaluate by definition, which the check of the unrolling of a site needs.) -/
def Expr.litVal? {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .litInt n => some n
  | _, _ => none

/-- The most iterations of a loop that is unrolled. -/
def unrollMax : Nat := 16

/-- The statements `g 0`, …, `g (n - 1)` in sequence. -/
def Stmt.seqN {Γ : List Ty} (g : Nat → Stmt S Γ) : Nat → Stmt S Γ
  | 0 => .skip
  | n + 1 => .seq (Stmt.seqN g n) (g n)

/-- **The statement with its loops of literal bounds as their iterations** (the module docstring); `Lk` is what
is known of the locals. -/
def Stmt.unroll : {Γ : List Ty} → ({τ : Ty} → Var Γ τ → ParamLit τ) → Stmt S Γ → Stmt S Γ
  | _, _, .skip => .skip
  | _, Lk, .seq a b => .seq (a.unroll Lk) (b.unroll Lk)
  | _, Lk, .assign v e => .assign v (e.known Lk)
  | _, Lk, .setComp v k e => .setComp v (k.known Lk) (e.known Lk)
  | _, Lk, .letMut e rest => .letMut (e.known Lk) (rest.unroll (Var.cons (motive := ParamLit) .keep Lk))
  | _, Lk, .ite c t e => .ite (c.known Lk) (t.unroll Lk) (e.unroll Lk)
  | _, Lk, .forRange lo hi body =>
    match (lo.known Lk).litVal?, (hi.known Lk).litVal? with
    | some l, some h =>
      if (h - l).toNat ≤ unrollMax then
        Stmt.seqN (fun k => .letMut (.litInt (l + (k : Nat)))
          (body.unroll (Var.cons (motive := ParamLit) (.lit (l + (k : Nat))) Lk))) (h - l).toNat
      else .forRange (lo.known Lk) (hi.known Lk) (body.unroll (Var.cons (motive := ParamLit) .keep Lk))
    | _, _ => .forRange (lo.known Lk) (hi.known Lk) (body.unroll (Var.cons (motive := ParamLit) .keep Lk))
  | _, Lk, .store b i e => .store b (i.known Lk) (e.known Lk)

/-- **The check of the unrolling**: a local that is known is not assigned. -/
def Stmt.unrollOk : {Γ : List Ty} → ({τ : Ty} → Var Γ τ → ParamLit τ) → Stmt S Γ → Bool
  | _, _, .skip => true
  | _, Lk, .seq a b => a.unrollOk Lk && b.unrollOk Lk
  | _, Lk, .assign v _ => (Lk v).isKeep
  | _, Lk, .setComp v _ _ => (Lk v).isKeep
  | _, Lk, .letMut _ rest => rest.unrollOk (Var.cons (motive := ParamLit) .keep Lk)
  | _, Lk, .ite _ t e => t.unrollOk Lk && e.unrollOk Lk
  | _, Lk, .forRange lo hi body =>
    match (lo.known Lk).litVal?, (hi.known Lk).litVal? with
    | some l, some h =>
      if (h - l).toNat ≤ unrollMax then
        (List.range (h - l).toNat).all fun k =>
          body.unrollOk (Var.cons (motive := ParamLit) (.lit (l + (k : Nat))) Lk)
      else body.unrollOk (Var.cons (motive := ParamLit) .keep Lk)
    | _, _ => body.unrollOk (Var.cons (motive := ParamLit) .keep Lk)
  | _, _, .store _ _ _ => true

/-- The body with its loops of literal bounds as their iterations. -/
def Body.unroll : {Γ : List Ty} → {τ : Ty} → ({τ : Ty} → Var Γ τ → ParamLit τ) → Body S Γ τ → Body S Γ τ
  | _, _, Lk, .ret e => .ret (e.known Lk)
  | _, _, Lk, .letMut e rest => .letMut (e.known Lk) (rest.unroll (Var.cons (motive := ParamLit) .keep Lk))
  | _, _, Lk, .seq s rest => .seq (s.unroll Lk) (rest.unroll Lk)

/-- The check of the unrolling of a body. -/
def Body.unrollOk : {Γ : List Ty} → {τ : Ty} → ({τ : Ty} → Var Γ τ → ParamLit τ) → Body S Γ τ → Bool
  | _, _, _, .ret _ => true
  | _, _, Lk, .letMut _ rest => rest.unrollOk (Var.cons (motive := ParamLit) .keep Lk)
  | _, _, Lk, .seq s rest => s.unrollOk Lk && rest.unrollOk Lk

/-- **The kernel with its loops of literal bounds as their iterations.** -/
def ElemKernel.unroll {out : Ty} (k : ElemKernel out) : ElemKernel out where
  sig := k.sig
  body := k.body.unroll (fun {_} v => nomatch v)

/-- The check of the unrolling of a kernel. -/
def ElemKernel.unrollOk {out : Ty} (k : ElemKernel out) : Bool :=
  Body.unrollOk (Γ := []) (fun {_} v => nomatch v) k.body

section Eval

variable {c : Ctx R S}

/-- A literal evaluates to its integer. -/
theorem Expr.Lemmas.eval_of_litVal? {Γ : List Ty} {ρ : Env R Γ} (e : Expr S Γ .int) {n : Int}
    (h : e.litVal? = some n) : e.eval c ρ = n := by
  cases e <;> simp_all [Expr.litVal?, Expr.eval]

omit [ROps R] in
/-- What is known of a local that is not known holds. -/
theorem ParamLit.Lemmas.holds_of_isKeep {τ : Ty} (l : ParamLit τ) (h : l.isKeep = true) (a : τ.denote R) :
    l.Holds a := by
  cases l with
  | keep => exact True.intro
  | lit n => exact absurd h (by simp [ParamLit.isKeep])

/-- The expression of a local that holds what is known of it computes the local. -/
theorem ParamLit.Lemmas.eval_localExpr {Γ : List Ty} {τ : Ty} (l : ParamLit τ) (v : Var Γ τ) (ρ : Env R Γ)
    (h : l.Holds (ρ.get v)) : (l.localExpr (S := S) v).eval c ρ = ρ.get v := by
  cases l with
  | keep => rfl
  | lit n => exact h.symm

/-- **An expression with the literals of its locals computes the same**, at locals that hold them. -/
theorem Expr.Lemmas.eval_known {Γ : List Ty} {Lk : {τ : Ty} → Var Γ τ → ParamLit τ} {ρ : Env R Γ}
    (hρ : ∀ {τ : Ty} (v : Var Γ τ), (Lk v).Holds (ρ.get v)) {τ : Ty} (e : Expr S Γ τ) :
    (e.known Lk).eval c ρ = e.eval c ρ :=
  Expr.Lemmas.eval_inst (fun v => ParamLit.Lemmas.eval_localExpr (Lk v) v ρ (hρ v)) e

omit [ROps R] in
/-- The locals hold what is known of them after an assignment to a local that is not known. -/
theorem ParamLit.Lemmas.holds_set {Γ : List Ty} {Lk : {τ : Ty} → Var Γ τ → ParamLit τ} {ρ : Env R Γ}
    (hρ : ∀ {τ : Ty} (v : Var Γ τ), (Lk v).Holds (ρ.get v)) {σ : Ty} (v : Var Γ σ) (hk : (Lk v).isKeep = true)
    (x : σ.denote R) : ∀ {τ : Ty} (w : Var Γ τ), (Lk w).Holds ((ρ.set v x).get w) := by
  intro τ w
  by_cases h : v.idx = w.idx
  · obtain ⟨rfl, rfl⟩ := Var.Lemmas.eq_of_idx v w h
    exact ParamLit.Lemmas.holds_of_isKeep _ hk _
  · rw [Env.Lemmas.get_set_ne v w x ρ h]
    exact hρ w

/-- The iterations of a loop in sequence compute the loop. -/
theorem Stmt.Lemmas.eval_seqN {Γ : List Ty} (g : Nat → Stmt S Γ) (lo : Int) (step : Int → Env R Γ → Env R Γ)
    (P : Env R Γ → Prop) (ρ : Env R Γ) (h0 : P ρ) :
    ∀ n : Nat, (∀ k : Nat, k < n → ∀ ρ' : Env R Γ, P ρ' →
        (g k).eval c ρ' = step (lo + (k : Nat)) ρ' ∧ P (step (lo + (k : Nat)) ρ')) →
      (Stmt.seqN g n).eval c ρ = forLoop lo n step ρ ∧ P (forLoop lo n step ρ)
  | 0, _ => ⟨rfl, h0⟩
  | n + 1, h => by
    obtain ⟨he, hp⟩ := Stmt.Lemmas.eval_seqN g lo step P ρ h0 n fun k hk => h k (Nat.lt_succ_of_lt hk)
    obtain ⟨hs, hq⟩ := h n (Nat.lt_succ_self n) _ hp
    rw [Lemmas.forLoop_succ]
    exact ⟨by simp only [Stmt.seqN, Stmt.eval, he, hs], hq⟩

/-- Two loops whose steps agree where an invariant holds, and keep it, compute the same. -/
theorem Lemmas.forLoop_congr_inv {α : Type} (P : α → Prop) (lo : Int) (step step' : Int → α → α) (a : α)
    (h0 : P a) (h : ∀ (i : Int) (a : α), P a → step' i a = step i a ∧ P (step i a)) :
    ∀ n : Nat, forLoop lo n step' a = forLoop lo n step a ∧ P (forLoop lo n step a)
  | 0 => ⟨rfl, h0⟩
  | n + 1 => by
    obtain ⟨he, hp⟩ := Lemmas.forLoop_congr_inv P lo step step' a h0 h n
    obtain ⟨hs, hq⟩ := h (lo + n) _ hp
    rw [Lemmas.forLoop_succ, Lemmas.forLoop_succ, he, hs]
    exact ⟨rfl, hq⟩

/-- **A statement that passes the check computes the same after the unrolling**, at locals that hold what is
known of them; and they hold it after the statement. -/
theorem Stmt.Lemmas.eval_unroll {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (Lk : {τ : Ty} → Var Γ τ → ParamLit τ), s.unrollOk Lk = true →
      ∀ ρ : Env R Γ, (∀ {τ : Ty} (v : Var Γ τ), (Lk v).Holds (ρ.get v)) →
        (s.unroll Lk).eval c ρ = s.eval c ρ ∧ ∀ {τ : Ty} (v : Var Γ τ), (Lk v).Holds ((s.eval c ρ).get v) := by
  induction s with
  | skip => exact fun _ _ ρ hρ => ⟨rfl, hρ⟩
  | seq a b iha ihb =>
    intro Lk hok ρ hρ
    simp only [Stmt.unrollOk, Bool.and_eq_true] at hok
    obtain ⟨ha, hia⟩ := iha Lk hok.1 ρ hρ
    obtain ⟨hb, hib⟩ := ihb Lk hok.2 _ hia
    exact ⟨by simp only [Stmt.unroll, Stmt.eval, ha, hb], hib⟩
  | assign v e =>
    intro Lk hok ρ hρ
    exact ⟨by simp only [Stmt.unroll, Stmt.eval, Expr.Lemmas.eval_known hρ e],
      ParamLit.Lemmas.holds_set hρ v hok _⟩
  | setComp v k e =>
    intro Lk hok ρ hρ
    exact ⟨by simp only [Stmt.unroll, Stmt.eval, Expr.Lemmas.eval_known hρ k, Expr.Lemmas.eval_known hρ e],
      ParamLit.Lemmas.holds_set hρ v hok _⟩
  | letMut e rest ih =>
    intro Lk hok ρ hρ
    obtain ⟨h1, hi⟩ := ih _ hok (e.eval c ρ, ρ)
      (ParamLit.Lemmas.holds_cons R .keep Lk (e.eval c ρ) ρ True.intro hρ)
    exact ⟨by simp only [Stmt.unroll, Stmt.eval, Expr.Lemmas.eval_known hρ e, h1], fun v => hi (.there v)⟩
  | ite k t e iht ihe =>
    intro Lk hok ρ hρ
    simp only [Stmt.unrollOk, Bool.and_eq_true] at hok
    simp only [Stmt.unroll, Stmt.eval, Expr.Lemmas.eval_known hρ k]
    cases k.eval c ρ with
    | true => exact iht Lk hok.1 ρ hρ
    | false => exact ihe Lk hok.2 ρ hρ
  | forRange lo hi body ih =>
    intro Lk hok ρ hρ
    -- the loop that stays a loop
    have keep : body.unrollOk (Var.cons (motive := ParamLit) .keep Lk) = true →
        (Stmt.forRange (lo.known Lk) (hi.known Lk)
            (body.unroll (Var.cons (motive := ParamLit) .keep Lk))).eval c ρ = (Stmt.forRange lo hi body).eval c ρ
          ∧ ∀ {τ : Ty} (v : Var _ τ), (Lk v).Holds (((Stmt.forRange lo hi body).eval c ρ).get v) := by
      intro hb
      simp only [Stmt.eval, Expr.Lemmas.eval_known hρ lo, Expr.Lemmas.eval_known hρ hi]
      exact Lemmas.forLoop_congr_inv (fun ρ' : Env R _ => ∀ {τ : Ty} (v : Var _ τ), (Lk v).Holds (ρ'.get v)) _ _ _ ρ hρ
        (fun i ρ' hρ' => by
          obtain ⟨h1, hi⟩ := ih _ hb (i, ρ') (ParamLit.Lemmas.holds_cons R (σ := .int) .keep Lk i ρ' True.intro hρ')
          exact ⟨congrArg Prod.snd h1, fun v => hi (.there v)⟩) _
    cases hl : (lo.known Lk).litVal? with
    | none => simp only [Stmt.unrollOk, Stmt.unroll, hl] at hok ⊢; exact keep hok
    | some l =>
      cases hh : (hi.known Lk).litVal? with
      | none => simp only [Stmt.unrollOk, Stmt.unroll, hl, hh] at hok ⊢; exact keep hok
      | some h =>
        simp only [Stmt.unrollOk, Stmt.unroll, hl, hh] at hok ⊢
        by_cases hn : (h - l).toNat ≤ unrollMax
        · simp only [hn, ite_true, List.all_eq_true, List.mem_range] at hok ⊢
          have el : lo.eval c ρ = l :=
            (Expr.Lemmas.eval_known hρ lo).symm.trans (Expr.Lemmas.eval_of_litVal? _ hl)
          have eh : hi.eval c ρ = h :=
            (Expr.Lemmas.eval_known hρ hi).symm.trans (Expr.Lemmas.eval_of_litVal? _ hh)
          simp only [Stmt.eval, el, eh]
          refine Stmt.Lemmas.eval_seqN _ l _
            (fun ρ' : Env R _ => ∀ {τ : Ty} (v : Var _ τ), (Lk v).Holds (ρ'.get v)) ρ hρ _ fun k hk ρ' hρ' => ?_
          obtain ⟨h1, hi⟩ := ih _ (hok k hk) (l + (k : Nat), ρ')
            (ParamLit.Lemmas.holds_cons R (.lit (l + (k : Nat))) Lk (l + (k : Nat)) ρ' rfl hρ')
          exact ⟨by simp only [Stmt.eval, Expr.eval, h1], fun v => hi (.there v)⟩
        · simp only [hn, ite_false] at hok ⊢
          exact keep hok
  | store b i e => exact fun _ _ ρ hρ => ⟨rfl, hρ⟩

/-- **A body that passes the check returns the same after the unrolling**, at locals that hold what is known of
them. -/
theorem Body.Lemmas.eval_unroll : ∀ {Γ : List Ty} {τ : Ty} (b : Body S Γ τ)
    (Lk : {τ : Ty} → Var Γ τ → ParamLit τ), b.unrollOk Lk = true →
      ∀ ρ : Env R Γ, (∀ {τ : Ty} (v : Var Γ τ), (Lk v).Holds (ρ.get v)) → (b.unroll Lk).eval c ρ = b.eval c ρ
  | _, _, .ret e, _, _, ρ, hρ => Expr.Lemmas.eval_known hρ e
  | _, _, .letMut e rest, Lk, hb, ρ, hρ => by
    simp only [Body.unroll, Body.eval, Expr.Lemmas.eval_known hρ e]
    exact Body.Lemmas.eval_unroll rest _ hb _ (ParamLit.Lemmas.holds_cons R .keep Lk (e.eval c ρ) ρ True.intro hρ)
  | _, _, .seq s rest, Lk, hb, ρ, hρ => by
    simp only [Body.unrollOk, Bool.and_eq_true] at hb
    obtain ⟨hs, hi⟩ := Stmt.Lemmas.eval_unroll (c := c) s Lk hb.1 ρ hρ
    simp only [Body.unroll, Body.eval, hs]
    exact Body.Lemmas.eval_unroll rest Lk hb.2 _ hi

end Eval

/-- **The element of a work item of the unrolled kernel** is the element of the kernel. -/
theorem ElemKernel.Lemmas.evalAt_unroll {out : Ty} (k : ElemKernel out) (hok : k.unrollOk = true)
    (params : Env R k.sig.params) (B : Bufs R k.sig.bufs) (i : Nat) (od : List Nat) :
    k.unroll.evalAt params B i od = k.evalAt params B i od :=
  Body.Lemmas.eval_unroll (c := { params := params, bufs := B, gid := i, odims := od }) k.body _ hok ()
    (fun v => nomatch v)

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- **The launch of the unrolled kernel is the launch of the kernel.** -/
theorem ElemKernel.Lemmas.run_unroll [KernelOps R] (k : ElemKernel .real) (hok : k.unrollOk = true)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank}
    {sh : Shape q} [TensorIndexType J nJ q sh] : k.unroll.run params ins J = k.run params ins J := by
  ext j
  exact (ElemKernel.Lemmas.getElem_run k.unroll params ins J j).trans
    ((ElemKernel.Lemmas.evalAt_unroll k hok params _ _ _).trans
      (ElemKernel.Lemmas.getElem_run k params ins J j).symm)

end NumLean.KernelLang

namespace NumLean.Tensor

open NumLean.KernelLang

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {J : Type} {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh]

/-- **A site `Tensor.ofFnK f c` of scalars is the launch of its kernel with the literals of the site in the
program and its loops of literal bounds unrolled.** -/
theorem Lemmas.ofFnK_eq_launch_lits_unroll [KernelOps R] (f : J → R) (c : OfFnKernel R f)
    (L : {τ : Ty} → Var c.kernel.sig.params τ → ParamLit τ)
    (hL : ∀ {τ : Ty} (v : Var c.kernel.sig.params τ), (L v).Holds (c.params.get v))
    (hok : (c.kernel.lits L).unrollOk = true) :
    ofFnK f c = (((c.kernel.lits L).unroll).launch c.params c.ins sh.toList nJ).reindex (J := J) rfl :=
  ((show ofFnK f c = c.kernel.run c.params c.ins J from c.result_eq).trans
    ((ElemKernel.Lemmas.run_unroll (c.kernel.lits L) hok c.params c.ins J).trans
      (ElemKernel.Lemmas.run_lits c.kernel L c.params hL c.ins J)).symm).trans
    (ElemKernel.Lemmas.run_eq_launch ((c.kernel.lits L).unroll) c.params c.ins J)

end NumLean.Tensor
