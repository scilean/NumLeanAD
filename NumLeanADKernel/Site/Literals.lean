/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Site.Launch
public import NumLean.Kernel.IR.SubstLemmas

/-!
# The parameters of a kernel that are literals at its launch

`compile_ofFn` makes every number that the body of a site captures a parameter of the kernel, also a number that
is a literal at the site: the staged indices of a small tensor gathered from a row, `⊞ (k : Fin 3) => x[i, k]`,
are three integer parameters that hold `0`, `1`, `2`, and the reads are `load x (p₀ + 3 * gid)`, … That such a
read is in the row of the work item is a fact about the launch (the values of the parameters), not about the
program, so a transformation that looks at the program does not see it (`Site/Reads.lean`).

This file puts the literals back into the program:

* `ParamLit τ`: what is known of a parameter of the type `τ`: nothing (`keep`), or the integer it holds (`lit n`,
  for a parameter of integers); `ParamLit.Holds`: the parameter holds it;
* `Expr.lits`, `Stmt.lits`, `Body.lits`, `ElemKernel.lits`: the program with the parameters that hold a known
  integer replaced by the literal (`Expr.substWith`), and `Lemmas.eval_lits`: at parameters that hold their
  literals it computes the same;
* `ElemKernel.Lemmas.run_lits`: the launches are the same, and `Tensor.Lemmas.ofFnK_eq_launch_lits`: **a site is
  the launch of its kernel with the literals of the site in the program**;
* `ParamLit.Lemmas.holds_nil`, `holds_cons`: the proof that the parameters hold their literals, one parameter at
  a time (`Site/Pattern.lean` builds it for a site).

In every model, with no law of the scalar.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **What is known of a parameter at a launch**: nothing, or the integer that it holds. -/
inductive ParamLit : Ty → Type 2 where
  | keep {τ : Ty} : ParamLit τ
  | lit (n : Int) : ParamLit .int

/-- The expression of a parameter: the parameter, or the literal that it holds. -/
def ParamLit.expr {Γ : List Ty} : {τ : Ty} → ParamLit τ → Var S.params τ → Expr S Γ τ
  | _, .keep, v => .param v
  | _, .lit n, _ => .litInt n

/-- The value `a` of the parameter is what is known of it. -/
def ParamLit.Holds : {τ : Ty} → ParamLit τ → τ.denote R → Prop
  | _, .keep, _ => True
  | _, .lit n, a => a = n

/-- The substitution of the parameters by what is known of them, among the locals `Γ`. -/
def litSubst (L : {τ : Ty} → Var S.params τ → ParamLit τ) (Γ : List Ty) : Subst S S Γ where
  param v := (L v).expr v
  buf b := b
  out b := b

/-- **The expression with the parameters that hold a known integer replaced by the literal.** -/
def Expr.lits (L : {τ : Ty} → Var S.params τ → ParamLit τ) {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) :
    Expr S Γ τ :=
  e.substWith (fun v => .var v) (litSubst L Γ)

/-- The statement with the parameters that hold a known integer replaced by the literal. -/
def Stmt.lits (L : {τ : Ty} → Var S.params τ → ParamLit τ) : {Γ : List Ty} → Stmt S Γ → Stmt S Γ
  | _, .skip => .skip
  | _, .seq a b => .seq (a.lits L) (b.lits L)
  | _, .assign v e => .assign v (e.lits L)
  | _, .setComp v k e => .setComp v (k.lits L) (e.lits L)
  | _, .letMut e rest => .letMut (e.lits L) (rest.lits L)
  | _, .ite c t e => .ite (c.lits L) (t.lits L) (e.lits L)
  | _, .forRange lo hi body => .forRange (lo.lits L) (hi.lits L) (body.lits L)
  | _, .store b i e => .store b (i.lits L) (e.lits L)

/-- The body with the parameters that hold a known integer replaced by the literal. -/
def Body.lits (L : {τ : Ty} → Var S.params τ → ParamLit τ) : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → Body S Γ τ
  | _, _, .ret e => .ret (e.lits L)
  | _, _, .letMut e rest => .letMut (e.lits L) (rest.lits L)
  | _, _, .seq s rest => .seq (s.lits L) (rest.lits L)

/-- **The kernel with the parameters that hold a known integer replaced by the literal**: the same signature
(the parameter stays, and is not read any more). -/
def ElemKernel.lits {out : Ty} (k : ElemKernel out) (L : {τ : Ty} → Var k.sig.params τ → ParamLit τ) :
    ElemKernel out where
  sig := k.sig
  body := k.body.lits L

section Eval

variable {L : {τ : Ty} → Var S.params τ → ParamLit τ} {c : Ctx R S}

/-- The expression of a parameter that holds what is known of it computes the parameter. -/
theorem ParamLit.Lemmas.eval_expr {Γ : List Ty} {τ : Ty} (l : ParamLit τ) (v : Var S.params τ) (ρ : Env R Γ)
    (h : l.Holds (c.params.get v)) : (l.expr v).eval c ρ = c.params.get v := by
  cases l with
  | keep => rfl
  | lit n => exact h.symm

/-- The substitution of the literals agrees with the context whose parameters hold them. -/
theorem litSubst_agree (hL : ∀ {τ : Ty} (v : Var S.params τ), (L v).Holds (c.params.get v)) {Γ : List Ty}
    (ρ : Env R Γ) : (litSubst L Γ).Agree c c ρ where
  param v := ParamLit.Lemmas.eval_expr (L v) v ρ (hL v)
  buf _ := rfl
  gid := rfl
  gaxis _ _ := rfl
  odim _ := rfl

/-- **An expression with the literals of its parameters computes the same**, at parameters that hold them. -/
theorem Expr.Lemmas.eval_lits (hL : ∀ {τ : Ty} (v : Var S.params τ), (L v).Holds (c.params.get v))
    {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) : (e.lits L).eval c ρ = e.eval c ρ :=
  Expr.Lemmas.eval_substWith (fun _ => rfl) (litSubst_agree hL ρ) e

/-- A statement with the literals of its parameters leaves the same variables. -/
theorem Stmt.Lemmas.eval_lits (hL : ∀ {τ : Ty} (v : Var S.params τ), (L v).Holds (c.params.get v))
    {Γ : List Ty} (s : Stmt S Γ) : ∀ ρ : Env R Γ, (s.lits L).eval c ρ = s.eval c ρ := by
  induction s with
  | skip => exact fun _ => rfl
  | seq a b iha ihb =>
    intro ρ
    simp only [Stmt.lits, Stmt.eval, iha, ihb]
  | assign v e =>
    intro ρ
    simp only [Stmt.lits, Stmt.eval, Expr.Lemmas.eval_lits hL ρ e]
  | setComp v k e =>
    intro ρ
    simp only [Stmt.lits, Stmt.eval, Expr.Lemmas.eval_lits hL ρ k, Expr.Lemmas.eval_lits hL ρ e]
  | letMut e rest ih =>
    intro ρ
    simp only [Stmt.lits, Stmt.eval, Expr.Lemmas.eval_lits hL ρ e, ih]
  | ite k t e iht ihe =>
    intro ρ
    simp only [Stmt.lits, Stmt.eval, Expr.Lemmas.eval_lits hL ρ k, iht, ihe]
  | forRange lo hi body ih =>
    intro ρ
    simp only [Stmt.lits, Stmt.eval, Expr.Lemmas.eval_lits hL ρ lo, Expr.Lemmas.eval_lits hL ρ hi, ih]
  | store b i e => exact fun _ => rfl

/-- A body with the literals of its parameters returns the same. -/
theorem Body.Lemmas.eval_lits (hL : ∀ {τ : Ty} (v : Var S.params τ), (L v).Holds (c.params.get v)) :
    ∀ {Γ : List Ty} {τ : Ty} (b : Body S Γ τ) (ρ : Env R Γ), (b.lits L).eval c ρ = b.eval c ρ
  | _, _, .ret e, ρ => Expr.Lemmas.eval_lits hL ρ e
  | _, _, .letMut e rest, ρ => by
    simp only [Body.lits, Body.eval, Expr.Lemmas.eval_lits hL ρ e, Body.Lemmas.eval_lits hL rest]
  | _, _, .seq s rest, ρ => by
    simp only [Body.lits, Body.eval, Stmt.Lemmas.eval_lits hL s, Body.Lemmas.eval_lits hL rest]

end Eval

/-- **The element of a work item of the kernel with the literals** is the element of the kernel, at parameters
that hold them. -/
theorem ElemKernel.Lemmas.evalAt_lits {out : Ty} (k : ElemKernel out)
    (L : {τ : Ty} → Var k.sig.params τ → ParamLit τ) (params : Env R k.sig.params)
    (hL : ∀ {τ : Ty} (v : Var k.sig.params τ), (L v).Holds (params.get v)) (B : Bufs R k.sig.bufs) (i : Nat)
    (od : List Nat) : (k.lits L).evalAt params B i od = k.evalAt params B i od :=
  Body.Lemmas.eval_lits (c := { params := params, bufs := B, gid := i, odims := od }) hL k.body ()

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- **The launch of the kernel with the literals is the launch of the kernel**, at parameters that hold them. -/
theorem ElemKernel.Lemmas.run_lits [KernelOps R] (k : ElemKernel .real)
    (L : {τ : Ty} → Var k.sig.params τ → ParamLit τ) (params : Env R k.sig.params)
    (hL : ∀ {τ : Ty} (v : Var k.sig.params τ), (L v).Holds (params.get v)) (ins : Ins R k.sig.bufs) (J : Type)
    {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] :
    (k.lits L).run params ins J = k.run params ins J := by
  ext j
  exact (ElemKernel.Lemmas.getElem_run (k.lits L) params ins J j).trans
    ((ElemKernel.Lemmas.evalAt_lits k L params hL _ _ _).trans
      (ElemKernel.Lemmas.getElem_run k params ins J j).symm)

/-- Nothing is asked of an empty list of parameters. -/
theorem ParamLit.Lemmas.holds_nil (R : Type) {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (L : {τ : Ty} → Var ([] : List Ty) τ → ParamLit τ) (ρ : Env R []) :
    ∀ {τ : Ty} (v : Var ([] : List Ty) τ), (L v).Holds (Env.get v ρ) :=
  fun v => nomatch v

/-- **The parameters hold what is known of them, one parameter at a time**: the first holds `l`, the others
hold `L`. -/
theorem ParamLit.Lemmas.holds_cons (R : Type) {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {σ : Ty}
    {Γ : List Ty} (l : ParamLit σ) (L : {τ : Ty} → Var Γ τ → ParamLit τ) (a : σ.denote R) (ρ : Env R Γ)
    (h : l.Holds a) (ht : ∀ {τ : Ty} (v : Var Γ τ), (L v).Holds (Env.get v ρ)) :
    ∀ {τ : Ty} (v : Var (σ :: Γ) τ), (Var.cons (motive := ParamLit) l L v).Holds (Env.get v ((a, ρ) : Env R (σ :: Γ)))
  | _, .here => h
  | _, .there v => ht v

end NumLean.KernelLang

namespace NumLean.Tensor

open NumLean.KernelLang

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {J : Type} {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh]

/-- **A site `Tensor.ofFnK f c` of scalars is the launch of its kernel with the literals of the site in the
program**: `L` says which parameters of `c.kernel` hold which integer at the site. -/
theorem Lemmas.ofFnK_eq_launch_lits [KernelOps R] (f : J → R) (c : OfFnKernel R f)
    (L : {τ : Ty} → Var c.kernel.sig.params τ → ParamLit τ)
    (hL : ∀ {τ : Ty} (v : Var c.kernel.sig.params τ), (L v).Holds (c.params.get v)) :
    ofFnK f c = ((c.kernel.lits L).launch c.params c.ins sh.toList nJ).reindex (J := J) rfl :=
  ((show ofFnK f c = c.kernel.run c.params c.ins J from c.result_eq).trans
    (ElemKernel.Lemmas.run_lits c.kernel L c.params hL c.ins J).symm).trans
    (ElemKernel.Lemmas.run_eq_launch (c.kernel.lits L) c.params c.ins J)

end NumLean.Tensor
