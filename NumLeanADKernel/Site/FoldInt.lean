/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Site.Unroll

/-!
# The integer operations of a kernel on literals, evaluated

After the literals of a site are written into its kernel (`Site/Literals.lean`) and its loops of literal bounds
are unrolled (`Site/Unroll.lean`), the index of a read of a matrix of the work item, `x[i, a, b]` with `a` and
`b` staged or loop indices, is `(b + 2 * a) + 4 * gid` with literals for `a` and `b`: an operation on two
literals. This file evaluates those:

* `Expr.ibinC op a b`: the operation, or the literal of its value when both operands are literals;
  `Expr.cfold`: the expression with every integer operation built by `ibinC`, bottom up;
* `Stmt.mapE f`, `Body.mapE f`: a statement and a body with `f` applied to their expressions, which compute the
  same when `f` keeps the value (`Stmt.Lemmas.eval_mapE`, `Body.Lemmas.eval_mapE`);
* `ElemKernel.cfold`, `ElemKernel.Lemmas.run_cfold`: the kernel, and its launch, which is the same;
* `Tensor.Lemmas.ofFnK_eq_launch_folded`: **a site is the launch of its kernel with the literals of the site in
  the program, its loops of literal bounds unrolled and its integer operations on literals evaluated**, the
  kernel in which `Site/Lift.lean` looks at the reads.

In every model, with no law of the scalar.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **An integer operation, evaluated when its operands are literals.** -/
def Expr.ibinC {Γ : List Ty} (op : IBin) (a b : Expr S Γ .int) : Expr S Γ .int :=
  match a.litVal?, b.litVal? with
  | some x, some y => .litInt (op.eval x y)
  | _, _ => .ibin op a b

/-- **The expression with its integer operations on literals evaluated**, bottom up. -/
def Expr.cfold {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Expr S Γ τ
  | _, .var v => .var v
  | _, .param v => .param v
  | _, .gid => .gid
  | _, .len b => .len b
  | _, .dim b k => .dim b k
  | _, .odim k => .odim k
  | _, .loadv b n i => .loadv b n i.cfold
  | _, .gaxis r k => .gaxis r k
  | _, .load b i => .load b i.cfold
  | _, .litInt n => .litInt n
  | _, .litNat n => .litNat n
  | _, .litSci m s e => .litSci m s e
  | _, .litBool b => .litBool b
  | _, .runa op a => .runa op a.cfold
  | _, .rbin op a b => .rbin op a.cfold b.cfold
  | _, .ineg a => .ineg a.cfold
  | _, .ibin op a b => Expr.ibinC op a.cfold b.cfold
  | _, .rcmp op a b => .rcmp op a.cfold b.cfold
  | _, .icmp op a b => .icmp op a.cfold b.cfold
  | _, .not a => .not a.cfold
  | _, .and a b => .and a.cfold b.cfold
  | _, .or a b => .or a.cfold b.cfold
  | _, .select k a b => .select k.cfold a.cfold b.cfold
  | _, .toReal a => .toReal a.cfold
  | _, .vofFn g => .vofFn fun j => (g j).cfold
  | _, .vconst a => .vconst a.cfold
  | _, .vuna op a => .vuna op a.cfold
  | _, .vbin op a b => .vbin op a.cfold b.cfold
  | _, .comp a k => .comp a.cfold k.cfold
  | _, .call fn xs => .call fn fun i => (xs i).cfold
  | _, .dot a b => .dot a.cfold b.cfold

/-- The statement with `f` applied to its expressions. -/
def Stmt.mapE (f : {Γ : List Ty} → {τ : Ty} → Expr S Γ τ → Expr S Γ τ) : {Γ : List Ty} → Stmt S Γ → Stmt S Γ
  | _, .skip => .skip
  | _, .seq a b => .seq (a.mapE f) (b.mapE f)
  | _, .assign v e => .assign v (f e)
  | _, .setComp v k e => .setComp v (f k) (f e)
  | _, .letMut e rest => .letMut (f e) (rest.mapE f)
  | _, .ite k t e => .ite (f k) (t.mapE f) (e.mapE f)
  | _, .forRange lo hi body => .forRange (f lo) (f hi) (body.mapE f)
  | _, .store b i e => .store b (f i) (f e)

/-- The body with `f` applied to its expressions. -/
def Body.mapE (f : {Γ : List Ty} → {τ : Ty} → Expr S Γ τ → Expr S Γ τ) :
    {Γ : List Ty} → {τ : Ty} → Body S Γ τ → Body S Γ τ
  | _, _, .ret e => .ret (f e)
  | _, _, .letMut e rest => .letMut (f e) (rest.mapE f)
  | _, _, .seq s rest => .seq (s.mapE f) (rest.mapE f)

/-- **The kernel with its integer operations on literals evaluated.** -/
def ElemKernel.cfold {out : Ty} (k : ElemKernel out) : ElemKernel out where
  sig := k.sig
  body := k.body.mapE Expr.cfold

section Eval

variable {c : Ctx R S}

/-- An integer operation that is evaluated on literals computes the operation. -/
theorem Expr.Lemmas.eval_ibinC {Γ : List Ty} (ρ : Env R Γ) (op : IBin) (a b : Expr S Γ .int) :
    (Expr.ibinC op a b).eval c ρ = (Expr.ibin op a b).eval c ρ := by
  unfold Expr.ibinC
  split
  · rename_i x y hx hy
    simp only [Expr.eval, Expr.Lemmas.eval_of_litVal? (c := c) (ρ := ρ) a hx,
      Expr.Lemmas.eval_of_litVal? (c := c) (ρ := ρ) b hy]
  · rfl

/-- **An expression with its integer operations on literals evaluated computes the same.** -/
theorem Expr.Lemmas.eval_cfold {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.cfold.eval c ρ = e.eval c ρ := by
  induction e with
  | ibin op a b iha ihb => simp only [Expr.cfold, Expr.Lemmas.eval_ibinC, Expr.eval, iha, ihb]
  | _ => simp_all [Expr.cfold, Expr.eval]

/-- **A statement with a function that keeps the value applied to its expressions leaves the same variables.** -/
theorem Stmt.Lemmas.eval_mapE {f : {Γ : List Ty} → {τ : Ty} → Expr S Γ τ → Expr S Γ τ}
    (hf : ∀ {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) (ρ : Env R Γ), (f e).eval c ρ = e.eval c ρ) {Γ : List Ty}
    (s : Stmt S Γ) : ∀ ρ : Env R Γ, (s.mapE f).eval c ρ = s.eval c ρ := by
  induction s with
  | skip => exact fun _ => rfl
  | seq a b iha ihb => intro ρ; simp only [Stmt.mapE, Stmt.eval, iha, ihb]
  | assign v e => intro ρ; simp only [Stmt.mapE, Stmt.eval, hf]
  | setComp v k e => intro ρ; simp only [Stmt.mapE, Stmt.eval, hf]
  | letMut e rest ih => intro ρ; simp only [Stmt.mapE, Stmt.eval, hf, ih]
  | ite k t e iht ihe => intro ρ; simp only [Stmt.mapE, Stmt.eval, hf, iht, ihe]
  | forRange lo hi body ih => intro ρ; simp only [Stmt.mapE, Stmt.eval, hf, ih]
  | store b i e => exact fun _ => rfl

/-- A body with a function that keeps the value applied to its expressions returns the same. -/
theorem Body.Lemmas.eval_mapE {f : {Γ : List Ty} → {τ : Ty} → Expr S Γ τ → Expr S Γ τ}
    (hf : ∀ {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) (ρ : Env R Γ), (f e).eval c ρ = e.eval c ρ) :
    ∀ {Γ : List Ty} {τ : Ty} (b : Body S Γ τ) (ρ : Env R Γ), (b.mapE f).eval c ρ = b.eval c ρ
  | _, _, .ret e, ρ => hf e ρ
  | _, _, .letMut e rest, ρ => by simp only [Body.mapE, Body.eval, hf, Body.Lemmas.eval_mapE hf rest]
  | _, _, .seq s rest, ρ => by
    simp only [Body.mapE, Body.eval, Stmt.Lemmas.eval_mapE hf s, Body.Lemmas.eval_mapE hf rest]

end Eval

/-- The element of a work item of the kernel with its integer operations evaluated is the element of the
kernel. -/
theorem ElemKernel.Lemmas.evalAt_cfold {out : Ty} (k : ElemKernel out) (params : Env R k.sig.params)
    (B : Bufs R k.sig.bufs) (i : Nat) (od : List Nat) : k.cfold.evalAt params B i od = k.evalAt params B i od :=
  Body.Lemmas.eval_mapE (c := { params := params, bufs := B, gid := i, odims := od })
    (fun e ρ => Expr.Lemmas.eval_cfold ρ e) k.body ()

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- **The launch of the kernel with its integer operations on literals evaluated is the launch of the
kernel.** -/
theorem ElemKernel.Lemmas.run_cfold [KernelOps R] (k : ElemKernel .real) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q}
    [TensorIndexType J nJ q sh] : k.cfold.run params ins J = k.run params ins J := by
  ext j
  exact (ElemKernel.Lemmas.getElem_run k.cfold params ins J j).trans
    ((ElemKernel.Lemmas.evalAt_cfold k params _ _ _).trans (ElemKernel.Lemmas.getElem_run k params ins J j).symm)

end NumLean.KernelLang

namespace NumLean.Tensor

open NumLean.KernelLang

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {J : Type} {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh]

/-- **A site `Tensor.ofFnK f c` of scalars is the launch of its kernel with the literals of the site in the
program, its loops of literal bounds unrolled and its integer operations on literals evaluated.** -/
theorem Lemmas.ofFnK_eq_launch_folded [KernelOps R] (f : J → R) (c : OfFnKernel R f)
    (L : {τ : Ty} → Var c.kernel.sig.params τ → ParamLit τ)
    (hL : ∀ {τ : Ty} (v : Var c.kernel.sig.params τ), (L v).Holds (c.params.get v))
    (hok : (c.kernel.lits L).unrollOk = true) :
    ofFnK f c
      = ((((c.kernel.lits L).unroll).cfold).launch c.params c.ins sh.toList nJ).reindex (J := J) rfl :=
  ((show ofFnK f c = c.kernel.run c.params c.ins J from c.result_eq).trans
    ((ElemKernel.Lemmas.run_cfold ((c.kernel.lits L).unroll) c.params c.ins J).trans
      ((ElemKernel.Lemmas.run_unroll (c.kernel.lits L) hok c.params c.ins J).trans
        (ElemKernel.Lemmas.run_lits c.kernel L c.params hL c.ins J))).symm).trans
    (ElemKernel.Lemmas.run_eq_launch (((c.kernel.lits L).unroll).cfold) c.params c.ins J)

end NumLean.Tensor
