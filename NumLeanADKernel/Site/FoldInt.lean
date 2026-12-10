/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Site.Unroll

/-!
# The integer operations of a kernel on literals, evaluated, and the guards of its reads

After the literals of a site are written into its kernel (`Site/Literals.lean`) and its loops of literal bounds
are unrolled (`Site/Unroll.lean`), the index of a read of a matrix of the work item, `x[i, a, b]` with `a` and
`b` staged or loop indices, is `(b + 2 * a) + 4 * gid` with literals for `a` and `b`: an operation on two
literals. This file evaluates those:

* `Expr.ibinC op a b`: the operation, or the literal of its value when both operands are literals;
* `Expr.guardIdx atoms i`: the index of a read with the guard that bounds it written at the read. The neighbour
  `if h : i + 1 < n then x[i + 1] else 0` of a stencil is `select (gid + 1 < n) (load x (gid + 1)) 0`; under the
  guard, the read is `load x (select (gid + 1 < n) (gid + 1) (-1))`, whose index says by itself where the read is
  nothing (a read out of bounds is zero): the form in which such a read is recognised (`ReadKind.shift`).
  `Expr.bounds`: the guards and the indices this is done for (`gid + c < n` with `gid + c`, and `a < gid` with
  `max (gid - (a + 1)) 0`); `Expr.conjuncts`: a guard that is a conjunction gives its conditions;
* `Expr.cfold atoms`: the expression with every integer operation built by `ibinC` and every index of a read
  by `guardIdx`, bottom up, the first branch of a selection under the conditions of the selection;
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

/-! ### What a guard says of an index -/

/-- **The distance of an index expression after the index of the work item**: `gid` is at `0`, and `e + c` with
a literal `c` is `c` after `e` (`i.succ.succ` is `(gid + 1) + 1`). -/
def Expr.offset? {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .gid => some 0
  | _, .ibin .add e (.litInt c) => e.offset?.map (· + c)
  | _, _ => none

/-- The distance `c` of a guard `gid + c < n` with `n` a parameter: the guard of a neighbour after the item. -/
def Expr.upper? {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .icmp .lt e (.param _) => e.offset?
  | _, _ => none

/-- The literal `a` of a guard `a < gid`: the guard of a neighbour before the item. -/
def Expr.lower? {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .icmp .lt (.litInt a) .gid => some a
  | _, _ => none

/-- The distance `d` of an index expression `max (gid - d) 0`: the index `i - d` of a natural number `i`. -/
def Expr.before? {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .ibin .max (.ibin .sub .gid (.litInt d)) (.litInt z) => if z = 0 then some d else none
  | _, _ => none

/-- **The guard says that the index is inside**: `gid + c < n` of the index `gid + c` after the item, and
`a < gid` of the index `max (gid - (a + 1)) 0` before it. -/
def Expr.bounds {Γ : List Ty} (g : Expr S Γ .bool) (i : Expr S Γ .int) : Bool :=
  (match g.upper? with
    | some c => decide (0 < c) && i.offset? == some c
    | none => false) ||
  (match g.lower?, i.before? with
    | some a, some d => decide (0 ≤ a) && d == a + 1
    | _, _ => false)

/-- The conditions of a conjunction (stated for an expression of any type, for the recursion: one that is not a
condition has none). -/
def Expr.conjuncts {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → List (Expr S Γ .bool)
  | _, .and a b => a.conjuncts ++ b.conjuncts
  | .bool, e => [e]
  | _, _ => []

/-- **The index of a read, with the guard that bounds it written at the read**: among the conditions `atoms`
under which the read is evaluated, the first that says the index is inside (`Expr.bounds`) selects the index,
with `-1`, where a read is zero, elsewhere. Under the conditions it is the index; and it says by itself where the
read is nothing, the form in which the neighbours of a stencil with zero outside are recognised
(`ReadKind.shift`). -/
def Expr.guardIdx {Γ : List Ty} (atoms : List (Expr S Γ .bool)) (i : Expr S Γ .int) : Expr S Γ .int :=
  match atoms.find? (·.bounds i) with
  | some g => .select g i (.litInt (-1))
  | none => i

/-- **The expression with its integer operations on literals evaluated, and the guards of its reads written at
the reads**, bottom up: `atoms` are the conditions under which the expression is evaluated, and the first branch
of a selection is evaluated under the conditions of the selection. -/
def Expr.cfold {Γ : List Ty} : {τ : Ty} → List (Expr S Γ .bool) → Expr S Γ τ → Expr S Γ τ
  | _, _, .var v => .var v
  | _, _, .param v => .param v
  | _, _, .gid => .gid
  | _, _, .len b => .len b
  | _, _, .dim b k => .dim b k
  | _, _, .odim k => .odim k
  | _, as, .loadv b n i => .loadv b n (i.cfold as)
  | _, _, .gaxis r k => .gaxis r k
  | _, as, .load b i => .load b (Expr.guardIdx as (i.cfold as))
  | _, _, .litInt n => .litInt n
  | _, _, .litNat n => .litNat n
  | _, _, .litSci m s e => .litSci m s e
  | _, _, .litBool b => .litBool b
  | _, as, .runa op a => .runa op (a.cfold as)
  | _, as, .rbin op a b => .rbin op (a.cfold as) (b.cfold as)
  | _, as, .ineg a => .ineg (a.cfold as)
  | _, as, .ibin op a b => Expr.ibinC op (a.cfold as) (b.cfold as)
  | _, as, .rcmp op a b => .rcmp op (a.cfold as) (b.cfold as)
  | _, as, .icmp op a b => .icmp op (a.cfold as) (b.cfold as)
  | _, as, .not a => .not (a.cfold as)
  | _, as, .and a b => .and (a.cfold as) (b.cfold as)
  | _, as, .or a b => .or (a.cfold as) (b.cfold as)
  | _, as, .select k a b => .select (k.cfold as) (a.cfold ((k.cfold as).conjuncts ++ as)) (b.cfold as)
  | _, as, .toReal a => .toReal (a.cfold as)
  | _, as, .vofFn g => .vofFn fun j => (g j).cfold as
  | _, as, .vconst a => .vconst (a.cfold as)
  | _, as, .vuna op a => .vuna op (a.cfold as)
  | _, as, .vbin op a b => .vbin op (a.cfold as) (b.cfold as)
  | _, as, .comp a k => .comp (a.cfold as) (k.cfold as)
  | _, as, .call fn xs => .call fn fun i => (xs i).cfold as
  | _, as, .dot a b => .dot (a.cfold as) (b.cfold as)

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
  body := k.body.mapE fun {_ _} e => e.cfold []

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

/-- The conditions of a conjunction that holds hold (stated for an expression of any type that is a condition,
for the induction). -/
theorem Expr.Lemmas.eval_of_mem_conjuncts' {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (k : Expr S Γ τ) :
    ∀ hτ : τ = .bool, (hτ ▸ k : Expr S Γ .bool).eval c ρ = true → ∀ g ∈ k.conjuncts, g.eval c ρ = true := by
  fun_induction Expr.conjuncts k with
  | case1 a b iha ihb =>
    intro hτ hk g hg
    simp only [Expr.eval, Bool.and_eq_true] at hk
    rcases List.mem_append.mp hg with hg | hg
    · exact iha rfl hk.1 g hg
    · exact ihb rfl hk.2 g hg
  | case2 e _ =>
    intro hτ hk g hg
    rw [List.mem_singleton.mp hg]
    exact hk
  | case3 =>
    intro _ _ g hg
    cases hg

/-- The conditions of a conjunction that holds hold. -/
theorem Expr.Lemmas.eval_of_mem_conjuncts {Γ : List Ty} (ρ : Env R Γ) (k : Expr S Γ .bool)
    (hk : k.eval c ρ = true) : ∀ g ∈ k.conjuncts, g.eval c ρ = true :=
  Expr.Lemmas.eval_of_mem_conjuncts' ρ k rfl hk

/-- **An index with its guard written at it is the index**, under the conditions. -/
theorem Expr.Lemmas.eval_guardIdx {Γ : List Ty} (ρ : Env R Γ) (atoms : List (Expr S Γ .bool))
    (h : ∀ g ∈ atoms, g.eval c ρ = true) (i : Expr S Γ .int) : (Expr.guardIdx atoms i).eval c ρ = i.eval c ρ := by
  unfold Expr.guardIdx
  split
  · rename_i g hg
    simp only [Expr.eval, h g (List.mem_of_find?_eq_some hg), Bool.cond_true]
  · rfl

/-- **An expression with its integer operations on literals evaluated, and the guards of its reads written at
the reads, computes the same**, under the conditions. -/
theorem Expr.Lemmas.eval_cfold {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    ∀ atoms : List (Expr S Γ .bool), (∀ g ∈ atoms, g.eval c ρ = true) →
      (e.cfold atoms).eval c ρ = e.eval c ρ := by
  induction e with
  | ibin op a b iha ihb =>
    intro atoms h
    simp only [Expr.cfold, Expr.Lemmas.eval_ibinC, Expr.eval, iha atoms h, ihb atoms h]
  | load b i ih =>
    intro atoms h
    simp only [Expr.cfold, Expr.eval, Expr.Lemmas.eval_guardIdx ρ atoms h, ih atoms h]
  | select k a b ihk iha ihb =>
    intro atoms h
    simp only [Expr.cfold, Expr.eval, ihk atoms h, ihb atoms h]
    cases hk : k.eval c ρ
    · rfl
    · refine iha _ fun g hg => ?_
      rcases List.mem_append.mp hg with hg | hg
      · exact Expr.Lemmas.eval_of_mem_conjuncts ρ _ ((ihk atoms h).trans hk) g hg
      · exact h g hg
  | _ =>
    intro atoms h
    simp_all [Expr.cfold, Expr.eval]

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
    (fun e ρ => Expr.Lemmas.eval_cfold ρ e [] (fun _ h => nomatch h)) k.body ()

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
