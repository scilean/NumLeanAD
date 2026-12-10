/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternBroadcast
public import NumLeanADKernel.Rev.PatternAxis
public import NumLeanADKernel.Rev.PatternOffset
public import NumLeanADKernel.Rev.PatternAppend
public import NumLeanADKernel.Rev.PatternSeq
public import NumLeanADKernel.Site.FoldInt
public import NumLean.Kernel.IR.IndexLemmas

/-!
# The reads of a per-element kernel as slots

A per-element kernel that `compile_ofFn` made from the body of a function reads its buffers where the body reads
the tensors: `x[i]` of the item `i` is `Expr.load x Expr.gid`, the entry `c` of the row `i` of an `n × s` tensor
is `Expr.load x (c + s * gid)`. Reverse mode of a launch needs the kernel in another form, **what an item reads
and what it computes from the values it read** (`PatternKernel`, `Rev/Pattern.lean`): the reads are then access
patterns, whose transposes say where the cotangent of a read goes, and the computation is a local function of
the values, which is differentiated by itself.

This file takes a per-element kernel to that form, and proves that the launch is the same.

* `ReadAbs S S'`, `Expr.abs`, `Stmt.abs`, `Body.abs`: **the traversal**. A buffer of the kernel is kept (it is a
  buffer of `S'`) or it is a differentiated input (`BufRole`); a load of an input at an index expression is
  replaced by what `ReadAbs.read` gives for the expression. A parameter is replaced by the expression
  `ReadAbs.param` (itself, or the slot of a differentiated scalar: `ParamRole`). `Expr.absOk`, `Stmt.absOk`,
  `Body.absOk`: the check that every read of an input was replaced, and that no input is looked at in another way
  (its length, a vector load).
* `ReadAbs.Sound`, `Expr.Lemmas.eval_abs`, `Stmt.Lemmas.eval_abs`, `Body.Lemmas.eval_abs`: a program that passes
  the check computes the same after the traversal, in contexts in which the replacements have the values of the
  loads.
* `ReadKind`: **the reads that are recognised**: at the index of the work item (`own`, the identity pattern),
  and at the entries of the row of the work item (`block s`, the block pattern). The index of the work item is
  `gid`, or its row-major form in a launch with two axes (`Expr.isGid`); the entries of the row are `x[i, c]`
  of the item `i` and `x[i, j, c]` of the item `(i, j)` (`Expr.blockBase`). The forms of a launch with two axes
  name the parameters that hold the extent of the second axis, or a multiple of it (`DimOK`). In a launch with
  two axes also the reads along one axis (`axisFst s`, `axisSnd s`: `x[i]`, `x[i, c]` and `y[j]`, `y[j, c]` of
  the item `(i, j)`, `Expr.axisBase`; the axis patterns, `Rev/PatternAxis.lean`), and in a launch with one axis
  the read at a fixed distance from the item (`offset c`: `x[i + c]` of the item `i`, in a tensor with more
  entries than there are items; `Rev/PatternOffset.lean`). A neighbour under the guard that says it exists is
  nothing outside (`shift c p d` on a line; `shiftFst c p d` and `shiftSnd c p d` along an axis of a launch with
  two axes, `shiftGrid c₁ p₁ d₁ c₂ p₂ d₂` along both, under the two guards of its indices): its index expression
  is the form `select g i (-1)` that `Expr.guardIdx` writes (`Site/FoldInt.lean`), and the launch has to give
  its work items and the extents their meaning (`ItemsOK`: the parameter `p` of the bound of a neighbour after
  the item holds the number of items, or the extent, plus the literal `d`). A tensor with `s`
  entries that every item reads at literals is `fixed s`. A real parameter that is
  differentiated is an input of the kind `scalar`: a tensor with one entry that every item reads (the broadcast
  pattern, `Rev/PatternBroadcast.lean`). A buffer that is read in several of these ways is still one input:
  the kind `app κ ρ` has the slots of `κ`, then those of `ρ` (`AccessPattern.append`,
  `Rev/PatternAppend.lean`), so its cotangent is one launch.
* `PatternKernel.ofSite k P kinds dims role prole`: **the pattern kernel of a per-element kernel**: the kept
  buffers `P`, one pattern per input, and the body of `k` with a read of the slot `c` of the input `a` replaced
  by the component `c` of the slot array `a`. Its parameters are those of `k` behind the number of items of the
  launch and the extent of its second axis (which the broadcast pattern and the axis patterns read).
* `PatternKernel.Lemmas.ofSite_run`: **the forward launch of the pattern kernel is the launch of `k`**, when the
  buffers and the parameters are where their roles say (`BufRole.Holds`, `ParamRole.Holds`).

In every model, with no law of the scalar: nothing here is about derivatives.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

/-! ### The traversal -/

/-- **What a buffer of a kernel becomes**: a buffer of the new signature, or the differentiated input number `a`
(a buffer of reals; a tensor that the kernel reads in several ways is one input, `ReadKind.app`). In the
universe of the programs, so that the roles of the buffers of a signature are written with `Var.cons`. -/
inductive BufRole (bufs' : List Ty) : Ty → Type 2 where
  | keep {τ : Ty} (b : Var bufs' τ) : BufRole bufs' τ
  | input (a : Nat) : BufRole bufs' .real

/-- **Where a parameter of a program goes**: it stays a parameter, or it is the differentiated input number `a`
(a real scalar, which every item reads). -/
inductive ParamRole : Ty → Type 2 where
  | keep {τ : Ty} : ParamRole τ
  | input (a : Nat) : ParamRole .real

/-- **How the reads of a program over `S` are written over `S'`**: a parameter `v` is the expression `param v`
(where `paramOk v` holds), the kept buffers are renamed, and a load of the buffer of the input `a` at the index
expression `i` is the expression `read a i` (none: the read is not recognised). -/
structure ReadAbs (S S' : Sig) where
  param : {τ : Ty} → Var S.params τ → {Γ : List Ty} → Expr S' Γ τ
  paramOk : {τ : Ty} → Var S.params τ → Bool
  role : {τ : Ty} → Var S.bufs τ → BufRole S'.bufs τ
  read : (a : Nat) → {Γ : List Ty} → Expr S Γ .int → Option (Expr S' Γ .real)

variable {S S' : Sig}

/-- The load of the buffer with the role `r` at the index `i` (`i'`: `i` after the traversal). -/
def ReadAbs.load (A : ReadAbs S S') {Γ : List Ty} (i : Expr S Γ .int) (i' : Expr S' Γ .int) :
    {τ : Ty} → BufRole S'.bufs τ → Expr S' Γ τ
  | _, .keep b' => .load b' i'
  | _, .input a => (A.read a i).getD (.litNat 0)

/-- **The expression with its reads written over `S'`.** Where the check `Expr.absOk` fails the result is
arbitrary. -/
def Expr.abs (A : ReadAbs S S') {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Expr S' Γ τ
  | _, .var v => .var v
  | _, .param v => A.param v
  | _, .gid => .gid
  | _, .len b => match A.role b with
    | .keep b' => .len b'
    | .input _ => .litInt 0
  | _, .dim b k => match A.role b with
    | .keep b' => .dim b' k
    | .input _ => .litInt 0
  | _, .odim k => .odim k
  | _, .loadv b n i => match A.role b with
    | .keep b' => .loadv b' n (i.abs A)
    | .input _ => .vconst (.litNat 0)
  | _, .gaxis r k => .gaxis r k
  | _, .load b i => A.load i (i.abs A) (A.role b)
  | _, .litInt n => .litInt n
  | _, .litNat n => .litNat n
  | _, .litSci m s e => .litSci m s e
  | _, .litBool b => .litBool b
  | _, .runa op a => .runa op (a.abs A)
  | _, .rbin op a b => .rbin op (a.abs A) (b.abs A)
  | _, .ineg a => .ineg (a.abs A)
  | _, .ibin op a b => .ibin op (a.abs A) (b.abs A)
  | _, .rcmp op a b => .rcmp op (a.abs A) (b.abs A)
  | _, .icmp op a b => .icmp op (a.abs A) (b.abs A)
  | _, .not a => .not (a.abs A)
  | _, .and a b => .and (a.abs A) (b.abs A)
  | _, .or a b => .or (a.abs A) (b.abs A)
  | _, .select c a b => .select (c.abs A) (a.abs A) (b.abs A)
  | _, .toReal a => .toReal (a.abs A)
  | _, .vofFn g => .vofFn fun j => (g j).abs A
  | _, .vconst a => .vconst (a.abs A)
  | _, .vuna op a => .vuna op (a.abs A)
  | _, .vbin op a b => .vbin op (a.abs A) (b.abs A)
  | _, .comp a k => .comp (a.abs A) (k.abs A)
  | _, .call fn xs => .call fn fun i => (xs i).abs A
  | _, .dot a b => .dot (a.abs A) (b.abs A)

/-- The role is a kept buffer. -/
def BufRole.isKeep {bufs' : List Ty} : {τ : Ty} → BufRole bufs' τ → Bool
  | _, .keep _ => true
  | _, .input _ => false

/-- The check of a load: the index passes when the buffer is kept, and the read of an input is recognised. -/
def ReadAbs.loadOk (A : ReadAbs S S') {Γ : List Ty} (i : Expr S Γ .int) (iOk : Bool) :
    {τ : Ty} → BufRole S'.bufs τ → Bool
  | _, .keep _ => iOk
  | _, .input a => (A.read a i).isSome

/-- **The check of the traversal**: every load of an input is a read that is recognised, and an input is not
looked at in another way. -/
def Expr.absOk (A : ReadAbs S S') {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Bool
  | _, .var _ | _, .gid | _, .odim _ | _, .gaxis _ _
  | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _ | _, .litBool _ => true
  | _, .param v => A.paramOk v
  | _, .len b => (A.role b).isKeep
  | _, .dim b _ => (A.role b).isKeep
  | _, .loadv b _ i => (A.role b).isKeep && i.absOk A
  | _, .load b i => A.loadOk i (i.absOk A) (A.role b)
  | _, .runa _ a => a.absOk A
  | _, .rbin _ a b => a.absOk A && b.absOk A
  | _, .ineg a => a.absOk A
  | _, .ibin _ a b => a.absOk A && b.absOk A
  | _, .rcmp _ a b => a.absOk A && b.absOk A
  | _, .icmp _ a b => a.absOk A && b.absOk A
  | _, .not a => a.absOk A
  | _, .and a b => a.absOk A && b.absOk A
  | _, .or a b => a.absOk A && b.absOk A
  | _, .select k a b => k.absOk A && a.absOk A && b.absOk A
  | _, .toReal a => a.absOk A
  | _, .vofFn f => (List.finRange _).all fun j => (f j).absOk A
  | _, .vconst a => a.absOk A
  | _, .vuna _ a => a.absOk A
  | _, .vbin _ a b => a.absOk A && b.absOk A
  | _, .comp a k => a.absOk A && k.absOk A
  | _, .call _ xs => (List.finRange _).all fun i => (xs i).absOk A
  | _, .dot a b => a.absOk A && b.absOk A

/-- **The statement with its reads written over `S'`.** A store is dropped: the new signature has no buffer to
store to, and a store does not change what the statement computes. -/
def Stmt.abs (A : ReadAbs S S') : {Γ : List Ty} → Stmt S Γ → Stmt S' Γ
  | _, .skip => .skip
  | _, .seq a b => .seq (a.abs A) (b.abs A)
  | _, .assign v e => .assign v (e.abs A)
  | _, .setComp v k e => .setComp v (k.abs A) (e.abs A)
  | _, .letMut e rest => .letMut (e.abs A) (rest.abs A)
  | _, .ite c t e => .ite (c.abs A) (t.abs A) (e.abs A)
  | _, .forRange lo hi body => .forRange (lo.abs A) (hi.abs A) (body.abs A)
  | _, .store _ _ _ => .skip

/-- The check of the traversal of a statement. -/
def Stmt.absOk (A : ReadAbs S S') : {Γ : List Ty} → Stmt S Γ → Bool
  | _, .skip => true
  | _, .seq a b => a.absOk A && b.absOk A
  | _, .assign _ e => e.absOk A
  | _, .setComp _ k e => k.absOk A && e.absOk A
  | _, .letMut e rest => e.absOk A && rest.absOk A
  | _, .ite c t e => c.absOk A && t.absOk A && e.absOk A
  | _, .forRange lo hi body => lo.absOk A && hi.absOk A && body.absOk A
  | _, .store _ _ _ => true

/-- **The body with its reads written over `S'`.** -/
def Body.abs (A : ReadAbs S S') : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → Body S' Γ τ
  | _, _, .ret e => .ret (e.abs A)
  | _, _, .letMut e rest => .letMut (e.abs A) (rest.abs A)
  | _, _, .seq s rest => .seq (s.abs A) (rest.abs A)

/-- The check of the traversal of a body. -/
def Body.absOk (A : ReadAbs S S') : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → Bool
  | _, _, .ret e => e.absOk A
  | _, _, .letMut e rest => e.absOk A && rest.absOk A
  | _, _, .seq s rest => s.absOk A && rest.absOk A

/-! ### What the traversal keeps -/

section Sound

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The contexts agree along the traversal**: the parameters and the kept buffers are the same, the position
is the same, and the expression of a read of an input has the value of the load. -/
structure ReadAbs.Sound (A : ReadAbs S S') (c : Ctx R S) (c' : Ctx R S') : Prop where
  param : ∀ {τ : Ty} (v : Var S.params τ), A.paramOk v = true → ∀ {Γ : List Ty} (ρ : Env R Γ),
    (A.param v (Γ := Γ)).eval c' ρ = c.params.get v
  keep : ∀ {τ : Ty} (b : Var S.bufs τ) (b' : Var S'.bufs τ), A.role b = .keep b' → c'.bufs.get b' = c.bufs.get b
  gid : c'.gid = c.gid
  odims : c'.odims = c.odims
  read : ∀ (b : Var S.bufs .real) (a : Nat), A.role b = .input a → ∀ {Γ : List Ty} (i : Expr S Γ .int)
    (r : Expr S' Γ .real) (ρ : Env R Γ), A.read a i = some r → r.eval c' ρ = (c.bufs.get b).read (i.eval c ρ)

variable {A : ReadAbs S S'} {c : Ctx R S} {c' : Ctx R S'}

/-- **An expression that passes the check computes the same after the traversal.** -/
theorem Expr.Lemmas.eval_abs (h : A.Sound c c') {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ)
    (he : e.absOk A = true) : (e.abs A).eval c' ρ = e.eval c ρ := by
  induction e with
  | param v => exact h.param v he ρ
  | len b =>
    simp only [Expr.absOk] at he
    simp only [Expr.abs]
    generalize hr : A.role b = r at he
    cases r with
    | keep b' => simp only [Expr.eval, h.keep b b' hr]
    | input a => cases he
  | dim b k =>
    simp only [Expr.absOk] at he
    simp only [Expr.abs]
    generalize hr : A.role b = r at he
    cases r with
    | keep b' => simp only [Expr.eval, h.keep b b' hr]
    | input a => cases he
  | loadv b n i ih =>
    simp only [Expr.absOk, Bool.and_eq_true] at he
    simp only [Expr.abs]
    generalize hr : A.role b = r at he
    cases r with
    | keep b' => simp only [Expr.eval, h.keep b b' hr, ih he.2]
    | input a => cases he.1
  | load b i ih =>
    simp only [Expr.absOk] at he
    simp only [Expr.abs]
    generalize hr : A.role b = r at he
    cases r with
    | keep b' =>
      simp only [ReadAbs.loadOk] at he
      simp only [ReadAbs.load, Expr.eval, h.keep b b' hr, ih he]
    | input a =>
      simp only [ReadAbs.loadOk, Option.isSome_iff_exists] at he
      obtain ⟨r, hr'⟩ := he
      simp only [ReadAbs.load, hr', Option.getD_some, Expr.eval]
      exact h.read b a hr i r ρ hr'
  | vofFn f ih =>
    simp only [Expr.absOk, List.all_eq_true] at he
    simp only [Expr.abs, Expr.eval]
    congr 1
    funext j
    exact ih j (he j (List.mem_finRange j))
  | call f xs ih =>
    simp only [Expr.absOk, List.all_eq_true] at he
    simp only [Expr.abs, Expr.eval]
    congr 2
    funext j
    exact ih j (he j (List.mem_finRange j))
  | _ => simp_all [Expr.absOk, Expr.abs, Expr.eval, h.gid, h.odims]

/-- **A statement that passes the check leaves the same variables after the traversal.** -/
theorem Stmt.Lemmas.eval_abs (h : A.Sound c c') {Γ : List Ty} (s : Stmt S Γ) (hs : s.absOk A = true) :
    ∀ ρ : Env R Γ, (s.abs A).eval c' ρ = s.eval c ρ := by
  induction s with
  | skip => exact fun _ => rfl
  | seq a b iha ihb =>
    simp only [Stmt.absOk, Bool.and_eq_true] at hs
    intro ρ
    simp only [Stmt.abs, Stmt.eval, iha hs.1, ihb hs.2]
  | assign v e =>
    intro ρ
    simp only [Stmt.abs, Stmt.eval, Expr.Lemmas.eval_abs h ρ e hs]
  | setComp v k e =>
    simp only [Stmt.absOk, Bool.and_eq_true] at hs
    intro ρ
    simp only [Stmt.abs, Stmt.eval, Expr.Lemmas.eval_abs h ρ k hs.1, Expr.Lemmas.eval_abs h ρ e hs.2]
  | letMut e rest ih =>
    simp only [Stmt.absOk, Bool.and_eq_true] at hs
    intro ρ
    simp only [Stmt.abs, Stmt.eval, Expr.Lemmas.eval_abs h ρ e hs.1, ih hs.2]
  | ite k t e iht ihe =>
    simp only [Stmt.absOk, Bool.and_eq_true] at hs
    intro ρ
    simp only [Stmt.abs, Stmt.eval, Expr.Lemmas.eval_abs h ρ k hs.1.1, iht hs.1.2, ihe hs.2]
  | forRange lo hi body ih =>
    simp only [Stmt.absOk, Bool.and_eq_true] at hs
    intro ρ
    simp only [Stmt.abs, Stmt.eval, Expr.Lemmas.eval_abs h ρ lo hs.1.1, Expr.Lemmas.eval_abs h ρ hi hs.1.2, ih hs.2]
  | store b i e => exact fun _ => rfl

/-- **A body that passes the check returns the same after the traversal.** -/
theorem Body.Lemmas.eval_abs (h : A.Sound c c') : ∀ {Γ : List Ty} {τ : Ty} (b : Body S Γ τ),
    b.absOk A = true → ∀ ρ : Env R Γ, (b.abs A).eval c' ρ = b.eval c ρ
  | _, _, .ret e, hb, ρ => Expr.Lemmas.eval_abs h ρ e hb
  | _, _, .letMut e rest, hb, ρ => by
    simp only [Body.absOk, Bool.and_eq_true] at hb
    simp only [Body.abs, Body.eval, Expr.Lemmas.eval_abs h ρ e hb.1, Body.Lemmas.eval_abs h rest hb.2]
  | _, _, .seq s rest, hb, ρ => by
    simp only [Body.absOk, Bool.and_eq_true] at hb
    simp only [Body.abs, Body.eval, Stmt.Lemmas.eval_abs h s hb.1, Body.Lemmas.eval_abs h rest hb.2]

end Sound

/-! ### The reads that are recognised -/

/-- **A read that is recognised**: at the index of the work item (`x[i]` of the item `i`: the identity pattern),
or at an entry of the row of the work item in a tensor with rows of `s` entries (`x[i, c]`: the block
pattern). -/
inductive ReadKind where
  | own
  | block (s : Nat)
  /-- In a launch with two axes, the entries of the row of the first index of the work item, in a tensor with
  rows of `s` entries: `x[i]` (`s = 1`) and `x[i, c]` of the item `(i, j)`. -/
  | axisFst (s : Nat)
  /-- In a launch with two axes, the entries of the row of the second index of the work item: `y[j]` and
  `y[j, c]` of the item `(i, j)`. -/
  | axisSnd (s : Nat)
  /-- The entry at the distance `c` after the index of the work item, in a tensor with at least `c` entries more
  than there are items: `x[i + c]` of the item `i`. -/
  | offset (c : Nat)
  /-- A real scalar that every item reads: a parameter of the kernel that is differentiated. -/
  | scalar
  /-- An entry of a tensor with `s` entries, the same for every item: `w[c]` with a literal `c` (a small tensor
  of coefficients read at the index of an unrolled loop). -/
  | fixed (s : Nat)
  /-- The entry at the distance `c`, of either sign, from the index of the work item, in a tensor with the
  entries of the launch, and nothing (zero) when that is outside: the neighbours `x[i + 1]` and `x[i - 1]` of a
  stencil under a guard. `p` is the position of the parameter of the kernel that bounds the guard of a neighbour
  after the item: it holds the number of items plus the literal `d` (the guard `gid + (c + d) < n + d`: `d = 0`
  for `i + 1 < n`, and `d = 1` for `i + 2 < n + 1`, the guard of the read `x[i + 2 - 1]` in a window). -/
  | shift (c : Int) (p : Nat) (d : Int)
  /-- In a launch with two axes over a tensor with its entries, the neighbour at the distance `c` along the first
  axis, under its guard: `x[i + c, j]` of the item `(i, j)`, nothing outside. `p` is the position of the
  parameter that holds the extent of the first axis. -/
  | shiftFst (c : Int) (p : Nat) (d : Int)
  /-- The neighbour at the distance `c` along the second axis, under its guard: `x[i, j + c]` of the item
  `(i, j)`. `p` is the position of the parameter that holds the extent of the second axis. -/
  | shiftSnd (c : Int) (p : Nat) (d : Int)
  /-- The neighbour at the distance `c₁` along the first axis and `c₂` along the second, neither zero, under the
  two guards of its indices: `x[i + c₁, j + c₂]` of the item `(i, j)`, a diagonal neighbour. `p₁` and `p₂` are
  the positions of the parameters that hold the extents of the two axes. -/
  | shiftGrid (c₁ : Int) (p₁ : Nat) (d₁ : Int) (c₂ : Int) (p₂ : Nat) (d₂ : Int)
  /-- The reads of the kind `κ`, and those of the kind `ρ`: a tensor that the kernel reads in several ways (the
  neighbours of a stencil and the item itself) is one input, whose slots are those of `κ`, then those of `ρ`
  (`AccessPattern.append`). A read is of the first of the two that recognises its index expression. -/
  | app (κ ρ : ReadKind)
  deriving DecidableEq, Repr

/-- The number of slots of the reads of a kind (`ReadKind.Lemmas.slots_pat`: those of its pattern). -/
def ReadKind.slots : ReadKind → Nat
  | .own => 1
  | .block s => s
  | .axisFst s => s
  | .axisSnd s => s
  | .offset _ => 1
  | .scalar => 1
  | .fixed s => s
  | .shift _ _ _ => 1
  | .shiftFst _ _ _ => 1
  | .shiftSnd _ _ _ => 1
  | .shiftGrid _ _ _ _ _ _ => 1
  | .app κ ρ => κ.slots + ρ.slots

/-- The access pattern of the reads of a kind (`nm`: the number of items, `m`: the extent of the second axis
of the launch, as expressions). -/
def ReadKind.pat (B : Sig) (nm m : IntExpr B) : ReadKind → AccessPattern B
  | .own => .identity B
  | .block s => .block B s
  | .axisFst s => .axisFst B s m
  | .axisSnd s => .axisSnd B s nm m
  | .offset c => .offset B c nm
  | .scalar => .broadcast B nm
  | .fixed s => .broadcastN B s nm
  | .shift c _ _ => .shift1 B c nm
  | .shiftFst c _ _ => .shiftFst B c m nm
  | .shiftSnd c _ _ => .shiftSnd B c m
  | .shiftGrid c₁ _ _ c₂ _ _ => .shiftGrid B c₁ c₂ m nm
  | .app κ ρ => (κ.pat B nm m).append (ρ.pat B nm m)

/-- The pattern of a kind has the slots of the kind. -/
theorem ReadKind.Lemmas.slots_pat {B : Sig} (nm m : IntExpr B) (κ : ReadKind) : (κ.pat B nm m).slots = κ.slots := by
  induction κ with
  | app κ ρ ihκ ihρ =>
    show (κ.pat B nm m).slots + (ρ.pat B nm m).slots = κ.slots + ρ.slots
    rw [ihκ, ihρ]
  | _ => rfl

/-- **The index expression is the index of the work item**: `gid`, or, in a launch with two axes, its row-major
form `gaxis 2 1 + nx * gaxis 2 0` (the form `compile_ofFn` gives the read `x[i, j]` of the item `(i, j)`), where
`nx` is a parameter that holds the extent of the second axis: `(p, 1) ∈ dims` for its number `p` (`DimOK`). -/
def Expr.isGid (dims : List (Nat × Nat)) {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Bool
  | _, .gid => true
  | _, .ibin .add (.gaxis 2 1) (.ibin .mul (.param v) (.gaxis 2 0)) => dims.contains (v.idx, 1)
  | _, _ => false

/-- The index expression is that of the work item: slot `0` of the identity pattern. -/
def Expr.ownSlot (dims : List (Nat × Nat)) {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) : Option Nat :=
  if e.isGid dims then some 0 else none

/-- **The index expression is `c + s * i` with `i` the index of the work item**: the number `c`. The forms are
`c + s * e` with `e` the index of the work item (the read `x[i, c]` of the item `i`), and, in a launch with two
axes, `(c + s * gaxis 2 1) + p * gaxis 2 0` with `p` a parameter that holds `s` times the extent of the second
axis, `(p, s) ∈ dims` (the read `x[i, j, c]` of the item `(i, j)`). -/
def Expr.blockBase (dims : List (Nat × Nat)) (s : Nat) {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .ibin .add (.litInt c) (.ibin .mul (.litInt s') e) =>
    if s' = (s : Int) ∧ e.isGid dims = true then some c else none
  | _, .ibin .add (.ibin .add (.litInt c) (.ibin .mul (.litInt s') (.gaxis 2 1)))
      (.ibin .mul (.param v) (.gaxis 2 0)) =>
    if s' = (s : Int) ∧ dims.contains (v.idx, s) = true then some c else none
  | _, _ => none

/-- The index expression is `c + s * i` with `c` below `s` and `i` the index of the work item, the entry `c` of
the row of the work item: slot `c` of the block pattern. -/
def Expr.blockSlot (dims : List (Nat × Nat)) (s : Nat) {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) : Option Nat :=
  (e.blockBase dims s).bind fun c => if 0 ≤ c ∧ c < (s : Int) then some c.toNat else none

/-- **The index expression is `c + s * a` with `a` the index `ax` of the work item of a launch with two axes**:
the number `c`. The forms are `gaxis 2 ax` (`s = 1`: the read `x[i]` or `y[j]` of the item `(i, j)`) and
`c + s * gaxis 2 ax` (the read `x[i, c]` or `y[j, c]`). -/
def Expr.axisBase (ax s : Nat) {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Int
  | _, .gaxis 2 a => if a = ax ∧ s = 1 then some 0 else none
  | _, .ibin .add (.litInt c) (.ibin .mul (.litInt s') (.gaxis 2 a)) =>
    if s' = (s : Int) ∧ a = ax then some c else none
  | _, _ => none

/-- The index expression is `c + s * a` with `c` below `s` and `a` the index `ax` of the work item: slot `c` of
an axis pattern. -/
def Expr.axisSlot (ax s : Nat) {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) : Option Nat :=
  (e.axisBase ax s).bind fun c => if 0 ≤ c ∧ c < (s : Int) then some c.toNat else none

/-- **The index expression is `gid + c`** (`Expr.offset?`, in `Site/FoldInt.lean`). -/
def Expr.isOffset (c : Nat) {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) : Bool := e.offset? == some (c : Int)

/-- **The index expression is a literal below `s`**: the entry of a tensor with `s` entries that every item
reads. -/
def Expr.fixedSlot (s : Nat) {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option Nat
  | _, .litInt c => if 0 ≤ c ∧ c < (s : Int) then some c.toNat else none
  | _, _ => none

/-- **The index expression of a read under a guard, at the distance `c` from the work item on a line**: the form
`select g i (-1)` that `Expr.guardIdx` gives a neighbour of a stencil, with `g` a guard that bounds `i`
(`Expr.lineShift?`). `p` is the position of the parameter of the bound. -/
def Expr.shiftSlot (c : Int) (p : Nat) (d : Int) {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Bool
  | _, .select g i (.litInt z) => z == -1 && g.lineShift? i == some (c, p, d)
  | _, _ => false

/-- **The index expression of a read under a guard, of the neighbour at the distance `c` along the first axis of
a launch with two axes** (`Expr.fstShift?`): `p` is the position of the parameter of the bound, and the parameter
of the row-major index holds the extent of the second axis (`(s, 1) ∈ dims`). -/
def Expr.fstShiftSlot (dims : List (Nat × Nat)) (c : Int) (p : Nat) (d : Int) {Γ : List Ty} :
    {τ : Ty} → Expr S Γ τ → Bool
  | _, .select g i (.litInt z) =>
    z == -1 &&
      match g.fstShift? i with
      | some (c', p', d', s) => c' == c && p' == p && d' == d && dims.contains (s, 1)
      | none => false
  | _, _ => false

/-- The same for the neighbour along the second axis (`Expr.sndShift?`). -/
def Expr.sndShiftSlot (dims : List (Nat × Nat)) (c : Int) (p : Nat) (d : Int) {Γ : List Ty} :
    {τ : Ty} → Expr S Γ τ → Bool
  | _, .select g i (.litInt z) =>
    z == -1 &&
      match g.sndShift? i with
      | some (c', p', d', s) => c' == c && p' == p && d' == d && dims.contains (s, 1)
      | none => false
  | _, _ => false

/-- **The index expression of a read under two guards, of the neighbour at the distances `c₁` and `c₂` along
the two axes of a launch with two axes** (`Expr.guardPair?`): `p₁` and `p₂` are the positions of the parameters
of the two bounds. -/
def Expr.gridShiftSlot (dims : List (Nat × Nat)) (c₁ : Int) (p₁ : Nat) (d₁ : Int) (c₂ : Int) (p₂ : Nat) (d₂ : Int)
    {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Bool
  | _, .select (.and g₁ g₂) i (.litInt z) =>
    z == -1 &&
      match i.rowMajor? with
      | some (i₀, i₁, s) =>
        g₁.axisNbr? 0 i₀ == some (c₁, p₁, d₁) && g₂.axisNbr? 1 i₁ == some (c₂, p₂, d₂) && dims.contains (s, 1)
      | none => false
  | _, _ => false

/-- **The slot that an index expression reads**, for the reads of a kind. -/
def ReadKind.slot (dims : List (Nat × Nat)) (κ : ReadKind) {Γ : List Ty} (e : Expr S Γ .int) : Option Nat :=
  match κ with
  | .own => e.ownSlot dims
  | .block s => e.blockSlot dims s
  | .axisFst s => e.axisSlot 0 s
  | .axisSnd s => e.axisSlot 1 s
  | .offset c => if e.isOffset c then some 0 else none
  | .scalar => none
  | .fixed s => e.fixedSlot s
  | .shift c p d => if e.shiftSlot c p d then some 0 else none
  | .shiftFst c p d => if e.fstShiftSlot dims c p d then some 0 else none
  | .shiftSnd c p d => if e.sndShiftSlot dims c p d then some 0 else none
  | .shiftGrid c₁ p₁ d₁ c₂ p₂ d₂ => if e.gridShiftSlot dims c₁ p₁ d₁ c₂ p₂ d₂ then some 0 else none
  | .app κ ρ =>
    match κ.slot dims e with
    | some k => some k
    | none => (ρ.slot dims e).map (κ.slots + ·)

section Kinds

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The parameters of the extents hold the extents**: in a launch with the extents `od`, for `(p, s) ∈ dims`
every parameter of integers at the position `p` is `s` times the extent of the second axis. Nothing is asked
with no pair. -/
def DimOK {ps : List Ty} : List (Nat × Nat) → Env R ps → List Nat → Prop
  | [], _, _ => True
  | (p, s) :: dims, params, od =>
    (∀ v : Var ps .int, v.idx = p → params.get v = ((od[1]?.getD 1 * s : Nat) : Int)) ∧ DimOK dims params od

omit [ROps R] in
/-- A parameter of an extent holds its multiple of the extent. -/
theorem DimOK.get {ps : List Ty} {params : Env R ps} {od : List Nat} {dims : List (Nat × Nat)}
    (hd : DimOK dims params od) {p s : Nat} (h : (p, s) ∈ dims) (v : Var ps .int) (hv : v.idx = p) :
    params.get v = ((od[1]?.getD 1 * s : Nat) : Int) := by
  induction dims with
  | nil => cases h
  | cons q dims ih =>
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact hd.1 v hv
    · exact ih hd.2 h

/-- **What the reads of a kind ask of the launch**, with the parameters `params`, the number `m` that the
pattern takes for the number of items, the extents `od` and the work item `i`. A read under a guard after the
item on a line (`ReadKind.shift`): the parameter of the bound holds the number of items, plus the literal of
the kind. A neighbour along the
first axis (`ReadKind.shiftFst`): the number of items is the product of the two extents, the item is one of them,
and the parameter of the bound holds the extent of the first axis. A neighbour along the second
(`ReadKind.shiftSnd`): the parameter of the bound holds the extent of the second axis. A neighbour along both
(`ReadKind.shiftGrid`): all of these. -/
def ReadKind.ItemsOK {ps : List Ty} (params : Env R ps) (m : Int) (od : List Nat) (i : Nat) : ReadKind → Prop
  | .shift c p d => 0 ≤ c → ∀ v : Var ps .int, v.idx = p → params.get v = m + d
  | .shiftFst c p d =>
    m = ((od[0]?.getD 1 * od[1]?.getD 1 : Nat) : Int) ∧ i < od[0]?.getD 1 * od[1]?.getD 1 ∧
      (0 ≤ c → ∀ v : Var ps .int, v.idx = p → params.get v = ((od[0]?.getD 1 : Nat) : Int) + d)
  | .shiftSnd c p d => 0 ≤ c → ∀ v : Var ps .int, v.idx = p → params.get v = ((od[1]?.getD 1 : Nat) : Int) + d
  | .shiftGrid c₁ p₁ d₁ c₂ p₂ d₂ =>
    m = ((od[0]?.getD 1 * od[1]?.getD 1 : Nat) : Int) ∧ i < od[0]?.getD 1 * od[1]?.getD 1 ∧
      (0 ≤ c₁ → ∀ v : Var ps .int, v.idx = p₁ → params.get v = ((od[0]?.getD 1 : Nat) : Int) + d₁) ∧
      (0 ≤ c₂ → ∀ v : Var ps .int, v.idx = p₂ → params.get v = ((od[1]?.getD 1 : Nat) : Int) + d₂)
  | .app κ ρ => κ.ItemsOK params m od i ∧ ρ.ItemsOK params m od i
  | _ => True

/-- What the reads of the kinds of a list ask of the launch. -/
def ItemsOK {ps : List Ty} : List ReadKind → Env R ps → Int → List Nat → Nat → Prop
  | [], _, _, _, _ => True
  | κ :: kinds, params, m, od, i => κ.ItemsOK params m od i ∧ ItemsOK kinds params m od i

omit [ROps R] in
/-- What the reads of a kind of the list ask of the launch. -/
theorem ItemsOK.get {ps : List Ty} {params : Env R ps} {m : Int} {od : List Nat} {i : Nat} :
    ∀ {kinds : List ReadKind}, ItemsOK kinds params m od i → ∀ {a : Nat} {κ : ReadKind}, kinds[a]? = some κ →
      κ.ItemsOK params m od i
  | [], _, _, _, h => by cases h
  | _ :: _, hk, 0, _, h => by
    obtain rfl := Option.some.inj h
    exact hk.1
  | _ :: _, hk, _ + 1, _, h => ItemsOK.get hk.2 h

/-- **An index expression that is the index of the work item evaluates to it**, in a context whose parameters of
the extents hold the extents. -/
theorem Expr.Lemmas.eval_of_isGid (dims : List (Nat × Nat)) {Γ : List Ty} (e : Expr S Γ .int)
    (h : e.isGid dims = true) (c : Ctx R S) (ρ : Env R Γ) (hd : DimOK dims c.params c.odims) :
    e.eval c ρ = (c.gid : Int) := by
  unfold Expr.isGid at h
  split at h
  · rfl
  · rename_i v _
    have hv := hd.get (p := v.idx) (s := 1) (by simpa using h) v rfl
    rw [Nat.mul_one] at hv
    simp only [Expr.eval, IBin.eval, hv]
    rw [Expr.Lemmas.axisIndex_two_zero, Expr.Lemmas.axisIndex_two_one,
      Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
    exact Int.emod_add_mul_ediv _ _
  · cases h

/-- **An index expression `c + s * i` evaluates to it**, with `i` the position of the work item. -/
theorem Expr.Lemmas.eval_of_blockBase (dims : List (Nat × Nat)) (s : Nat) {Γ : List Ty} (e : Expr S Γ .int)
    (b : Int) (h : e.blockBase dims s = some b) (c : Ctx R S) (ρ : Env R Γ) (hd : DimOK dims c.params c.odims) :
    e.eval c ρ = b + (s : Int) * (c.gid : Int) := by
  unfold Expr.blockBase at h
  split at h
  · rename_i e' _
    split at h
    · rename_i hc
      obtain ⟨rfl, hg⟩ := hc
      obtain rfl := Option.some.inj h
      simp only [Expr.eval, IBin.eval, Expr.Lemmas.eval_of_isGid dims e' hg c ρ hd]
    · cases h
  · rename_i v _
    split at h
    · rename_i hc
      obtain ⟨rfl, hm⟩ := hc
      obtain rfl := Option.some.inj h
      have hv := hd.get (p := v.idx) (s := s) (by simpa using hm) v rfl
      simp only [Expr.eval, IBin.eval, hv]
      rw [Expr.Lemmas.axisIndex_two_zero, Expr.Lemmas.axisIndex_two_one,
        Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
      have hg := Int.emod_add_mul_ediv (c.gid : Int) ((c.odims[1]?.getD 1 : Nat) : Int)
      push_cast
      linear_combination (s : Int) * hg
    · cases h
  · cases h

/-- **An index expression `c + s * a` evaluates to it**, with `a` the index `ax` of the work item of a launch
with two axes. -/
theorem Expr.Lemmas.eval_of_axisBase (ax s : Nat) {Γ : List Ty} (e : Expr S Γ .int) (b : Int)
    (h : e.axisBase ax s = some b) (c : Ctx R S) (ρ : Env R Γ) :
    e.eval c ρ = b + (s : Int) * (Expr.gaxis 2 ax : Expr S Γ .int).eval c ρ := by
  unfold Expr.axisBase at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain rfl := Option.some.inj h
      simp
    · cases h
  · split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain rfl := Option.some.inj h
      simp only [Expr.eval, IBin.eval]
    · cases h
  · cases h

/-- The slot of an axis pattern that an index expression reads: below the number of slots, and the expression
evaluates to `k + s * a` with `a` the index `ax` of the work item. -/
theorem Expr.Lemmas.eval_of_axisSlot (ax s : Nat) {Γ : List Ty} (e : Expr S Γ .int) (k : Nat)
    (h : e.axisSlot ax s = some k) :
    k < s ∧ ∀ (c : Ctx R S) (ρ : Env R Γ),
      e.eval c ρ = (k : Int) + (s : Int) * (Expr.gaxis 2 ax : Expr S Γ .int).eval c ρ := by
  simp only [Expr.axisSlot, Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, h⟩ := h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    refine ⟨by omega, fun c ρ => ?_⟩
    rw [Expr.Lemmas.eval_of_axisBase ax s e b hb c ρ, Int.toNat_of_nonneg hc.1]
  · cases h

/-- An index expression at the distance `k` after `gid` evaluates to `gid + k` (stated for an expression of any
type that is an integer, for the induction). -/
theorem Expr.Lemmas.eval_of_offset? {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) (ctx : Ctx R S) (ρ : Env R Γ) :
    ∀ (k : Int), e.offset? = some k → ∀ hτ : τ = .int, (hτ ▸ e : Expr S Γ .int).eval ctx ρ = (ctx.gid : Int) + k := by
  fun_induction Expr.offset? e with
  | case1 =>
    intro k h hτ
    obtain rfl := Option.some.inj h
    simp [Expr.eval]
  | case2 e c ih =>
    intro k h hτ
    obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp h
    have := ih k' hk' rfl
    simp only [Expr.eval, IBin.eval] at this ⊢
    rw [this, Int.add_assoc]
  | case3 => intro k h; cases h

/-- An index expression `gid + c` evaluates to it. -/
theorem Expr.Lemmas.eval_of_isOffset (c : Nat) {Γ : List Ty} (e : Expr S Γ .int) (h : e.isOffset c = true)
    (ctx : Ctx R S) (ρ : Env R Γ) : e.eval ctx ρ = (ctx.gid : Int) + (c : Int) :=
  Expr.Lemmas.eval_of_offset? e ctx ρ _ (by simpa [Expr.isOffset] using h) rfl

/-- An index expression that is a literal below `s` evaluates to it. -/
theorem Expr.Lemmas.eval_of_fixedSlot (s : Nat) {Γ : List Ty} (e : Expr S Γ .int) (k : Nat)
    (h : e.fixedSlot s = some k) : k < s ∧ ∀ (c : Ctx R S) (ρ : Env R Γ), e.eval c ρ = (k : Int) := by
  unfold Expr.fixedSlot at h
  split at h
  · split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      exact ⟨by omega, fun c ρ => by simp only [Expr.eval, Int.toNat_of_nonneg hc.1]⟩
    · cases h
  · cases h

/-- A guard `gid + c < n` with `n` a parameter evaluates to the comparison. -/
theorem Expr.Lemmas.eval_of_upper? {Γ : List Ty} (g : Expr S Γ .bool) (c : Int) (p : Nat)
    (h : g.upper? = some (c, p)) (ctx : Ctx R S) (ρ : Env R Γ) :
    ∃ v : Var S.params .int, v.idx = p ∧ g.eval ctx ρ = decide ((ctx.gid : Int) + c < ctx.params.get v) := by
  unfold Expr.upper? at h
  split at h
  · rename_i e v _
    obtain ⟨c', hc', hcp⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcp
    have e1 := Expr.Lemmas.eval_of_offset? e ctx ρ c' hc' rfl
    simp only at e1
    exact ⟨v, rfl, by simp only [Expr.eval, Cmp.evalInt, e1]⟩
  · cases h

/-- A guard `a < gid` evaluates to the comparison. -/
theorem Expr.Lemmas.eval_of_lower? {Γ : List Ty} (g : Expr S Γ .bool) (a : Int) (h : g.lower? = some a)
    (ctx : Ctx R S) (ρ : Env R Γ) : g.eval ctx ρ = decide (a < (ctx.gid : Int)) := by
  unfold Expr.lower? at h
  split at h
  · obtain rfl := Option.some.inj h
    rfl
  · cases h

/-- An index expression `max (gid - d) 0` evaluates to it. -/
theorem Expr.Lemmas.eval_of_before? {Γ : List Ty} (i : Expr S Γ .int) (d : Int) (h : i.before? = some d)
    (ctx : Ctx R S) (ρ : Env R Γ) :
    i.eval ctx ρ = if (ctx.gid : Int) - d < 0 then 0 else (ctx.gid : Int) - d := by
  unfold Expr.before? at h
  split at h
  · split at h
    · rename_i hz
      obtain rfl := Option.some.inj h
      subst hz
      rfl
    · cases h
  · cases h

omit [ROps R] in
/-- A bound that is moved with the index: `x + k < m + (k - c)` is `x + c < m`. -/
theorem Expr.Lemmas.add_lt_add_sub_iff (x k c m : Int) : x + k < m + (k - c) ↔ x + c < m := by omega

/-- **A guard that bounds an index at the distance `c` on a line selects the index at the distance, and `-1`
outside the bound that the sign of `c` leaves open**, in a context whose parameter at the position `p` holds
`m + d`. -/
theorem Expr.Lemmas.eval_of_lineShift? {Γ : List Ty} (g : Expr S Γ .bool) (i : Expr S Γ .int) (c : Int) (p : Nat)
    (d : Int) (h : g.lineShift? i = some (c, p, d)) (ctx : Ctx R S) (ρ : Env R Γ) (m : Int)
    (hp : 0 ≤ c → ∀ v : Var S.params .int, v.idx = p → ctx.params.get v = m + d) :
    (bif g.eval ctx ρ then i.eval ctx ρ else -1) =
      if 0 ≤ c then (bif decide ((ctx.gid : Int) + c < m) then (ctx.gid : Int) + c else -1)
      else (bif decide ((0 : Int) ≤ (ctx.gid : Int) + c) then (ctx.gid : Int) + c else -1) := by
  unfold Expr.lineShift? at h
  split at h
  · rename_i k' p' hu
    split at h
    · rename_i c' ho
      split at h
      · rename_i hc0
        obtain ⟨rfl, h'⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        obtain ⟨v, hv, hg⟩ := Expr.Lemmas.eval_of_upper? g _ _ hu ctx ρ
        have e2 := Expr.Lemmas.eval_of_offset? i ctx ρ _ ho rfl
        simp only at e2
        have hc : (0 : Int) ≤ c' := by omega
        rw [hg, e2, hp hc v hv, ite_eq_left hc,
          decide_eq_decide.mpr (Expr.Lemmas.add_lt_add_sub_iff (ctx.gid : Int) k' c' m)]
      · cases h
    · cases h
  · rename_i a d' _ hl hb
    split at h
    · rename_i hif
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hif
      obtain ⟨rfl, h'⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      obtain ⟨ha, rfl⟩ := hif
      have hc : ¬ (0 : Int) ≤ -(a + 1) := by omega
      rw [Expr.Lemmas.eval_of_lower? g a hl ctx ρ, Expr.Lemmas.eval_of_before? i _ hb ctx ρ, ite_eq_right hc]
      by_cases hg : a < (ctx.gid : Int)
      · have h₂ : (0 : Int) ≤ (ctx.gid : Int) + -(a + 1) := by omega
        have h₃ : ¬ ((ctx.gid : Int) - (a + 1) < 0) := by omega
        simp only [hg, h₂, h₃, decide_true, Bool.cond_true, ite_false]
        exact Int.sub_eq_add_neg
      · have h₂ : ¬ (0 : Int) ≤ (ctx.gid : Int) + -(a + 1) := by omega
        simp only [hg, h₂, decide_false, Bool.cond_false]
    · cases h
  · cases h

/-- **The index expression of a read under a guard at the distance `c` on a line evaluates to the index at the
distance, or to `-1` outside the bound that the sign of `c` leaves open**, in a context whose parameter at the
position `p` holds `m`. -/
theorem Expr.Lemmas.eval_of_shiftSlot (c : Int) (p : Nat) (d : Int) {Γ : List Ty} (e : Expr S Γ .int)
    (h : e.shiftSlot c p d = true) (ctx : Ctx R S) (ρ : Env R Γ) (m : Int)
    (hp : 0 ≤ c → ∀ v : Var S.params .int, v.idx = p → ctx.params.get v = m + d) :
    e.eval ctx ρ =
      if 0 ≤ c then (bif decide ((ctx.gid : Int) + c < m) then (ctx.gid : Int) + c else -1)
      else (bif decide ((0 : Int) ≤ (ctx.gid : Int) + c) then (ctx.gid : Int) + c else -1) := by
  unfold Expr.shiftSlot at h
  split at h
  · rename_i g i z _
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hl⟩ := h
    exact Expr.Lemmas.eval_of_lineShift? g i c p d hl ctx ρ m hp
  · cases h

/-- An expression at the distance `k` after the index `a` of the work item of a launch with two axes evaluates
to the index plus `k` (stated for an expression of any type that is an integer, for the induction). -/
theorem Expr.Lemmas.eval_of_axisOffset? (a : Nat) {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) (ctx : Ctx R S)
    (ρ : Env R Γ) :
    ∀ (k : Int), e.axisOffset? a = some k → ∀ hτ : τ = .int,
      (hτ ▸ e : Expr S Γ .int).eval ctx ρ = ((axisIndex ctx.odims ctx.gid 2 a : Nat) : Int) + k := by
  fun_induction Expr.axisOffset? a e with
  | case1 r a' h =>
    intro k hk hτ
    obtain rfl := Option.some.inj hk
    obtain ⟨rfl, rfl⟩ := h
    simp [Expr.eval]
  | case2 => intro k hk; cases hk
  | case3 e c ih =>
    intro k hk hτ
    obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hk
    have := ih k' hk' rfl
    simp only [Expr.eval, IBin.eval] at this ⊢
    rw [this, Int.add_assoc]
  | case4 => intro k hk; cases hk

/-- An expression `max (gaxis 2 a - d) 0` evaluates to it. -/
theorem Expr.Lemmas.eval_of_axisBefore? (a : Nat) {Γ : List Ty} (i : Expr S Γ .int) (d : Int)
    (h : i.axisBefore? a = some d) (ctx : Ctx R S) (ρ : Env R Γ) :
    i.eval ctx ρ = if ((axisIndex ctx.odims ctx.gid 2 a : Nat) : Int) - d < 0 then 0
      else ((axisIndex ctx.odims ctx.gid 2 a : Nat) : Int) - d := by
  unfold Expr.axisBefore? at h
  split at h
  · split at h
    · rename_i hz
      obtain rfl := Option.some.inj h
      obtain ⟨rfl, rfl, rfl⟩ := hz
      rfl
    · cases h
  · cases h

/-- A guard `gaxis 2 a + c < n` with `n` a parameter evaluates to the comparison. -/
theorem Expr.Lemmas.eval_of_upperAx? (a : Nat) {Γ : List Ty} (g : Expr S Γ .bool) (c : Int) (p : Nat)
    (h : g.upperAx? a = some (c, p)) (ctx : Ctx R S) (ρ : Env R Γ) :
    ∃ v : Var S.params .int, v.idx = p ∧
      g.eval ctx ρ = decide (((axisIndex ctx.odims ctx.gid 2 a : Nat) : Int) + c < ctx.params.get v) := by
  unfold Expr.upperAx? at h
  split at h
  · rename_i e v _
    obtain ⟨c', hc', hcp⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcp
    have e1 := Expr.Lemmas.eval_of_axisOffset? a e ctx ρ c' hc' rfl
    simp only at e1
    exact ⟨v, rfl, by simp only [Expr.eval, Cmp.evalInt, e1]⟩
  · cases h

/-- A guard `k < gaxis 2 a` evaluates to the comparison. -/
theorem Expr.Lemmas.eval_of_lowerAx? (a : Nat) {Γ : List Ty} (g : Expr S Γ .bool) (k : Int)
    (h : g.lowerAx? a = some k) (ctx : Ctx R S) (ρ : Env R Γ) :
    g.eval ctx ρ = decide (k < ((axisIndex ctx.odims ctx.gid 2 a : Nat) : Int)) := by
  unfold Expr.lowerAx? at h
  split at h
  · split at h
    · rename_i hz
      obtain rfl := Option.some.inj h
      obtain ⟨rfl, rfl⟩ := hz
      rfl
    · cases h
  · cases h

/-- A row-major index evaluates to its two parts, with the value of its parameter. -/
theorem Expr.Lemmas.eval_of_rowMajor? {Γ : List Ty} (i i₀ i₁ : Expr S Γ .int) (s : Nat)
    (h : i.rowMajor? = some (i₀, i₁, s)) (ctx : Ctx R S) (ρ : Env R Γ) :
    ∃ v : Var S.params .int, v.idx = s ∧ i.eval ctx ρ = i₁.eval ctx ρ + ctx.params.get v * i₀.eval ctx ρ := by
  unfold Expr.rowMajor? at h
  split at h
  · rename_i j v i' _
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨v, rfl, rfl⟩
  · cases h

/-- **A guard that bounds an index along an axis is the check of the bound that the sign of the distance leaves
open, and under it the index is that of the work item moved by the distance**, in a context whose parameter at
the position `p` holds `P + d`. -/
theorem Expr.Lemmas.eval_of_axisNbr? (a : Nat) {Γ : List Ty} (g : Expr S Γ .bool) (e : Expr S Γ .int) (c : Int)
    (p : Nat) (d : Int) (h : g.axisNbr? a e = some (c, p, d)) (ctx : Ctx R S) (ρ : Env R Γ) (P : Int)
    (hp : 0 ≤ c → ∀ v : Var S.params .int, v.idx = p → ctx.params.get v = P + d) :
    (g.eval ctx ρ =
        if 0 ≤ c then decide (((axisIndex ctx.odims ctx.gid 2 a : Nat) : Int) + c < P)
        else decide ((0 : Int) ≤ ((axisIndex ctx.odims ctx.gid 2 a : Nat) : Int) + c)) ∧
      (g.eval ctx ρ = true → e.eval ctx ρ = ((axisIndex ctx.odims ctx.gid 2 a : Nat) : Int) + c) := by
  unfold Expr.axisNbr? at h
  split at h
  · rename_i k' p' hu
    split at h
    · rename_i c' ho
      split at h
      · rename_i hc0
        obtain ⟨rfl, h'⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        obtain ⟨v, hv, hg⟩ := Expr.Lemmas.eval_of_upperAx? a g _ _ hu ctx ρ
        have e2 := Expr.Lemmas.eval_of_axisOffset? a e ctx ρ _ ho rfl
        simp only at e2
        have hc : (0 : Int) ≤ c' := by omega
        exact ⟨by rw [hg, hp hc v hv, ite_eq_left hc,
          decide_eq_decide.mpr (Expr.Lemmas.add_lt_add_sub_iff _ k' c' P)], fun _ => e2⟩
      · cases h
    · cases h
  · rename_i k d' _ hl hb
    split at h
    · rename_i hif
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hif
      obtain ⟨rfl, h'⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      obtain ⟨hk, rfl⟩ := hif
      have hc : ¬ (0 : Int) ≤ -(k + 1) := by omega
      rw [Expr.Lemmas.eval_of_lowerAx? a g k hl ctx ρ, Expr.Lemmas.eval_of_axisBefore? a e _ hb ctx ρ,
        ite_eq_right hc]
      refine ⟨?_, fun hg => ?_⟩
      · rw [decide_eq_decide]
        omega
      · have hg' := of_decide_eq_true hg
        rw [ite_eq_right (by omega)]
        exact Int.sub_eq_add_neg
    · cases h
  · cases h

/-- **The rows of a grid, by the positions of their points**: with rows of `nx` points, the row `t` is before
the row `ny` exactly when the position `r + nx * t` of its point `r` is before `ny * nx`, and it is a row exactly
when the position is one. -/
theorem Expr.Lemmas.row_lt_iff (nx ny t r : Int) (hr0 : 0 ≤ r) (hr : r < nx) :
    (t < ny ↔ r + nx * t < ny * nx) ∧ (0 ≤ t ↔ 0 ≤ r + nx * t) := by
  have hnx : (0 : Int) ≤ nx := by omega
  refine ⟨⟨fun h => ?_, fun h => Int.not_le.mp fun hc => ?_⟩, ⟨fun h => ?_, fun h => Int.not_lt.mp fun hc => ?_⟩⟩
  · have := Int.mul_le_mul_of_nonneg_left (show t + 1 ≤ ny by omega) hnx
    rw [Int.mul_add, Int.mul_one, Int.mul_comm nx ny] at this
    omega
  · have := Int.mul_le_mul_of_nonneg_left hc hnx
    rw [Int.mul_comm nx ny] at this
    omega
  · have := Int.mul_nonneg hnx h
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show t + 1 ≤ 0 by omega) hnx
    rw [Int.mul_add, Int.mul_one, Int.mul_zero] at this
    omega

/-- **The neighbour of a point of a grid in the row at the distance `c`**, for the point at the row-major position
`gid` of a grid with `ny` rows of `nx` points: its position, and the two bounds of its row as bounds of the
position. -/
theorem Expr.Lemmas.grid_row (gid ny nx : Nat) (c : Int) (hi : gid < ny * nx) :
    ((gid : Int).tmod (nx : Int) + (nx : Int) * ((gid : Int) / (nx : Int) + c) = (gid : Int) + c * (nx : Int)) ∧
      ((gid : Int) / (nx : Int) + c < (ny : Int) ↔ (gid : Int) + c * (nx : Int) < ((ny * nx : Nat) : Int)) ∧
      ((0 : Int) ≤ (gid : Int) / (nx : Int) + c ↔ (0 : Int) ≤ (gid : Int) + c * (nx : Int)) := by
  have hnx : 0 < nx := Rel.Lemmas.pos_of_lt_mul hi
  have htm : (gid : Int).tmod (nx : Int) = (gid : Int) % (nx : Int) :=
    Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)
  have hdm : (gid : Int) % (nx : Int) + (nx : Int) * ((gid : Int) / (nx : Int)) = (gid : Int) :=
    Int.emod_add_mul_ediv _ _
  have hr0 : 0 ≤ (gid : Int) % (nx : Int) := Int.emod_nonneg _ (by omega)
  have hr : (gid : Int) % (nx : Int) < (nx : Int) := Int.emod_lt_of_pos _ (by omega)
  have he : (gid : Int).tmod (nx : Int) + (nx : Int) * ((gid : Int) / (nx : Int) + c)
      = (gid : Int) + c * (nx : Int) := by
    rw [htm, Int.mul_add, Int.mul_comm (nx : Int) c]
    omega
  obtain ⟨h1, h2⟩ := Expr.Lemmas.row_lt_iff (nx : Int) (ny : Int) ((gid : Int) / (nx : Int) + c)
    ((gid : Int) % (nx : Int)) hr0 hr
  rw [← htm, he] at h1 h2
  rw [Int.natCast_mul]
  exact ⟨he, h1, h2⟩

/-- **The index expression of a read under a guard of the neighbour at the distance `c` along the first axis
evaluates to the row-major position at the distance `c` rows, or to `-1` outside the bound that the sign of `c`
leaves open**: for a work item of the launch, in a context whose parameters of the extents hold the extents and
whose parameter at the position `p` holds the extent of the first axis. -/
theorem Expr.Lemmas.eval_of_fstShiftSlot (dims : List (Nat × Nat)) (c : Int) (p : Nat) (d : Int) {Γ : List Ty}
    (e : Expr S Γ .int) (h : e.fstShiftSlot dims c p d = true) (ctx : Ctx R S) (ρ : Env R Γ)
    (hd : DimOK dims ctx.params ctx.odims) (hi : ctx.gid < ctx.odims[0]?.getD 1 * ctx.odims[1]?.getD 1)
    (hp : 0 ≤ c → ∀ v : Var S.params .int, v.idx = p →
      ctx.params.get v = ((ctx.odims[0]?.getD 1 : Nat) : Int) + d) :
    e.eval ctx ρ =
      if 0 ≤ c then
        (bif decide ((ctx.gid : Int) + c * ((ctx.odims[1]?.getD 1 : Nat) : Int)
            < ((ctx.odims[0]?.getD 1 * ctx.odims[1]?.getD 1 : Nat) : Int))
          then (ctx.gid : Int) + c * ((ctx.odims[1]?.getD 1 : Nat) : Int) else -1)
      else
        (bif decide ((0 : Int) ≤ (ctx.gid : Int) + c * ((ctx.odims[1]?.getD 1 : Nat) : Int))
          then (ctx.gid : Int) + c * ((ctx.odims[1]?.getD 1 : Nat) : Int) else -1) := by
  unfold Expr.fstShiftSlot at h
  split at h
  · rename_i g i z _
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hl⟩ := h
    split at hl
    · rename_i c' p' d' s hfs
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hl
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hmem⟩ := hl
      unfold Expr.fstShift? at hfs
      split at hfs
      · rename_i i₀ i₁ s' hrm
        split at hfs
        · rename_i hax
          obtain ⟨⟨c'', p'', d''⟩, hn, heq⟩ := Option.map_eq_some_iff.mp hfs
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
          obtain ⟨v, hv, hie⟩ := Expr.Lemmas.eval_of_rowMajor? i i₀ i₁ _ hrm ctx ρ
          have hs := hd.get hmem v hv
          rw [Nat.mul_one] at hs
          have h1 := Expr.Lemmas.eval_of_axisOffset? 1 i₁ ctx ρ 0 (beq_iff_eq.mp hax) rfl
          obtain ⟨hg, hi₀⟩ := Expr.Lemmas.eval_of_axisNbr? 0 g i₀ _ _ _ hn ctx ρ _ hp
          obtain ⟨he, hup, hdn⟩ := Expr.Lemmas.grid_row ctx.gid _ _ c'' hi
          simp only [Int.add_zero] at h1
          rw [Expr.Lemmas.axisIndex_two_zero] at hg hi₀
          rw [Expr.Lemmas.axisIndex_two_one] at h1
          show (bif g.eval ctx ρ then i.eval ctx ρ else -1) = _
          by_cases hc : 0 ≤ c''
          · rw [ite_eq_left hc] at hg ⊢
            cases hgv : g.eval ctx ρ with
            | true =>
              have hlt := of_decide_eq_true (hg.symm.trans hgv)
              rw [Bool.cond_true, decide_eq_true (hup.mp hlt), Bool.cond_true, hie, hi₀ hgv, h1, hs]
              exact he
            | false =>
              have hlt := of_decide_eq_false (hg.symm.trans hgv)
              rw [Bool.cond_false, decide_eq_false (fun h' => hlt (hup.mpr h')), Bool.cond_false]
          · rw [ite_eq_right hc] at hg ⊢
            cases hgv : g.eval ctx ρ with
            | true =>
              have hlt := of_decide_eq_true (hg.symm.trans hgv)
              rw [Bool.cond_true, decide_eq_true (hdn.mp hlt), Bool.cond_true, hie, hi₀ hgv, h1, hs]
              exact he
            | false =>
              have hlt := of_decide_eq_false (hg.symm.trans hgv)
              rw [Bool.cond_false, decide_eq_false (fun h' => hlt (hdn.mpr h')), Bool.cond_false]
        · cases hfs
      · cases hfs
    · cases hl
  · cases h

/-- **The index expression of a read under a guard of the neighbour at the distance `c` along the second axis
evaluates to the row-major position at the distance `c`, or to `-1` when the neighbour leaves the row on the side
that the sign of `c` leaves open**: in a context whose parameters of the extents hold the extents and whose
parameter at the position `p` holds the extent of the second axis. -/
theorem Expr.Lemmas.eval_of_sndShiftSlot (dims : List (Nat × Nat)) (c : Int) (p : Nat) (d : Int) {Γ : List Ty}
    (e : Expr S Γ .int) (h : e.sndShiftSlot dims c p d = true) (ctx : Ctx R S) (ρ : Env R Γ)
    (hd : DimOK dims ctx.params ctx.odims)
    (hp : 0 ≤ c → ∀ v : Var S.params .int, v.idx = p →
      ctx.params.get v = ((ctx.odims[1]?.getD 1 : Nat) : Int) + d) :
    e.eval ctx ρ =
      if 0 ≤ c then
        (bif decide ((ctx.gid : Int).tmod ((ctx.odims[1]?.getD 1 : Nat) : Int) + c
            < ((ctx.odims[1]?.getD 1 : Nat) : Int))
          then (ctx.gid : Int) + c else -1)
      else
        (bif decide ((0 : Int) ≤ (ctx.gid : Int).tmod ((ctx.odims[1]?.getD 1 : Nat) : Int) + c)
          then (ctx.gid : Int) + c else -1) := by
  unfold Expr.sndShiftSlot at h
  split at h
  · rename_i g i z _
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hl⟩ := h
    split at hl
    · rename_i c' p' d' s hfs
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hl
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hmem⟩ := hl
      unfold Expr.sndShift? at hfs
      split at hfs
      · rename_i i₀ i₁ s' hrm
        split at hfs
        · rename_i hax
          obtain ⟨⟨c'', p'', d''⟩, hn, heq⟩ := Option.map_eq_some_iff.mp hfs
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
          obtain ⟨v, hv, hie⟩ := Expr.Lemmas.eval_of_rowMajor? i i₀ i₁ _ hrm ctx ρ
          have hs := hd.get hmem v hv
          rw [Nat.mul_one] at hs
          have h0 := Expr.Lemmas.eval_of_axisOffset? 0 i₀ ctx ρ 0 (beq_iff_eq.mp hax) rfl
          obtain ⟨hg, hi₁⟩ := Expr.Lemmas.eval_of_axisNbr? 1 g i₁ _ _ _ hn ctx ρ _ hp
          simp only [Int.add_zero] at h0
          rw [Expr.Lemmas.axisIndex_two_one] at hg hi₁
          rw [Expr.Lemmas.axisIndex_two_zero] at h0
          have he : (ctx.gid : Int).tmod ((ctx.odims[1]?.getD 1 : Nat) : Int) + c''
              + ((ctx.odims[1]?.getD 1 : Nat) : Int) * ((ctx.gid : Int) / ((ctx.odims[1]?.getD 1 : Nat) : Int))
              = (ctx.gid : Int) + c'' := by
            have hdm := Int.emod_add_mul_ediv (ctx.gid : Int) ((ctx.odims[1]?.getD 1 : Nat) : Int)
            rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
            omega
          show (bif g.eval ctx ρ then i.eval ctx ρ else -1) = _
          by_cases hc : 0 ≤ c''
          · rw [ite_eq_left hc] at hg ⊢
            cases hgv : g.eval ctx ρ with
            | true =>
              have hlt := of_decide_eq_true (hg.symm.trans hgv)
              rw [Bool.cond_true, decide_eq_true hlt, Bool.cond_true, hie, hi₁ hgv, h0, hs]
              exact he
            | false =>
              have hlt := of_decide_eq_false (hg.symm.trans hgv)
              rw [Bool.cond_false, decide_eq_false hlt, Bool.cond_false]
          · rw [ite_eq_right hc] at hg ⊢
            cases hgv : g.eval ctx ρ with
            | true =>
              have hlt := of_decide_eq_true (hg.symm.trans hgv)
              rw [Bool.cond_true, decide_eq_true hlt, Bool.cond_true, hie, hi₁ hgv, h0, hs]
              exact he
            | false =>
              have hlt := of_decide_eq_false (hg.symm.trans hgv)
              rw [Bool.cond_false, decide_eq_false hlt, Bool.cond_false]
        · cases hfs
      · cases hfs
    · cases hl
  · cases h

/-- **Two guards, one per axis, and a row-major index under them, as the position of the neighbour on the
grid**: the guard of each axis is the check of the bound that the sign of its distance leaves open (`b₁`, `b₂`),
and under them the two indices are those of the item at the position `G` moved by the distances. -/
theorem Expr.Lemmas.grid_nbr (G ny nx : Nat) (c₁ c₂ : Int) (hG : G < ny * nx) (b₁ b₂ : Bool) (v₀ v₁ v : Int)
    (hg₁ : b₁ = if 0 ≤ c₁ then decide ((G : Int) / (nx : Int) + c₁ < (ny : Int))
      else decide ((0 : Int) ≤ (G : Int) / (nx : Int) + c₁))
    (hg₂ : b₂ = if 0 ≤ c₂ then decide (((G % nx : Nat) : Int) + c₂ < (nx : Int))
      else decide ((0 : Int) ≤ ((G % nx : Nat) : Int) + c₂))
    (h₀ : b₁ = true → v₀ = (G : Int) / (nx : Int) + c₁) (h₁ : b₂ = true → v₁ = ((G % nx : Nat) : Int) + c₂)
    (hv : v = v₁ + (nx : Int) * v₀) :
    (bif b₁ && b₂ then v else -1) = Rel.gridPos ny nx c₁ c₂ G := by
  have hnx : 0 < nx := Rel.Lemmas.pos_of_lt_mul hG
  have hr : ((G % nx : Nat) : Int) < (nx : Int) := Int.ofNat_lt.mpr (Nat.mod_lt G hnx)
  have hr0 : (0 : Int) ≤ ((G % nx : Nat) : Int) := Int.natCast_nonneg _
  have hdm : ((G % nx : Nat) : Int) + (nx : Int) * ((G : Int) / (nx : Int)) = (G : Int) := by
    rw [Int.natCast_emod]
    exact Int.emod_add_mul_ediv _ _
  have hq0 : (0 : Int) ≤ (G : Int) / (nx : Int) := Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hq : (G : Int) / (nx : Int) < (ny : Int) :=
    Int.ediv_lt_of_lt_mul (Int.ofNat_lt.mpr hnx) (by rw [← Int.natCast_mul]; exact Int.ofNat_lt.mpr hG)
  have hpos : ((G % nx : Nat) : Int) + c₂ + (nx : Int) * ((G : Int) / (nx : Int) + c₁)
      = (G : Int) + c₂ + c₁ * (nx : Int) := by
    rw [Int.mul_add, Int.mul_comm (nx : Int) c₁]
    omega
  unfold Rel.gridPos
  by_cases hcol : 0 ≤ ((G % nx : Nat) : Int) + c₂ ∧ ((G % nx : Nat) : Int) + c₂ < (nx : Int)
  · obtain ⟨hlt, hge⟩ := Expr.Lemmas.row_lt_iff (nx : Int) (ny : Int) ((G : Int) / (nx : Int) + c₁)
      (((G % nx : Nat) : Int) + c₂) hcol.1 hcol.2
    rw [hpos] at hlt hge
    have hb₂ : b₂ = true := by
      rw [hg₂]
      split <;> exact decide_eq_true (by omega)
    by_cases hrow : 0 ≤ (G : Int) + c₂ + c₁ * (nx : Int) ∧ (G : Int) + c₂ + c₁ * (nx : Int) < (ny : Int) * (nx : Int)
    · have hb₁ : b₁ = true := by
        rw [hg₁]
        split
        · exact decide_eq_true (hlt.mpr hrow.2)
        · exact decide_eq_true (hge.mpr hrow.1)
      rw [ite_eq_left ⟨hcol, hrow⟩, hb₁, hb₂]
      show v = _
      rw [hv, h₀ hb₁, h₁ hb₂]
      exact hpos
    · have hb₁ : b₁ = false := by
        rw [hg₁]
        split
        · exact decide_eq_false fun ht => hrow ⟨hge.mp (by omega), hlt.mp ht⟩
        · exact decide_eq_false fun ht => hrow ⟨hge.mp ht, hlt.mp (by omega)⟩
      rw [ite_eq_right (fun h => hrow h.2), hb₁]
      rfl
  · have hb₂ : b₂ = false := by
      rw [hg₂]
      split <;> exact decide_eq_false (by omega)
    rw [ite_eq_right (fun h => hcol h.1), hb₂, Bool.and_false]
    rfl

/-- **The index expression of a read under two guards of the neighbour at the distances `c₁` and `c₂` along the
two axes evaluates to the row-major position of that neighbour, or to `-1` outside** (`Rel.gridPos`): for a work
item of the launch, in a context whose parameters of the extents hold the extents and whose parameters at the
positions `p₁` and `p₂` hold the extents of the two axes. -/
theorem Expr.Lemmas.eval_of_gridShiftSlot (dims : List (Nat × Nat)) (c₁ : Int) (p₁ : Nat) (d₁ : Int) (c₂ : Int)
    (p₂ : Nat) (d₂ : Int) {Γ : List Ty} (e : Expr S Γ .int) (h : e.gridShiftSlot dims c₁ p₁ d₁ c₂ p₂ d₂ = true)
    (ctx : Ctx R S) (ρ : Env R Γ)
    (hd : DimOK dims ctx.params ctx.odims) (hi : ctx.gid < ctx.odims[0]?.getD 1 * ctx.odims[1]?.getD 1)
    (hp₁ : 0 ≤ c₁ → ∀ v : Var S.params .int, v.idx = p₁ →
      ctx.params.get v = ((ctx.odims[0]?.getD 1 : Nat) : Int) + d₁)
    (hp₂ : 0 ≤ c₂ → ∀ v : Var S.params .int, v.idx = p₂ →
      ctx.params.get v = ((ctx.odims[1]?.getD 1 : Nat) : Int) + d₂) :
    e.eval ctx ρ = Rel.gridPos (ctx.odims[0]?.getD 1) (ctx.odims[1]?.getD 1) c₁ c₂ ctx.gid := by
  unfold Expr.gridShiftSlot at h
  split at h
  · rename_i g₁ g₂ i z _
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hl⟩ := h
    split at hl
    · rename_i i₀ i₁ s hrm
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hl
      obtain ⟨⟨hn₁, hn₂⟩, hmem⟩ := hl
      obtain ⟨v, hv, hie⟩ := Expr.Lemmas.eval_of_rowMajor? i i₀ i₁ _ hrm ctx ρ
      have hs := hd.get hmem v hv
      rw [Nat.mul_one] at hs
      obtain ⟨hg₁, hi₀⟩ := Expr.Lemmas.eval_of_axisNbr? 0 g₁ i₀ _ _ _ hn₁ ctx ρ _ hp₁
      obtain ⟨hg₂, hi₁⟩ := Expr.Lemmas.eval_of_axisNbr? 1 g₂ i₁ _ _ _ hn₂ ctx ρ _ hp₂
      rw [Expr.Lemmas.axisIndex_two_zero] at hg₁ hi₀
      rw [Expr.Lemmas.axisIndex_two_one, Rel.Lemmas.natCast_tmod] at hg₂ hi₁
      exact Expr.Lemmas.grid_nbr ctx.gid _ _ c₁ c₂ hi (g₁.eval ctx ρ) (g₂.eval ctx ρ) (i₀.eval ctx ρ)
        (i₁.eval ctx ρ) (i.eval ctx ρ) hg₁ hg₂ hi₀ hi₁ (hie.trans (congrArg (i₁.eval ctx ρ + · * i₀.eval ctx ρ) hs))
    · cases hl
  · cases h

/-- The number of slots of an item in the pattern of a kind is not negative. -/
theorem ReadKind.Lemmas.fcount_nonneg {B : Sig} (nm m : IntExpr B) (κ : ReadKind) (c : Ctx R B)
    (ρ : Env R [.int]) : (0 : Int) ≤ (((κ.pat B nm m).fcount (Γ := [.int]) (.var .here)).eval c ρ : Int) := by
  induction κ with
  | app κ ρ' _ ih =>
    show (0 : Int) ≤ ((κ.pat B nm m).slots : Int)
      + (((ρ'.pat B nm m).fcount (Γ := [.int]) (.var .here)).eval c ρ : Int)
    exact Int.add_nonneg (Int.natCast_nonneg _) ih
  | _ => exact Int.natCast_nonneg _

/-- **The slot of a recognised read has the value of the load**: the slot is one of the pattern, and its value
at an item, from a buffer `x`, is the entry of `x` at the index expression, in every context of the program with
the position of the item whose parameters of the extents hold the extents, when `m` evaluates to the extent of
the second axis of the launch. -/
theorem ReadKind.Lemmas.slotVal_of_slot {B : Sig} (nm m : IntExpr B) (dims : List (Nat × Nat)) (κ : ReadKind)
    {Γ : List Ty} (i : Expr S Γ .int) (k : Nat) (hk : κ.slot dims i = some k) :
    k < (κ.pat B nm m).slots ∧ ∀ (c₀ : Ctx R S) (ρ : Env R Γ) (c : Ctx R B) (x : BufView R .real),
      c.gid = c₀.gid → DimOK dims c₀.params c₀.odims →
      (∀ ρ₁ ρ₂ : Env R [.int, .int], (m (Γ := [.int, .int])).eval c ρ₁ = (m (Γ := [.int, .int])).eval c ρ₂) →
      (∀ ρ₁ ρ₂ : Env R [.int, .int], (nm (Γ := [.int, .int])).eval c ρ₁ = (nm (Γ := [.int, .int])).eval c ρ₂) →
      (m (Γ := [.int, .int])).eval c ((c.gid : Int), (k : Int), ()) = ((c₀.odims[1]?.getD 1 : Nat) : Int) →
      κ.ItemsOK c₀.params ((nm (Γ := [.int, .int])).eval c ((c.gid : Int), (k : Int), ())) c₀.odims c₀.gid →
      (κ.pat B nm m).slotVal c x k = x.read (i.eval c₀ ρ) := by
  induction κ generalizing k with
  | app κ ρ' ihκ ihρ =>
    simp only [ReadKind.slot] at hk
    split at hk
    · rename_i k₁ hk₁
      obtain rfl := Option.some.inj hk
      obtain ⟨hlt, hval⟩ := ihκ k₁ hk₁
      refine ⟨Nat.lt_add_right _ hlt, fun c₀ ρ c x hgid hd hmc hnmc hm hit => ?_⟩
      exact (AccessPattern.Lemmas.slotVal_append_left _ _ c x k₁ hlt
        (ReadKind.Lemmas.fcount_nonneg nm m ρ' c _)).trans (hval c₀ ρ c x hgid hd hmc hnmc hm hit.1)
    · obtain ⟨k₂, hk₂, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨hlt, hval⟩ := ihρ k₂ hk₂
      have hs := ReadKind.Lemmas.slots_pat nm m κ
      refine ⟨by show κ.slots + k₂ < (κ.pat B nm m).slots + (ρ'.pat B nm m).slots; omega,
        fun c₀ ρ c x hgid hd hmc hnmc hm hit => ?_⟩
      show ((κ.pat B nm m).append (ρ'.pat B nm m)).slotVal c x (κ.slots + k₂) = _
      rw [← hs]
      refine (AccessPattern.Lemmas.slotVal_append_right _ _ c x k₂).trans
        (hval c₀ ρ c x hgid hd hmc hnmc ((hmc _ _).trans hm) ?_)
      rw [hnmc _ ((c.gid : Int), ((κ.slots + k₂ : Nat) : Int), ())]
      exact hit.2
  | scalar => cases hk
  | shift d p e =>
    simp only [ReadKind.slot] at hk
    split at hk
    · rename_i hs
      obtain rfl := Option.some.inj hk
      refine ⟨Nat.one_pos, fun c₀ ρ ctx x hgid _ _ _ _ hit => ?_⟩
      rw [Expr.Lemmas.eval_of_shiftSlot d p e i hs c₀ ρ _ hit]
      by_cases hd : 0 ≤ d
      · simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.shift1, AccessPattern.shiftBy, Expr.eval,
          Cmp.evalInt, Env.get, IBin.eval, hgid, ite_eq_left hd, decide_eq_true hd, Bool.cond_true]
        rfl
      · simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.shift1, AccessPattern.shiftBy, Expr.eval,
          Cmp.evalInt, Env.get, IBin.eval, hgid, ite_eq_right hd, decide_eq_false hd, Bool.cond_false]
        rfl
    · cases hk
  | shiftFst d p e =>
    simp only [ReadKind.slot] at hk
    split at hk
    · rename_i hs
      obtain rfl := Option.some.inj hk
      refine ⟨Nat.one_pos, fun c₀ ρ ctx x hgid hdim _ _ hm hit => ?_⟩
      obtain ⟨hnm, hlt, hp⟩ := hit
      rw [Expr.Lemmas.eval_of_fstShiftSlot dims d p e i hs c₀ ρ hdim hlt hp]
      rw [hgid] at hm hnm
      by_cases hd : 0 ≤ d
      · simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.shiftFst, AccessPattern.shiftBy, Expr.eval,
          Cmp.evalInt, Env.get, IBin.eval, hgid, ite_eq_left hd, decide_eq_true hd, Bool.cond_true, hm, hnm]
        rfl
      · simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.shiftFst, AccessPattern.shiftBy, Expr.eval,
          Cmp.evalInt, Env.get, IBin.eval, hgid, ite_eq_right hd, decide_eq_false hd, Bool.cond_false, hm]
        rfl
    · cases hk
  | shiftGrid d₁ p₁ e₁ d₂ p₂ e₂ =>
    simp only [ReadKind.slot] at hk
    split at hk
    · rename_i hs
      obtain rfl := Option.some.inj hk
      refine ⟨Nat.one_pos, fun c₀ ρ ctx x hgid hdim _ _ hm hit => ?_⟩
      obtain ⟨hnm, hlt, hp₁, hp₂⟩ := hit
      rw [Expr.Lemmas.eval_of_gridShiftSlot dims d₁ p₁ e₁ d₂ p₂ e₂ i hs c₀ ρ hdim hlt hp₁ hp₂]
      have hi : (Expr.var .here : Expr B [.int, .int] .int).eval ctx
          (((ctx.gid : Int), ((0 : Nat) : Int), ()) : Env R [.int, .int]) = (c₀.gid : Int) :=
        congrArg (fun n : Nat => (n : Int)) hgid
      exact congrArg x.read (AccessPattern.Lemmas.eval_shiftGrid_fwd d₁ d₂ m nm ctx _ (.var .here)
        (.var (.there .here)) c₀.gid _ _ hlt hi hm hnm)
    · cases hk
  | shiftSnd d p e =>
    simp only [ReadKind.slot] at hk
    split at hk
    · rename_i hs
      obtain rfl := Option.some.inj hk
      refine ⟨Nat.one_pos, fun c₀ ρ ctx x hgid hdim _ _ hm hit => ?_⟩
      rw [Expr.Lemmas.eval_of_sndShiftSlot dims d p e i hs c₀ ρ hdim hit]
      rw [hgid] at hm
      by_cases hd : 0 ≤ d
      · simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.shiftSnd, Expr.eval, Cmp.evalInt, Env.get,
          IBin.eval, hgid, ite_eq_left hd, hm]
        rfl
      · simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.shiftSnd, Expr.eval, Cmp.evalInt, Env.get,
          IBin.eval, hgid, ite_eq_right hd, hm]
        rfl
    · cases hk
  | fixed s =>
    obtain ⟨hks, hev⟩ := Expr.Lemmas.eval_of_fixedSlot (R := R) s i k hk
    refine ⟨hks, fun c₀ ρ c x _ _ _ _ _ _ => ?_⟩
    have hlt : decide ((k : Int) < (s : Int)) = true := by rw [decide_eq_true_eq]; omega
    simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.broadcastN, Expr.eval, Cmp.evalInt, Env.get,
      hlt, Bool.cond_true, hev c₀ ρ]
  | offset c =>
    simp only [ReadKind.slot] at hk
    split at hk
    · rename_i ho
      obtain rfl := Option.some.inj hk
      refine ⟨Nat.one_pos, fun c₀ ρ ctx x hgid _ _ _ _ _ => ?_⟩
      rw [Expr.Lemmas.eval_of_isOffset c i ho c₀ ρ]
      simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.offset, Expr.eval, Cmp.evalInt, Env.get,
        IBin.eval, hgid]
      rfl
    · cases hk
  | axisFst s =>
    obtain ⟨hks, hev⟩ := Expr.Lemmas.eval_of_axisSlot (R := R) 0 s i k hk
    refine ⟨hks, fun c₀ ρ c x hgid _ _ _ hm _ => ?_⟩
    have hlt : decide ((k : Int) < (s : Int)) = true := by rw [decide_eq_true_eq]; omega
    rw [hgid] at hm
    simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.axisFst, Expr.eval, Cmp.evalInt, Env.get,
      IBin.eval, hgid, hlt, Bool.cond_true, hm, hev c₀ ρ]
    congr 1
    rw [Expr.Lemmas.axisIndex_two_zero, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Int.mul_comm,
      Int.add_comm]
  | axisSnd s =>
    obtain ⟨hks, hev⟩ := Expr.Lemmas.eval_of_axisSlot (R := R) 1 s i k hk
    refine ⟨hks, fun c₀ ρ c x hgid _ _ _ hm _ => ?_⟩
    have hlt : decide ((k : Int) < (s : Int)) = true := by rw [decide_eq_true_eq]; omega
    rw [hgid] at hm
    simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.axisSnd, Expr.eval, Cmp.evalInt, Env.get,
      IBin.eval, hgid, hlt, Bool.cond_true, hm, hev c₀ ρ]
    congr 1
    rw [Expr.Lemmas.axisIndex_two_one, Int.mul_comm, Int.add_comm]
  | own =>
    simp only [ReadKind.slot, Expr.ownSlot] at hk
    split at hk
    · rename_i hg
      obtain rfl := Option.some.inj hk
      refine ⟨Nat.one_pos, fun c₀ ρ c x hgid hd _ _ _ _ => ?_⟩
      rw [Expr.Lemmas.eval_of_isGid dims i hg c₀ ρ hd]
      simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.identity, Expr.eval, Cmp.evalInt, Env.get, hgid]
      rfl
    · cases hk
  | block s =>
    simp only [ReadKind.slot, Expr.blockSlot, Option.bind_eq_some_iff] at hk
    obtain ⟨c, hb, hk⟩ := hk
    split at hk
    · rename_i hc
      obtain ⟨hc0, hcs⟩ := hc
      obtain rfl := Option.some.inj hk
      refine ⟨by show c.toNat < s; omega, fun c₀ ρ cb x hgid hd _ _ _ _ => ?_⟩
      have hlt : decide (((c.toNat : Nat) : Int) < (s : Int)) = true := by
        rw [decide_eq_true_eq]; omega
      simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.block, Expr.eval, Cmp.evalInt, Env.get,
        IBin.eval, hgid, hlt, Bool.cond_true, Expr.Lemmas.eval_of_blockBase dims s i c hb c₀ ρ hd]
      congr 1
      rw [Int.toNat_of_nonneg hc0, Int.mul_comm, Int.add_comm]
    · cases hk

/-- **The slot of a scalar is its value**: the entry `0` of the buffer with one entry that holds it. -/
theorem ReadKind.Lemmas.slotVal_scalar {B : Sig} (nm m : IntExpr B) (c : Ctx R B) (x : BufView R .real) :
    (ReadKind.scalar.pat B nm m).slotVal c x 0 = x.read 0 := by
  simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.broadcast, Expr.eval, Cmp.evalInt]
  rfl

end Kinds

/-! ### A component of a slot array -/

/-- **The component `k` of the slot array number `a`, as an expression** over a signature whose parameters hold
the slot arrays of the list `ps` (at `emb`); none beyond the arrays and beyond the components of the array. -/
def slotRef {α : Type 2} (sl : α → Nat) {params bufs' : List Ty} {Γ : List Ty} :
    (ps : List α) → (emb : {τ : Ty} → Var (ps.map fun p => Ty.vec (sl p)) τ → Var params τ) → (a k : Nat) →
      Option (Expr { params := params, bufs := bufs' } Γ .real)
  | [], _, _, _ => none
  | p :: _, emb, 0, k => if k < sl p then some (.comp (.param (emb .here)) (.litInt (k : Int))) else none
  | _ :: ps, emb, a + 1, k => slotRef sl ps (fun v => emb (.there v)) a k

section SlotRef

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The expression of a component of a slot array computes the component** of the array of all the slots, in a
context whose parameters at `emb` are the slices of that array (`sliceEnv`). -/
theorem Lemmas.eval_slotRef {α : Type 2} (sl : α → Nat) {params bufs' : List Ty} {Γ : List Ty}
    (c' : Ctx R { params := params, bufs := bufs' }) (ρ : Env R Γ) {n : Nat} (V : SmallTensor R h(n)) :
    ∀ (ps : List α) (emb : {τ : Ty} → Var (ps.map fun p => Ty.vec (sl p)) τ → Var params τ) (off : Nat),
      (∀ {τ : Ty} (v : Var (ps.map fun p => Ty.vec (sl p)) τ),
        c'.params.get (emb v) = (sliceEnv sl V ps off).get v) →
      ∀ (a k : Nat) (r : Expr { params := params, bufs := bufs' } Γ .real), slotRef sl ps emb a k = some r →
        ∃ p, ps[a]? = some p ∧ k < sl p ∧
          r.eval c' ρ = vcomp V ((off + ((ps.take a).map sl).sum + k : Nat) : Int)
  | [], _, _, _, _, _, _, h => by cases h
  | p :: ps, emb, off, hemb, 0, k, r, h => by
    simp only [slotRef] at h
    split at h
    · rename_i hk
      obtain rfl := Option.some.inj h
      refine ⟨p, rfl, hk, ?_⟩
      simp only [Expr.eval, hemb .here, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      exact NumLean.KernelLang.Lemmas.vcomp_ofFlat (s := h(sl p))
        (fun j => vcomp V ((off + j.val : Nat) : Int)) ⟨k, by simpa using hk⟩
    · cases h
  | p :: ps, emb, off, hemb, a + 1, k, r, h => by
    obtain ⟨q, hq, hk, e⟩ := Lemmas.eval_slotRef sl c' ρ V ps (fun v => emb (.there v)) (off + sl p)
      (fun v => hemb (.there v)) a k r h
    refine ⟨q, hq, hk, e.trans ?_⟩
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    congr 2
    omega

omit [ROps R] [SmallTensorOps R Rt] in
/-- A component of a slot array that exists has its expression. -/
theorem Lemmas.slotRef_isSome {α : Type 2} (sl : α → Nat) {params bufs' : List Ty} {Γ : List Ty} :
    ∀ (ps : List α) (emb : {τ : Ty} → Var (ps.map fun p => Ty.vec (sl p)) τ → Var params τ) (a k : Nat) (p : α),
      ps[a]? = some p → k < sl p →
        ∃ r : Expr { params := params, bufs := bufs' } Γ .real, slotRef sl ps emb a k = some r
  | [], _, _, _, _, h, _ => by cases h
  | q :: ps, emb, 0, k, p, h, hk => by
    obtain rfl : q = p := by simpa using h
    exact ⟨_, show slotRef sl (q :: ps) emb 0 k = some _ by simp only [slotRef, ite_eq_left hk]; rfl⟩
  | q :: ps, emb, a + 1, k, p, h, hk =>
    Lemmas.slotRef_isSome sl ps (fun v => emb (.there v)) a k p (by simpa using h) hk

end SlotRef

/-! ### The pattern kernel of a per-element kernel -/

/-- The patterns of the inputs with the kinds `kinds`, over the parameters of the kernel behind the number of
items of the launch and the extent of its second axis. -/
abbrev sitePats (params P : List Ty) (kinds : List ReadKind) :
    List (AccessPattern { params := .int :: .int :: params, bufs := P }) :=
  kinds.map (ReadKind.pat _ (fun {_} => .param .here) (fun {_} => .param (.there .here)))

/-- The signature of the local function of the pattern kernel of a site: the slot arrays, the number of items,
the extent of the second axis, the parameters of the kernel; the kept buffers. -/
abbrev siteSig (params P : List Ty) (kinds : List ReadKind) : Sig :=
  { params := ((sitePats params P kinds).map fun p => Ty.vec p.slots) ++ (.int :: .int :: params), bufs := P }

/-- The expression of a parameter with a role: the parameter, or the slot of the input. -/
def siteParam {params P : List Ty} (kinds : List ReadKind) {Γ : List Ty} :
    {τ : Ty} → Var params τ → ParamRole τ → Expr (siteSig params P kinds) Γ τ
  | _, v, .keep => .param (Var.inr _ (.there (.there v)))
  | _, _, .input a => (slotRef AccessPattern.slots (sitePats params P kinds) Var.inl a 0).getD (.litNat 0)

/-- The check of a parameter with a role: an input is one of the scalar kind. -/
def siteParamOk (kinds : List ReadKind) : {τ : Ty} → ParamRole τ → Bool
  | _, .keep => true
  | _, .input a => kinds[a]? == some .scalar

/-- **The traversal of a per-element kernel** whose inputs are read as `kinds` say: a parameter is behind the
slot arrays, a parameter that is an input is the one slot of its array, and the read of the slot `s` of an
input is the component `s` of its slot array. -/
def siteAbs (k : ElemKernel .real) (P : List Ty) (kinds : List ReadKind) (dims : List (Nat × Nat))
    (role : {τ : Ty} → Var k.sig.bufs τ → BufRole P τ) (prole : {τ : Ty} → Var k.sig.params τ → ParamRole τ) :
    ReadAbs k.sig (siteSig k.sig.params P kinds) where
  param v := siteParam kinds v (prole v)
  paramOk v := siteParamOk kinds (prole v)
  role := role
  read a _ i :=
    ((kinds[a]?).bind fun κ => κ.slot dims i).bind fun s =>
      slotRef AccessPattern.slots (sitePats k.sig.params P kinds) Var.inl a s

/-- **The pattern kernel of a per-element kernel of reals**: the buffers `P` are kept (`role` says where each
buffer of `k` goes, `prole` which parameters are inputs), the inputs are read through the patterns of `kinds`,
and the local function is the body of `k` with its reads of the inputs replaced by the components of the slot
arrays. Its first parameter is the number of items of the launch, its second the extent of the second axis of
the launch (`1` with one axis). -/
def PatternKernel.ofSite (k : ElemKernel .real) (P : List Ty) (kinds : List ReadKind) (dims : List (Nat × Nat))
    (role : {τ : Ty} → Var k.sig.bufs τ → BufRole P τ) (prole : {τ : Ty} → Var k.sig.params τ → ParamRole τ) :
    PatternKernel :=
  .ofReal (.int :: .int :: k.sig.params) P (sitePats k.sig.params P kinds)
    (k.body.abs (siteAbs k P kinds dims role prole))

section OfSite

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The buffer `v` of the kernel is where its role says**, among the kept buffers `BP` and the inputs `X`. -/
def BufRole.Holds {P : List Ty} {α : Type 2} (ps : List α) : {τ : Ty} → BufRole P τ → BufView R τ → Bufs R P →
    Bufs R (ps.map fun _ => Ty.real) → Prop
  | _, .keep b', v, BP, _ => BP.get b' = v
  | _, .input a, v, _, X => ∃ x, (xVarsOf ps)[a]? = some x ∧ X.get x = v

/-- **The parameter of the kernel with the value `v` is where its role says**: a kept one is the parameter `v'`
of the pattern kernel, an input is the entry of the buffer with one entry (and the parameter of the pattern
kernel at its place is not read). -/
def ParamRole.Holds {α : Type 2} (ps : List α) : {τ : Ty} → ParamRole τ → τ.denote R → τ.denote R →
    Bufs R (ps.map fun _ => Ty.real) → Prop
  | _, .keep, v, v', _ => v' = v
  | _, .input a, v, _, X => ∃ x, (xVarsOf ps)[a]? = some x ∧ (X.get x).read 0 = v

variable (k : ElemKernel .real) (P : List Ty) (kinds : List ReadKind) (dims : List (Nat × Nat))
  (role : {τ : Ty} → Var k.sig.bufs τ → BufRole P τ) (prole : {τ : Ty} → Var k.sig.params τ → ParamRole τ)

namespace PatternKernel.Lemmas

omit [ROps R] [SmallTensorOps R Rt] in
/-- The slots before those of the input `a`. -/
theorem off_eq_sum (K : PatternKernel) (a : Nat) :
    K.off a = ((K.pats.take a).map AccessPattern.slots).sum := by
  have h : ∀ {α : Type 2} {β : Type} (f : α → Nat) (l : List α) (l' : List β) (a : Nat), l.length = l'.length →
      (((l.zip l').take a).map fun p => f p.1).sum = ((l.take a).map f).sum := by
    intro α β f l
    induction l with
    | nil => intro l' a _; simp
    | cons x l ih =>
      intro l' a hl
      cases l' with
      | nil => cases hl
      | cons y l' =>
        cases a with
        | zero => rfl
        | succ a =>
          simp only [List.zip_cons_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
          rw [ih l' a (by simpa using hl)]
  have hl : ∀ {α : Type 2} (ps : List α), ps.length = (xVarsOf ps).length := by
    intro α ps
    induction ps with
    | nil => rfl
    | cons _ ps ih => simp [xVarsOf, ih]
  exact h AccessPattern.slots K.pats (xVarsOf K.pats) a (hl K.pats)

/-- **The contexts of the kernel and of the local function of its pattern kernel agree along the traversal**:
at the slot values of the item, when the buffers of the kernel are where their roles say. -/
theorem ofSite_sound (m m₁ : Int) (params params' : Env R k.sig.params) (B₀ : Bufs R k.sig.bufs) (BP : Bufs R P)
    (X : Bufs R (ofSite k P kinds dims role prole).xTys)
    (hrole : ∀ {τ : Ty} (b : Var k.sig.bufs τ), (role b).Holds (sitePats k.sig.params P kinds) (B₀.get b) BP X)
    (hprole : ∀ {τ : Ty} (v : Var k.sig.params τ),
      (prole v).Holds (sitePats k.sig.params P kinds) (params.get v) (params'.get v) X)
    (i : Nat) (od : List Nat) (hdim : DimOK dims params od) (hm₁ : m₁ = ((od[1]?.getD 1 : Nat) : Int))
    (hitems : ItemsOK kinds params m od i) :
    (siteAbs k P kinds dims role prole).Sound (R := R) { params := params, bufs := B₀, gid := i, odims := od }
      ((ofSite k P kinds dims role prole).lctx ((ofSite k P kinds dims role prole).bctx (m, m₁, params') BP i od)
        ((ofSite k P kinds dims role prole).slotVals ((ofSite k P kinds dims role prole).bctx (m, m₁, params') BP i od) X)) where
  param v hv Γ ρ := by
    have h := hprole v
    simp only [siteAbs] at hv ⊢
    generalize prole v = r at h hv
    cases r with
    | keep => exact (Env.Lemmas.get_append_inr _ (.there (.there v)) _ _).trans h
    | input a =>
      obtain ⟨x, hx, hX⟩ := h
      have hκ : kinds[a]? = some .scalar := by simpa [siteParamOk] using hv
      have hp : (sitePats k.sig.params P kinds)[a]? =
          some (ReadKind.scalar.pat _ (fun {_} => .param .here) (fun {_} => .param (.there .here))) := by
        simp only [sitePats, List.getElem?_map, hκ, Option.map_some]
      obtain ⟨r, hr⟩ := NumLean.KernelLang.Lemmas.slotRef_isSome (bufs' := P) (Γ := Γ) AccessPattern.slots
        (sitePats k.sig.params P kinds) Var.inl a 0 _ hp Nat.one_pos
      obtain ⟨p, hp', hcp, hev⟩ := NumLean.KernelLang.Lemmas.eval_slotRef AccessPattern.slots
        ((ofSite k P kinds dims role prole).lctx ((ofSite k P kinds dims role prole).bctx (m, m₁, params') BP i od)
          ((ofSite k P kinds dims role prole).slotVals ((ofSite k P kinds dims role prole).bctx (m, m₁, params') BP i od) X)) ρ
        ((ofSite k P kinds dims role prole).slotVals ((ofSite k P kinds dims role prole).bctx (m, m₁, params') BP i od) X)
        (sitePats k.sig.params P kinds) Var.inl 0 (fun v => Env.Lemmas.get_append_inl v _ _) a 0 r hr
      have hpκ : p = ReadKind.scalar.pat _ (fun {_} => .param .here) (fun {_} => .param (.there .here)) :=
        Option.some.inj (hp'.symm.trans hp)
      have hin : (ofSite k P kinds dims role prole).inputs[a]? = some (p, x) := by
        show ((sitePats k.sig.params P kinds).zip (xVarsOf (sitePats k.sig.params P kinds)))[a]? = _
        rw [List.getElem?_zip_eq_some]
        exact ⟨hp', hx⟩
      have hoff : 0 + ((sitePats k.sig.params P kinds).take a |>.map AccessPattern.slots).sum + 0
          = (ofSite k P kinds dims role prole).off a + 0 := by
        rw [Nat.zero_add]
        exact congrArg (· + 0) (off_eq_sum (ofSite k P kinds dims role prole) a).symm
      subst hpκ
      refine Eq.trans (congrArg (fun o : Option (Expr (siteSig k.sig.params P kinds) Γ .real) =>
        (o.getD (.litNat 0)).eval _ ρ) hr) ?_
      refine hev.trans ?_
      refine (congrArg (fun n : Nat => vcomp ((ofSite k P kinds dims role prole).slotVals
        ((ofSite k P kinds dims role prole).bctx (m, m₁, params') BP i od) X) (n : Int)) hoff).trans ?_
      refine (NumLean.KernelLang.Lemmas.vcomp_natCast _ _
        (off_add_lt (ofSite k P kinds dims role prole) hin hcp)).trans ?_
      refine (slotVals_block (ofSite k P kinds dims role prole) _ X hin hcp).trans ?_
      exact (ReadKind.Lemmas.slotVal_scalar _ _ _ _).trans hX
  keep b b' hb := by
    have h := hrole b
    rw [show role b = .keep b' from hb] at h
    exact h
  gid := rfl
  odims := rfl
  read b a hb Γ e r ρ hr := by
    have h := hrole b
    rw [show role b = .input a from hb] at h
    obtain ⟨x, hx, hX⟩ := h
    replace hr : ((kinds[a]?).bind fun κ => κ.slot dims e).bind (fun s =>
        slotRef AccessPattern.slots (sitePats k.sig.params P kinds) Var.inl a s) = some r := hr
    simp only [Option.bind_eq_some_iff] at hr
    obtain ⟨c, ⟨κ, hκ, hc⟩, hr⟩ := hr
    obtain ⟨p, hp, hcp, hev⟩ := NumLean.KernelLang.Lemmas.eval_slotRef AccessPattern.slots
      ((ofSite k P kinds dims role prole).lctx ((ofSite k P kinds dims role prole).bctx (m, m₁, params') BP i od)
        ((ofSite k P kinds dims role prole).slotVals ((ofSite k P kinds dims role prole).bctx (m, m₁, params') BP i od) X)) ρ
      ((ofSite k P kinds dims role prole).slotVals ((ofSite k P kinds dims role prole).bctx (m, m₁, params') BP i od) X)
      (sitePats k.sig.params P kinds) Var.inl 0 (fun v => Env.Lemmas.get_append_inl v _ _) a c r hr
    have hpκ : p = κ.pat _ (fun {_} => .param .here) (fun {_} => .param (.there .here)) := by
      simp only [sitePats, List.getElem?_map, hκ, Option.map_some, Option.some.injEq] at hp
      exact hp.symm
    have hin : (ofSite k P kinds dims role prole).inputs[a]? = some (p, x) := by
      show ((sitePats k.sig.params P kinds).zip (xVarsOf (sitePats k.sig.params P kinds)))[a]? = _
      rw [List.getElem?_zip_eq_some]
      exact ⟨hp, hx⟩
    obtain ⟨_, hval⟩ := ReadKind.Lemmas.slotVal_of_slot (R := R) (B := (ofSite k P kinds dims role prole).base)
      (fun {_} => .param .here) (fun {_} => .param (.there .here)) dims κ e c hc
    have hoff : 0 + ((sitePats k.sig.params P kinds).take a |>.map AccessPattern.slots).sum + c
        = (ofSite k P kinds dims role prole).off a + c := by
      rw [Nat.zero_add]
      exact congrArg (· + c) (off_eq_sum (ofSite k P kinds dims role prole) a).symm
    subst hpκ
    refine hev.trans ?_
    refine (congrArg (fun n : Nat => vcomp ((ofSite k P kinds dims role prole).slotVals
      ((ofSite k P kinds dims role prole).bctx (m, m₁, params') BP i od) X) (n : Int)) hoff).trans ?_
    refine (NumLean.KernelLang.Lemmas.vcomp_natCast _ _ (off_add_lt (ofSite k P kinds dims role prole) hin hcp)).trans ?_
    refine (slotVals_block (ofSite k P kinds dims role prole) _ X hin hcp).trans ?_
    refine Eq.trans (hval { params := params, bufs := B₀, gid := i, odims := od } ρ _ _ rfl hdim (fun _ _ => rfl)
        (fun _ _ => rfl) ?_ (hitems.get hκ))
      (congrArg (fun v : BufView R .real => v.read (e.eval _ ρ)) hX)
    exact hm₁

/-- **What an item of the pattern kernel computes is the element of the kernel**: the local function at the slot
values of the item `i` returns the element `i` of `k`. -/
theorem ofSite_localVal (hok : k.body.absOk (siteAbs k P kinds dims role prole) = true) (m m₁ : Int)
    (params params' : Env R k.sig.params) (B₀ : Bufs R k.sig.bufs) (BP : Bufs R P)
    (X : Bufs R (ofSite k P kinds dims role prole).xTys)
    (hrole : ∀ {τ : Ty} (b : Var k.sig.bufs τ), (role b).Holds (sitePats k.sig.params P kinds) (B₀.get b) BP X)
    (hprole : ∀ {τ : Ty} (v : Var k.sig.params τ),
      (prole v).Holds (sitePats k.sig.params P kinds) (params.get v) (params'.get v) X)
    (i : Nat) (od : List Nat) (hdim : DimOK dims params od) (hm₁ : m₁ = ((od[1]?.getD 1 : Nat) : Int))
    (hitems : ItemsOK kinds params m od i) :
    (ofSite k P kinds dims role prole).localVal ((ofSite k P kinds dims role prole).bctx (m, m₁, params') BP i od)
        ((ofSite k P kinds dims role prole).slotVals ((ofSite k P kinds dims role prole).bctx (m, m₁, params') BP i od) X)
      = SmallTensor.ofFlat fun _ => k.evalAt params B₀ i od := by
  unfold PatternKernel.localVal
  refine (Body.Lemmas.eval_mapRet (τ := .real) (τ' := .vec 1) (fun {_} e => Expr.vofFn fun _ => e)
    (fun v : R => (SmallTensor.ofFlat fun _ => v : SmallTensor R h(1))) _ (fun _ _ => rfl)
    (k.body.abs (siteAbs k P kinds dims role prole)) ()).trans ?_
  rw [Body.Lemmas.eval_abs
    (ofSite_sound k P kinds dims role prole m m₁ params params' B₀ BP X hrole hprole i od hdim hm₁ hitems) k.body hok ()]
  rfl

end PatternKernel.Lemmas

end OfSite

section Run

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The forward launch of the pattern kernel of a per-element kernel is the launch of the kernel**, over the
same index type: for a kernel that passes the check of the traversal, with its buffers where their roles say. -/
theorem PatternKernel.Lemmas.ofSite_run (k : ElemKernel .real) (P : List Ty) (kinds : List ReadKind)
    (dims : List (Nat × Nat)) (role : {τ : Ty} → Var k.sig.bufs τ → BufRole P τ)
    (prole : {τ : Ty} → Var k.sig.params τ → ParamRole τ)
    (hok : k.body.absOk (siteAbs k P kinds dims role prole) = true) (m m₁ : Int)
    (params params' : Env R k.sig.params) (ins : Ins R k.sig.bufs) (insP : Ins R P)
    (xs : Ins R (ofSite k P kinds dims role prole).xTys)
    (hrole : ∀ {τ : Ty} (b : Var k.sig.bufs τ), (role b).Holds (sitePats k.sig.params P kinds)
      ((Ins.views k.sig.bufs ins).get b) (Ins.views P insP) (Ins.views (ofSite k P kinds dims role prole).xTys xs))
    (hprole : ∀ {τ : Ty} (v : Var k.sig.params τ), (prole v).Holds (sitePats k.sig.params P kinds) (params.get v)
      (params'.get v) (Ins.views (ofSite k P kinds dims role prole).xTys xs))
    (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh]
    (hdim : DimOK dims params sh.toList) (hm₁ : m₁ = ((sh.toList[1]?.getD 1 : Nat) : Int))
    (hitems : ∀ i : Nat, i < nJ → ItemsOK kinds params m sh.toList i) :
    (ofSite k P kinds dims role prole).run (m, m₁, params') insP xs J J (Nat.mul_one nJ)
      = (k.launch params ins sh.toList nJ).reindex (J := J) rfl := by
  rw [← ElemKernel.Lemmas.run_eq_launch]
  apply Tensor.Lemmas.ext
  intro o
  refine (getElem_run (ofSite k P kinds dims role prole) (m, m₁, params') insP xs J J (Nat.mul_one nJ) o).trans ?_
  refine Eq.trans ?_ (ElemKernel.Lemmas.getElem_run k params ins J o).symm
  refine (congrArg (fun v => Ty.scalar (.vec 1) v ((IndexType.toFin o).val % 1))
    (ofSite_localVal k P kinds dims role prole hok m m₁ params params' (Ins.views k.sig.bufs ins) (Ins.views P insP) _
      hrole hprole ((IndexType.toFin o).val / 1) sh.toList hdim hm₁
      (hitems _ (by rw [Nat.div_one]; exact (IndexType.toFin o).isLt)))).trans ?_
  simp only [Nat.mod_one, Nat.div_one, Ty.scalar]
  rw [dite_eq_left (by decide)]
  exact SmallTensor.Lemmas.getFlat_ofFlat _ _

omit [KernelOps R] in
/-- **The buffer of a scalar input holds the scalar**: the entry `0` of the tensor with one entry `a`. -/
theorem AnyBuf.Lemmas.read_scalar (a : R) :
    (AnyBuf.ofTensor (Tensor.replicate a : Tensor R (Fin 1))).view.read 0 = a :=
  (AnyBuf.Lemmas.read_ofTensor_toFin (Tensor.replicate a : Tensor R (Fin 1)) (0 : Fin 1)).trans
    (Tensor.Lemmas.getElem_replicate _ _)

end Run

end NumLean.KernelLang
