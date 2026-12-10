/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternBroadcast
public import NumLeanADKernel.Rev.PatternAxis
public import NumLeanADKernel.Rev.PatternOffset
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
  entries than there are items; `Rev/PatternOffset.lean`). A real parameter that is
  differentiated is an input of the kind `scalar`: a tensor with one entry that every item reads (the broadcast
  pattern, `Rev/PatternBroadcast.lean`). A buffer that is read in several of these ways is one input for each
  (`BufRole.input a cnt`).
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

/-- **What a buffer of a kernel becomes**: a buffer of the new signature, or the differentiated inputs number
`a`, …, `a + cnt - 1` (a buffer of reals): one input for every kind of its reads, so a tensor that the kernel
reads in two ways (`x[i]` and `x[j]` of the item `(i, j)`) is two inputs. In the universe of the programs, so
that the roles of the buffers of a signature are written with `Var.cons`. -/
inductive BufRole (bufs' : List Ty) : Ty → Type 2 where
  | keep {τ : Ty} (b : Var bufs' τ) : BufRole bufs' τ
  | input (a cnt : Nat) : BufRole bufs' .real

/-- **Where a parameter of a program goes**: it stays a parameter, or it is the differentiated input number `a`
(a real scalar, which every item reads). -/
inductive ParamRole : Ty → Type 2 where
  | keep {τ : Ty} : ParamRole τ
  | input (a : Nat) : ParamRole .real

/-- **How the reads of a program over `S` are written over `S'`**: a parameter `v` is the expression `param v`
(where `paramOk v` holds), the kept buffers are renamed, and a load of the buffer of the inputs `a`, …,
`a + cnt - 1` at the index expression `i` is the expression `read a cnt i` (none: the read is not recognised). -/
structure ReadAbs (S S' : Sig) where
  param : {τ : Ty} → Var S.params τ → {Γ : List Ty} → Expr S' Γ τ
  paramOk : {τ : Ty} → Var S.params τ → Bool
  role : {τ : Ty} → Var S.bufs τ → BufRole S'.bufs τ
  read : (a cnt : Nat) → {Γ : List Ty} → Expr S Γ .int → Option (Expr S' Γ .real)

variable {S S' : Sig}

/-- The load of the buffer with the role `r` at the index `i` (`i'`: `i` after the traversal). -/
def ReadAbs.load (A : ReadAbs S S') {Γ : List Ty} (i : Expr S Γ .int) (i' : Expr S' Γ .int) :
    {τ : Ty} → BufRole S'.bufs τ → Expr S' Γ τ
  | _, .keep b' => .load b' i'
  | _, .input a cnt => (A.read a cnt i).getD (.litNat 0)

/-- **The expression with its reads written over `S'`.** Where the check `Expr.absOk` fails the result is
arbitrary. -/
def Expr.abs (A : ReadAbs S S') {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Expr S' Γ τ
  | _, .var v => .var v
  | _, .param v => A.param v
  | _, .gid => .gid
  | _, .len b => match A.role b with
    | .keep b' => .len b'
    | .input _ _ => .litInt 0
  | _, .dim b k => match A.role b with
    | .keep b' => .dim b' k
    | .input _ _ => .litInt 0
  | _, .odim k => .odim k
  | _, .loadv b n i => match A.role b with
    | .keep b' => .loadv b' n (i.abs A)
    | .input _ _ => .vconst (.litNat 0)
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
  | _, .input _ _ => false

/-- The check of a load: the index passes when the buffer is kept, and the read of an input is recognised. -/
def ReadAbs.loadOk (A : ReadAbs S S') {Γ : List Ty} (i : Expr S Γ .int) (iOk : Bool) :
    {τ : Ty} → BufRole S'.bufs τ → Bool
  | _, .keep _ => iOk
  | _, .input a cnt => (A.read a cnt i).isSome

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
  read : ∀ (b : Var S.bufs .real) (a cnt : Nat), A.role b = .input a cnt → ∀ {Γ : List Ty} (i : Expr S Γ .int)
    (r : Expr S' Γ .real) (ρ : Env R Γ), A.read a cnt i = some r → r.eval c' ρ = (c.bufs.get b).read (i.eval c ρ)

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
    | input a cnt => cases he
  | dim b k =>
    simp only [Expr.absOk] at he
    simp only [Expr.abs]
    generalize hr : A.role b = r at he
    cases r with
    | keep b' => simp only [Expr.eval, h.keep b b' hr]
    | input a cnt => cases he
  | loadv b n i ih =>
    simp only [Expr.absOk, Bool.and_eq_true] at he
    simp only [Expr.abs]
    generalize hr : A.role b = r at he
    cases r with
    | keep b' => simp only [Expr.eval, h.keep b b' hr, ih he.2]
    | input a cnt => cases he.1
  | load b i ih =>
    simp only [Expr.absOk] at he
    simp only [Expr.abs]
    generalize hr : A.role b = r at he
    cases r with
    | keep b' =>
      simp only [ReadAbs.loadOk] at he
      simp only [ReadAbs.load, Expr.eval, h.keep b b' hr, ih he]
    | input a cnt =>
      simp only [ReadAbs.loadOk, Option.isSome_iff_exists] at he
      obtain ⟨r, hr'⟩ := he
      simp only [ReadAbs.load, hr', Option.getD_some, Expr.eval]
      exact h.read b a cnt hr i r ρ hr'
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
  stencil under a guard. `p` is the position of the parameter of the kernel that holds the number of items (the
  bound of the guard of a neighbour after the item). -/
  | shift (c : Int) (p : Nat)
  deriving DecidableEq, Repr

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
  | .shift c _ => .shift1 B c nm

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

/-- **The index expression of a read under a guard, at the distance `c` from the work item** (the forms that
`Expr.guardIdx` gives the neighbours of a stencil): after the item, `select (gid + c < n) (gid + c) (-1)` with `n`
the parameter at the position `p`; before it, `select (a < gid) (max (gid - d) 0) (-1)` with `d = a + 1 = -c`
(`i - d` of a natural number `i` is `max (i - d) 0`, and under the guard it is `i - d`). -/
def Expr.shiftSlot (c : Int) (p : Nat) {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Bool
  | _, .select (.icmp .lt e (.param v)) e' (.litInt z) =>
    decide (0 ≤ c) && e.offset? == some c && e'.offset? == some c && v.idx == p && z == -1
  | _, .select (.icmp .lt (.litInt a) .gid) (.ibin .max (.ibin .sub .gid (.litInt d)) (.litInt z₀)) (.litInt z) =>
    d == a + 1 && decide (0 ≤ a) && c == -d && z₀ == 0 && z == -1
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
  | .shift c p => if e.shiftSlot c p then some 0 else none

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

/-- **The parameter of the number of items holds it**: for the reads of a kind whose index expressions are
bounded by that parameter (`ReadKind.shift` at a distance after the item), every parameter of integers at its
position is `m`. -/
def ReadKind.ItemsOK {ps : List Ty} (params : Env R ps) (m : Int) : ReadKind → Prop
  | .shift c p => 0 ≤ c → ∀ v : Var ps .int, v.idx = p → params.get v = m
  | _ => True

/-- The parameters of the number of items hold it, for every kind of a list. -/
def ItemsOK {ps : List Ty} : List ReadKind → Env R ps → Int → Prop
  | [], _, _ => True
  | κ :: kinds, params, m => κ.ItemsOK params m ∧ ItemsOK kinds params m

omit [ROps R] in
/-- The parameter of the number of items holds it, for a kind of the list. -/
theorem ItemsOK.get {ps : List Ty} {params : Env R ps} {m : Int} :
    ∀ {kinds : List ReadKind}, ItemsOK kinds params m → ∀ {a : Nat} {κ : ReadKind}, kinds[a]? = some κ →
      κ.ItemsOK params m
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

/-- **The index expression of a read under a guard at the distance `c` evaluates to the index at the distance,
or to `-1` outside the bound that the sign of `c` leaves open**, in a context whose parameter at the position
`p` holds `m`. -/
theorem Expr.Lemmas.eval_of_shiftSlot (c : Int) (p : Nat) {Γ : List Ty} (e : Expr S Γ .int)
    (h : e.shiftSlot c p = true) (ctx : Ctx R S) (ρ : Env R Γ) (m : Int)
    (hp : 0 ≤ c → ∀ v : Var S.params .int, v.idx = p → ctx.params.get v = m) :
    e.eval ctx ρ =
      if 0 ≤ c then (bif decide ((ctx.gid : Int) + c < m) then (ctx.gid : Int) + c else -1)
      else (bif decide ((0 : Int) ≤ (ctx.gid : Int) + c) then (ctx.gid : Int) + c else -1) := by
  unfold Expr.shiftSlot at h
  split at h
  · rename_i e₁ v e₂ z _
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hc, h₁⟩, h₂⟩, hv⟩, rfl⟩ := h
    have e1 := Expr.Lemmas.eval_of_offset? e₁ ctx ρ c h₁ rfl
    have e2 := Expr.Lemmas.eval_of_offset? e₂ ctx ρ c h₂ rfl
    simp only at e1 e2
    simp only [Expr.eval, Cmp.evalInt, e1, e2, hp hc v hv, ite_eq_left hc]
  · rename_i a d z₀ z _
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, ha⟩, rfl⟩, rfl⟩, rfl⟩ := h
    have hc : ¬ (0 : Int) ≤ -(a + 1) := by omega
    simp only [Expr.eval, Cmp.evalInt, IBin.eval, ite_eq_right hc]
    by_cases hg : a < (ctx.gid : Int)
    · have h₂ : (0 : Int) ≤ (ctx.gid : Int) + -(a + 1) := by omega
      have h₃ : ¬ ((ctx.gid : Int) - (a + 1) < 0) := by omega
      simp only [hg, h₂, h₃, decide_true, Bool.cond_true, ite_false]
      exact Int.sub_eq_add_neg
    · have h₂ : ¬ (0 : Int) ≤ (ctx.gid : Int) + -(a + 1) := by omega
      simp only [hg, h₂, decide_false, Bool.cond_false]
  · cases h

/-- **The slot of a recognised read has the value of the load**: the slot is one of the pattern, and its value
at an item, from a buffer `x`, is the entry of `x` at the index expression, in every context of the program with
the position of the item whose parameters of the extents hold the extents, when `m` evaluates to the extent of
the second axis of the launch. -/
theorem ReadKind.Lemmas.slotVal_of_slot {B : Sig} (nm m : IntExpr B) (dims : List (Nat × Nat)) (κ : ReadKind)
    {Γ : List Ty} (i : Expr S Γ .int) (k : Nat) (hk : κ.slot dims i = some k) :
    k < (κ.pat B nm m).slots ∧ ∀ (c₀ : Ctx R S) (ρ : Env R Γ) (c : Ctx R B) (x : BufView R .real),
      c.gid = c₀.gid → DimOK dims c₀.params c₀.odims →
      (m (Γ := [.int, .int])).eval c ((c.gid : Int), (k : Int), ()) = ((c₀.odims[1]?.getD 1 : Nat) : Int) →
      κ.ItemsOK c₀.params ((nm (Γ := [.int, .int])).eval c ((c.gid : Int), (k : Int), ())) →
      (κ.pat B nm m).slotVal c x k = x.read (i.eval c₀ ρ) := by
  cases κ with
  | scalar => cases hk
  | shift d p =>
    simp only [ReadKind.slot] at hk
    split at hk
    · rename_i hs
      obtain rfl := Option.some.inj hk
      refine ⟨Nat.one_pos, fun c₀ ρ ctx x hgid _ _ hit => ?_⟩
      rw [Expr.Lemmas.eval_of_shiftSlot d p i hs c₀ ρ _ hit]
      by_cases hd : 0 ≤ d
      · simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.shift1, Expr.eval, Cmp.evalInt, Env.get,
          IBin.eval, hgid, ite_eq_left hd]
        rfl
      · simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.shift1, Expr.eval, Cmp.evalInt, Env.get,
          IBin.eval, hgid, ite_eq_right hd]
        rfl
    · cases hk
  | fixed s =>
    obtain ⟨hks, hev⟩ := Expr.Lemmas.eval_of_fixedSlot (R := R) s i k hk
    refine ⟨hks, fun c₀ ρ c x _ _ _ _ => ?_⟩
    have hlt : decide ((k : Int) < (s : Int)) = true := by rw [decide_eq_true_eq]; omega
    simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.broadcastN, Expr.eval, Cmp.evalInt, Env.get,
      hlt, Bool.cond_true, hev c₀ ρ]
  | offset c =>
    simp only [ReadKind.slot] at hk
    split at hk
    · rename_i ho
      obtain rfl := Option.some.inj hk
      refine ⟨Nat.one_pos, fun c₀ ρ ctx x hgid _ _ _ => ?_⟩
      rw [Expr.Lemmas.eval_of_isOffset c i ho c₀ ρ]
      simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.offset, Expr.eval, Cmp.evalInt, Env.get,
        IBin.eval, hgid]
      rfl
    · cases hk
  | axisFst s =>
    obtain ⟨hks, hev⟩ := Expr.Lemmas.eval_of_axisSlot (R := R) 0 s i k hk
    refine ⟨hks, fun c₀ ρ c x hgid _ hm _ => ?_⟩
    have hlt : decide ((k : Int) < (s : Int)) = true := by rw [decide_eq_true_eq]; omega
    rw [hgid] at hm
    simp only [AccessPattern.slotVal, ReadKind.pat, AccessPattern.axisFst, Expr.eval, Cmp.evalInt, Env.get,
      IBin.eval, hgid, hlt, Bool.cond_true, hm, hev c₀ ρ]
    congr 1
    rw [Expr.Lemmas.axisIndex_two_zero, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Int.mul_comm,
      Int.add_comm]
  | axisSnd s =>
    obtain ⟨hks, hev⟩ := Expr.Lemmas.eval_of_axisSlot (R := R) 1 s i k hk
    refine ⟨hks, fun c₀ ρ c x hgid _ hm _ => ?_⟩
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
      refine ⟨Nat.one_pos, fun c₀ ρ c x hgid hd _ _ => ?_⟩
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
      refine ⟨by show c.toNat < s; omega, fun c₀ ρ cb x hgid hd _ _ => ?_⟩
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
input is the component `s` of its slot array. Of the inputs of a buffer, the read is of the first whose kind
recognises the index expression. -/
def siteAbs (k : ElemKernel .real) (P : List Ty) (kinds : List ReadKind) (dims : List (Nat × Nat))
    (role : {τ : Ty} → Var k.sig.bufs τ → BufRole P τ) (prole : {τ : Ty} → Var k.sig.params τ → ParamRole τ) :
    ReadAbs k.sig (siteSig k.sig.params P kinds) where
  param v := siteParam kinds v (prole v)
  paramOk v := siteParamOk kinds (prole v)
  role := role
  read a cnt _ i := (List.range cnt).findSome? fun c =>
    ((kinds[a + c]?).bind fun κ => κ.slot dims i).bind fun s =>
      slotRef AccessPattern.slots (sitePats k.sig.params P kinds) Var.inl (a + c) s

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

/-- **The inputs `a`, …, `a + cnt - 1` are the buffer `v`**: a conjunction with one term per input, closed by
`True`. -/
def InputsHold {α : Type 2} (ps : List α) (v : BufView R .real) (X : Bufs R (ps.map fun _ => Ty.real)) :
    Nat → Nat → Prop
  | _, 0 => True
  | a, cnt + 1 => (∃ x, (xVarsOf ps)[a]? = some x ∧ X.get x = v) ∧ InputsHold ps v X (a + 1) cnt

omit [ROps R] in
/-- One of the inputs of a buffer is the buffer. -/
theorem InputsHold.get {α : Type 2} {ps : List α} {v : BufView R .real} {X : Bufs R (ps.map fun _ => Ty.real)} :
    ∀ {a cnt : Nat}, InputsHold ps v X a cnt → ∀ c, c < cnt → ∃ x, (xVarsOf ps)[a + c]? = some x ∧ X.get x = v
  | _, 0, _, _, hc => absurd hc (Nat.not_lt_zero _)
  | _, _ + 1, h, 0, _ => h.1
  | a, _ + 1, h, c + 1, hc => by
    have e : a + (c + 1) = a + 1 + c := by omega
    rw [e]
    exact InputsHold.get h.2 c (Nat.lt_of_succ_lt_succ hc)

/-- **The buffer `v` of the kernel is where its role says**, among the kept buffers `BP` and the inputs `X`:
every input of a differentiated buffer is the buffer. -/
def BufRole.Holds {P : List Ty} {α : Type 2} (ps : List α) : {τ : Ty} → BufRole P τ → BufView R τ → Bufs R P →
    Bufs R (ps.map fun _ => Ty.real) → Prop
  | _, .keep b', v, BP, _ => BP.get b' = v
  | _, .input a cnt, v, _, X => InputsHold ps v X a cnt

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
    (hitems : ItemsOK kinds params m) :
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
  read b a₀ cnt hb Γ e r ρ hr := by
    have h := hrole b
    rw [show role b = .input a₀ cnt from hb] at h
    -- the input whose kind recognised the index expression
    obtain ⟨c₀, hc₀, hr⟩ := List.exists_of_findSome?_eq_some (show (List.range cnt).findSome? _ = some r from hr)
    obtain ⟨x, hx, hX⟩ := InputsHold.get (a := a₀) (cnt := cnt) h c₀ (List.mem_range.mp hc₀)
    generalize a₀ + c₀ = a at hx hr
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
    refine Eq.trans (hval { params := params, bufs := B₀, gid := i, odims := od } ρ _ _ rfl hdim ?_ (hitems.get hκ))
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
    (hitems : ItemsOK kinds params m) :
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
    (hitems : ItemsOK kinds params m) :
    (ofSite k P kinds dims role prole).run (m, m₁, params') insP xs J J (Nat.mul_one nJ)
      = (k.launch params ins sh.toList nJ).reindex (J := J) rfl := by
  rw [← ElemKernel.Lemmas.run_eq_launch]
  apply Tensor.Lemmas.ext
  intro o
  refine (getElem_run (ofSite k P kinds dims role prole) (m, m₁, params') insP xs J J (Nat.mul_one nJ) o).trans ?_
  refine Eq.trans ?_ (ElemKernel.Lemmas.getElem_run k params ins J o).symm
  refine (congrArg (fun v => Ty.scalar (.vec 1) v ((IndexType.toFin o).val % 1))
    (ofSite_localVal k P kinds dims role prole hok m m₁ params params' (Ins.views k.sig.bufs ins) (Ins.views P insP) _
      hrole hprole ((IndexType.toFin o).val / 1) sh.toList hdim hm₁ hitems)).trans ?_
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
