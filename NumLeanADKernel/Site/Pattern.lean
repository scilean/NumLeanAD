/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Site.Reads
public meta import NumLeanADKernel.Site.Reads
public import NumLeanADKernel.Site.FoldInt
public meta import NumLeanADKernel.Site.FoldInt
public import NumLeanADKernel.Rev.PatternCommand
public meta import NumLeanADKernel.Rev.PatternCommand

/-!
# The launch of a kernel site through access patterns

Reverse mode of a launch needs to know what every item reads (`Rev/Pattern.lean`). For the kernel of a site
`Tensor.ofFnK f c` that is read off the program: `Site/Reads.lean` takes a per-element kernel whose reads of its
active buffers are recognised to a `PatternKernel`, and proves that the launches are the same. This file does
that for one launch, as a step of the preprocessor of `Site/Lift.lean`:

1. **The inputs.** An active parameter (a real scalar) is an input of the kind `scalar`: a tensor with one entry
   that every item reads. For every active buffer, the loads of it in the program give the kinds of its reads
   (`ReadKind`), and the buffer is one input, read through its kinds side by side (`ReadKind.app`,
   `AccessPattern.append`): a tensor that the kernel reads in two ways (`x[i]` and `x[j]` of the item `(i, j)`)
   has the slots of the one, then those of the other, and one cotangent. The kinds: the read at the index of the work item, written `Expr.gid` or, in a launch with two axes,
   `gaxis 2 1 + nx * gaxis 2 0`; and `c + s * i` with `i` that index, the read of the row of the work item
   (in a launch with two axes also `(c + s * gaxis 2 1) + (s nx) * gaxis 2 0`, the read `x[i, j, c]`); and, in
   a launch with two axes, the reads along one axis `gaxis 2 a` and `c + s * gaxis 2 a` (`x[i]`, `x[i, c]`,
   `y[j]`, `y[j, c]` of the item `(i, j)`: `ReadKind.axisFst`, `axisSnd`); and `gid + c` with a literal `c`
   (`x[i + c]` of the item `i`, `ReadKind.offset`; `(gid + c₁) + c₂` is `gid + (c₁ + c₂)`, `Expr.offset?`). A
   buffer with such a read, or whose tensor does not have the entries of the launch (`x[i.castSucc]` alone), has
   its reads at `gid` as the offset `0`: its tensor is longer than the launch. And a literal, in a tensor whose
   number of entries is a numeral (`w[k]` of a small tensor of coefficients, at the index of an unrolled loop:
   `ReadKind.fixed`, every item reads the same entries). And, in a tensor with the entries of the launch, the
   index of a read under a guard at a distance from the item (`ReadKind.shift`: the neighbours
   `if h : i + 1 < n then x[i + 1] else 0` of a stencil with zero outside, which `Expr.cfold` writes as reads at
   a guarded index; along an axis of a launch with two axes, `ReadKind.shiftFst` and `ReadKind.shiftSnd`, and
   along both, under two guards, `ReadKind.shiftGrid`; the bound of the guard is a parameter that holds the
   number of items, or the extent, plus a literal: `i + a < n + 1` in the window of a convolution).
   The check of the traversal (`Body.absOk`) then decides, by evaluation, whether every read of the buffer is of
   one of its kinds. The site gives a kernel in which an index expression says where the read is: with the
   integer parameters that are literals at the site as literals (`siteLits`, `Site/Literals.lean`), the loops
   of literal bounds as their iterations (`siteUnroll?`, `Site/Unroll.lean`) and the integer operations on
   literals evaluated (`Site/FoldInt.lean`). The elaborator computes the program of that kernel as a term of
   constructors (`siteLits`, `siteUnroll?`, `foldViewAt`: the transformations again, on terms), and the site
   names it: `foo.ofFnK_1.folded`, with `foo.ofFnK_1.folded.body_eq`, the check by the kernel of Lean that it
   is the program of the proved transformations (`foldedKernel?`). So the transformations are evaluated once,
   and the loads are looked at, and the traversal is checked, in a program that is written out. When the two are
   not equal by definition (a function of a staged index, `Expr.vofFn`: the fold of its entries is not the fold
   under its binder), the site goes on with the transformations as they are, and the loads are looked at in the
   computed program (`PatternInput.view?`) while the check is on the kernel itself.
2. **The pattern kernel.** `foo.ofFnK_1.reads_b0.kernel : PatternKernel`, a closed term: the kept buffers, the
   patterns, and the body after the traversal, evaluated to a literal (`absNF`), so that what the commands and
   the reader see is a program and not the traversal of one.
3. **The launch.** `foo.ofFnK_1.reads_b0 p₀ … b₀ … := kernel.run …`, with the arguments of the launch of the
   site (an active parameter as a tensor with one entry; the parameter that holds an extent is not an argument,
   nor is one that is a literal at the site),
   and `foo.ofFnK_1.reads_b0.eq_launch`: at `Tensor.replicate a` for an active parameter `a`, it is the launch
   of the kernel of the site (`PatternKernel.Lemmas.ofSite_run`).
4. **The rules.** `kernel_rev` of that launch in the active arguments (`Rev/PatternCommand.lean`), with the
   proofs that the patterns compute their relations (`identity_computes`, `block_computes`,
   `broadcast_computes_toFin`, `axisFst_computes`, `axisSnd_computes`, `offset_computes`).

`patternLaunch?` returns the launch, or `none` with the reason in the trace `NumLeanAD.kernelSite`.
-/

public meta section

namespace NumLeanADKernel.Site

open Lean Meta Elab Term
open NumLean NumLean.KernelLang NumLean.KernelLang.FwdCommand
open NumLeanADKernel.SmoothConditions (absNF natLit?)

initialize registerTraceClass `NumLeanAD.kernelSite

/-- The tactic of the proof that the buffers of a launch are where their roles say (`BufRole.Holds`): the cases
of the variable of the buffer, each closed by `rfl`. -/
macro "site_roles" : tactic =>
  `(tactic| (intro _ b; repeat' (rcases b with _ | b)
             all_goals first
               | exact (rfl : _ = _)
               | exact Exists.intro _ (And.intro rfl rfl)
               | fail "the buffer is not where its role says"))

/-- The proof that the parameters of a launch are where their roles say (`ParamRole.Holds`): the cases of the
variable of the parameter; a kept one by `rfl`, a scalar input by `AnyBuf.Lemmas.read_scalar` at one of the
scalars `as` (given, since the unifier does not find it). -/
def siteParams (as : Array Term) : MacroM Term := do
  let mut tac ← `(tactic| fail "the parameter is not where its role says")
  for a in as do
    tac ← `(tactic| first
      | exact Exists.intro _ (And.intro rfl (NumLean.KernelLang.AnyBuf.Lemmas.read_scalar $a))
      | ($tac:tactic))
  `(by intro _ v; repeat' (rcases v with _ | v)
       all_goals first | exact (rfl : _ = _) | ($tac:tactic))

/-- The tactic of the proof of what the reads under a guard ask of the launch (`ItemsOK`), at every work item:
that the number of items is the product of the extents and the item is one of them, and, for every kind of a read
after the item, the cases of the variable of the parameter of its bound. -/
macro "site_items" : tactic =>
  `(tactic| (intro _ hi
             repeat' apply And.intro
             all_goals first
               | exact True.intro
               | exact hi
               | rfl
               | exact fun h => absurd h (by decide)
               | (refine fun _ v hv => ?_
                  repeat' (rcases v with _ | v)
                  all_goals first
                    | rfl
                    | exact absurd hv (by decide))))

/-- The tactic of the proof that the parameters of the extents hold the extents (`DimOK`): for every pair, the
cases of the variable of the parameter. -/
macro "site_dim" : tactic =>
  `(tactic| (repeat' apply And.intro
             all_goals first
               | exact True.intro
               | (intro v hv; repeat' (rcases v with _ | v)
                  all_goals first
                    | rfl
                    | exact congrArg Nat.cast (Nat.mul_one _).symm
                    | exact absurd hv (by decide)
                    | fail "the parameter does not hold the extent")))

/-- The position of a variable `Var.there (… Var.here)`. -/
partial def varIdx? (e : Expr) : Option Nat :=
  if e.isAppOf ``NumLean.KernelLang.Var.here then some 0
  else if e.isAppOf ``NumLean.KernelLang.Var.there then (varIdx? e.appArg!).map (· + 1)
  else none

/-- The integer of a literal `Expr.litInt n`. -/
def litInt? (e : Expr) : Option Int :=
  if e.isAppOfArity ``NumLean.KernelLang.Expr.litInt 3 then
    let n := e.appArg!
    match n.int? with
    | some v => some v
    | none => n.nat?.map Int.ofNat
  else none

/-- An index expression `gid + c` with literals: `gid`, `gid + c`, `(gid + c₁) + c₂` (`Expr.offset?`). -/
partial def gidPlus? (e : Expr) : Option Int :=
  if e.isAppOf ``NumLean.KernelLang.Expr.gid then some 0
  else if e.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5 && (e.getArg! 2).isConstOf ``NumLean.KernelLang.IBin.add then
    match gidPlus? (e.getArg! 3), litInt? (e.getArg! 4) with
    | some a, some c => some (a + c)
    | _, _ => none
  else none

/-- A natural number literal, `OfNat.ofNat n` or the raw numeral that `compile_ofFn` writes for the rank and the axis
of `gaxis`. -/
def natE? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?

/-- The index `k` of the work item of a launch with two axes. -/
def isAxis (e : Expr) (k : Nat) : Bool :=
  e.isAppOfArity ``NumLean.KernelLang.Expr.gaxis 4 && natE? (e.getArg! 2) == some 2 && natE? (e.getArg! 3) == some k

/-- An index expression `a + v * gaxis 2 0` of a launch with two axes: `a` and the number of the parameter
`v`. -/
def rowMajor? (i : Expr) : Option (Expr × Nat) := do
  guard (i.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5)
  let args := i.getAppArgs
  guard (args[2]!.isConstOf ``NumLean.KernelLang.IBin.add)
  let m := args[4]!
  guard (m.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5)
  let margs := m.getAppArgs
  guard (margs[2]!.isConstOf ``NumLean.KernelLang.IBin.mul)
  guard (isAxis margs[4]! 0)
  guard (margs[3]!.isAppOfArity ``NumLean.KernelLang.Expr.param 4)
  return (args[3]!, ← varIdx? margs[3]!.appArg!)

/-- An index expression `c + s * e` with literals `c` and `s`. -/
def affine? (i : Expr) : Option (Int × Int × Expr) := do
  guard (i.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5)
  let args := i.getAppArgs
  guard (args[2]!.isConstOf ``NumLean.KernelLang.IBin.add)
  let c ← litInt? args[3]!
  let m := args[4]!
  guard (m.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5)
  let margs := m.getAppArgs
  guard (margs[2]!.isConstOf ``NumLean.KernelLang.IBin.mul)
  return (c, ← litInt? margs[3]!, margs[4]!)

/-- **The parameter of an index expression of a launch with two axes, and what it holds**: `(p, s)` says that the
parameter number `p` is `s` times the extent of the second axis. The forms are `gaxis 2 1 + p * gaxis 2 0`
(`s = 1`: the index of the work item, `Expr.isGid`) and `(c + s * gaxis 2 1) + p * gaxis 2 0` (an entry of the
row of the work item, `Expr.blockBase`). -/
def dimPair? (i : Expr) : Option (Nat × Nat) := do
  let (a, p) ← rowMajor? i
  if isAxis a 1 then return (p, 1)
  let (_, s, e) ← affine? a
  guard (isAxis e 1 && 0 < s)
  return (p, s.toNat)

/-- The index expression is the index of the work item (the forms of `Expr.isGid`). -/
def isGidE (dims : Array (Nat × Nat)) (i : Expr) : Bool :=
  i.isAppOf ``NumLean.KernelLang.Expr.gid ||
    match rowMajor? i with
    | some (a, p) => isAxis a 1 && dims.contains (p, 1)
    | none => false

/-- The conditions of a conjunction (`Expr.conjuncts`). -/
partial def conjunctsE (k : Expr) : Array Expr :=
  if k.isAppOfArity ``NumLean.KernelLang.Expr.and 4 then conjunctsE (k.getArg! 2) ++ conjunctsE (k.getArg! 3)
  else #[k]

/-- The guard `g` says that the index `i` is inside (`Expr.bounds`): the distance of the index from the work
item, the parameter of the bound, and the literal that the parameter holds over the number of items. The forms
are `gid + k < param p` with `gid + c` (the literal is `k - c`), and `a < gid` with `max (gid - (a + 1)) 0`. -/
def boundsE? (g i : Expr) : Option (Int × Nat × Int) := do
  guard (g.isAppOfArity ``NumLean.KernelLang.Expr.icmp 5 && (g.getArg! 2).isConstOf ``NumLean.KernelLang.Cmp.lt)
  let x := g.getArg! 3
  let y := g.getArg! 4
  if y.isAppOfArity ``NumLean.KernelLang.Expr.param 4 then
    let k ← gidPlus? x
    let c ← gidPlus? i
    guard (0 < c)
    return (c, ← varIdx? y.appArg!, k - c)
  let a ← litInt? x
  guard (y.isAppOf ``NumLean.KernelLang.Expr.gid && 0 ≤ a)
  guard (i.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5 && (i.getArg! 2).isConstOf ``NumLean.KernelLang.IBin.max
    && litInt? (i.getArg! 4) == some 0)
  let d := i.getArg! 3
  guard (d.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5 && (d.getArg! 2).isConstOf ``NumLean.KernelLang.IBin.sub
    && (d.getArg! 3).isAppOf ``NumLean.KernelLang.Expr.gid && litInt? (d.getArg! 4) == some (a + 1))
  return (-(a + 1), 0, 0)

/-- The distance, the parameter of the bound and its literal of a read under a guard at a distance from the work
item, with the index expression `i` (`ReadKind.shift`; the form `select g e (-1)` of `Expr.shiftSlot`, which
`Expr.guardIdx` writes). -/
def shiftForm? (i : Expr) : Option (Int × Nat × Int) := do
  guard (i.isAppOfArity ``NumLean.KernelLang.Expr.select 6 && litInt? (i.getArg! 5) == some (-1))
  boundsE? (i.getArg! 3) (i.getArg! 4)

/-- An index expression `gaxis 2 a + c` with literals (`Expr.axisOffset?`). -/
partial def axisPlus? (a : Nat) (e : Expr) : Option Int :=
  if isAxis e a then some 0
  else if e.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5 && (e.getArg! 2).isConstOf ``NumLean.KernelLang.IBin.add then
    match axisPlus? a (e.getArg! 3), litInt? (e.getArg! 4) with
    | some x, some c => some (x + c)
    | _, _ => none
  else none

/-- The parts of a row-major index `j' + param p * i'` (`Expr.rowMajor?`): `i'`, `j'` and the number of the
parameter. -/
def rowMajorParts? (i : Expr) : Option (Expr × Expr × Nat) := do
  guard (i.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5 && (i.getArg! 2).isConstOf ``NumLean.KernelLang.IBin.add)
  let m := i.getArg! 4
  guard (m.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5 && (m.getArg! 2).isConstOf ``NumLean.KernelLang.IBin.mul
    && (m.getArg! 3).isAppOfArity ``NumLean.KernelLang.Expr.param 4)
  return (m.getArg! 4, i.getArg! 3, ← varIdx? (m.getArg! 3).appArg!)

/-- The guard `g` says that the index `e` along the axis `a` of a launch with two axes is inside
(`Expr.axisNbr?`): the distance from the index of the work item, the parameter of the bound, and the literal that
the parameter holds over the extent. The forms are `gaxis 2 a + k < param p` with `gaxis 2 a + c` (the literal is
`k - c`), and `k < gaxis 2 a` with `max (gaxis 2 a - (k + 1)) 0`. -/
def axisNbrE? (a : Nat) (g e : Expr) : Option (Int × Nat × Int) := do
  guard (g.isAppOfArity ``NumLean.KernelLang.Expr.icmp 5 && (g.getArg! 2).isConstOf ``NumLean.KernelLang.Cmp.lt)
  let x := g.getArg! 3
  let y := g.getArg! 4
  if y.isAppOfArity ``NumLean.KernelLang.Expr.param 4 then
    let k ← axisPlus? a x
    let c ← axisPlus? a e
    guard (0 < c)
    return (c, ← varIdx? y.appArg!, k - c)
  let k ← litInt? x
  guard (isAxis y a && 0 ≤ k)
  guard (e.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5 && (e.getArg! 2).isConstOf ``NumLean.KernelLang.IBin.max
    && litInt? (e.getArg! 4) == some 0)
  let d := e.getArg! 3
  guard (d.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5 && (d.getArg! 2).isConstOf ``NumLean.KernelLang.IBin.sub
    && isAxis (d.getArg! 3) a && litInt? (d.getArg! 4) == some (k + 1))
  return (-(k + 1), 0, 0)

/-- The guard `g` says that the row-major index `i`, a neighbour of the work item along an axis of a launch with
two axes, is inside (`Expr.fstShift?`, `Expr.sndShift?`): whether the axis is the first, the distance, the
parameter of the bound, its literal and the parameter of the row-major index. -/
def axisShiftE? (g i : Expr) : Option (Bool × Int × Nat × Int × Nat) := do
  let (i₀, i₁, s) ← rowMajorParts? i
  if axisPlus? 1 i₁ == some 0 then
    if let some (c, p, d) := axisNbrE? 0 g i₀ then return (true, c, p, d, s)
  if axisPlus? 0 i₀ == some 0 then
    if let some (c, p, d) := axisNbrE? 1 g i₁ then return (false, c, p, d, s)
  none

/-- The same for a read under a guard with the index expression `i` (`ReadKind.shiftFst`, `ReadKind.shiftSnd`;
the form `select g e (-1)` of `Expr.fstShiftSlot` and `Expr.sndShiftSlot`). -/
def axisShiftForm? (i : Expr) : Option (Bool × Int × Nat × Int × Nat) := do
  guard (i.isAppOfArity ``NumLean.KernelLang.Expr.select 6 && litInt? (i.getArg! 5) == some (-1))
  axisShiftE? (i.getArg! 3) (i.getArg! 4)

/-- The distances and the parameters of the bounds of a read under two guards, of a neighbour along both axes
of a launch with two axes, with the index expression `i` (`ReadKind.shiftGrid`; the form
`select (g₁ ∧ g₂) e (-1)` of `Expr.gridShiftSlot`, which `Expr.guardIdx` writes): `c₁`, `p₁`, `d₁`, `c₂`, `p₂`,
`d₂` and the parameter of the row-major index. -/
def gridShiftForm? (i : Expr) : Option (Int × Nat × Int × Int × Nat × Int × Nat) := do
  guard (i.isAppOfArity ``NumLean.KernelLang.Expr.select 6 && litInt? (i.getArg! 5) == some (-1))
  let g := i.getArg! 3
  guard (g.isAppOfArity ``NumLean.KernelLang.Expr.and 4)
  let (i₀, i₁, s) ← rowMajorParts? (i.getArg! 4)
  let (c₁, p₁, d₁) ← axisNbrE? 0 (g.getArg! 2) i₀
  let (c₂, p₂, d₂) ← axisNbrE? 1 (g.getArg! 3) i₁
  return (c₁, p₁, d₁, c₂, p₂, d₂, s)

/-- The parameters that bound a read under a guard after the work item: they hold the number of items, or the
extent of the axis of the neighbour, plus a literal (`ReadKind.ItemsOK`), and are not arguments of the launch. -/
def itemParams (view : Expr) : MetaM (Array Nat) := do
  let ref ← IO.mkRef (#[] : Array Nat)
  Meta.forEachExpr view fun e => do
    if e.isAppOfArity ``NumLean.KernelLang.Expr.load 5 then
      if let some (c, p, _) := shiftForm? e.appArg! then
        if 0 ≤ c then ref.modify fun ps => if ps.contains p then ps else ps.push p
      if let some (_, c, p, _, _) := axisShiftForm? e.appArg! then
        if 0 ≤ c then ref.modify fun ps => if ps.contains p then ps else ps.push p
      if let some (c₁, p₁, _, c₂, p₂, _, _) := gridShiftForm? e.appArg! then
        if 0 ≤ c₁ then ref.modify fun ps => if ps.contains p₁ then ps else ps.push p₁
        if 0 ≤ c₂ then ref.modify fun ps => if ps.contains p₂ then ps else ps.push p₂
  ref.get

/-- The kind of the read with the index expression `i` (the forms of `Expr.ownSlot`, `Expr.blockSlot`,
`Expr.axisSlot`, `Expr.fixedSlot`, `Expr.shiftSlot`, `Expr.fstShiftSlot` and `Expr.sndShiftSlot`); `size?`: the number of entries of the tensor, when it is
a numeral. -/
def readKind? (dims : Array (Nat × Nat)) (size? : Option Nat) (i : Expr) : Option Expr := do
  let block (s : Int) : Expr := mkApp (mkConst ``NumLean.KernelLang.ReadKind.block) (mkNatLit s.toNat)
  let axis (a : Nat) (s : Nat) : Expr :=
    mkApp (mkConst (if a == 0 then ``NumLean.KernelLang.ReadKind.axisFst else ``NumLean.KernelLang.ReadKind.axisSnd))
      (mkNatLit s)
  if isGidE dims i then
    return mkConst ``NumLean.KernelLang.ReadKind.own
  -- a literal: an entry of a tensor that every item reads
  if let some c := litInt? i then
    let s ← size?
    guard (0 ≤ c && c < s)
    return mkApp (mkConst ``NumLean.KernelLang.ReadKind.fixed) (mkNatLit s)
  -- under a guard, at a distance from the item
  if let some (c, p, d) := shiftForm? i then
    return mkApp3 (mkConst ``NumLean.KernelLang.ReadKind.shift) (toExpr c) (mkNatLit p) (toExpr d)
  -- under a guard, a neighbour along an axis of a launch with two axes
  if let some (fst, c, p, d, s) := axisShiftForm? i then
    guard (dims.contains (s, 1))
    return mkApp3 (mkConst (if fst then ``NumLean.KernelLang.ReadKind.shiftFst
      else ``NumLean.KernelLang.ReadKind.shiftSnd)) (toExpr c) (mkNatLit p) (toExpr d)
  -- under two guards, a neighbour along both axes
  if let some (c₁, p₁, d₁, c₂, p₂, d₂, s) := gridShiftForm? i then
    guard (dims.contains (s, 1))
    return mkApp6 (mkConst ``NumLean.KernelLang.ReadKind.shiftGrid) (toExpr c₁) (mkNatLit p₁) (toExpr d₁)
      (toExpr c₂) (mkNatLit p₂) (toExpr d₂)
  -- `gid + c`, `(gid + c₁) + c₂`, …
  if let some c := gidPlus? i then
    if 0 ≤ c then return mkApp (mkConst ``NumLean.KernelLang.ReadKind.offset) (mkNatLit c.toNat)
  for a in [0, 1] do
    if isAxis i a then return axis a 1
    if let some (_, s, e) := affine? i then
      if isAxis e a && 0 < s then return axis a s.toNat
  if let some (a, p) := rowMajor? i then
    let (_, s, e) ← affine? a
    guard (isAxis e 1 && 0 < s && dims.contains (p, s.toNat))
    return block s
  let (_, s, e) ← affine? i
  guard (isGidE dims e && 0 < s)
  return block s

/-- The read of a buffer at the index of the work item, when the tensor of the buffer does not have the entries of
the launch (it is longer: `x[i.castSucc]`): the read at the offset `0`. -/
def ownAsOffset (ks : Array Expr) : Array Expr :=
  let zero := mkApp (mkConst ``NumLean.KernelLang.ReadKind.offset) (mkNatLit 0)
  (ks.map fun κ => if κ.isConstOf ``NumLean.KernelLang.ReadKind.own then zero else κ).foldl
    (fun acc κ => if acc.contains κ then acc else acc.push κ) #[]

/-- The kinds of the reads of the buffer number `j` of a program, in the order of its loads; `none` when a load
is not recognised. `size?`: the number of entries of the tensor of the buffer, when it is a numeral. -/
def readKinds? (dims : Array (Nat × Nat)) (body : Expr) (j : Nat) (size? : Option Nat := none) :
    MetaM (Option (Array Expr)) := do
  let ref ← IO.mkRef (some #[] : Option (Array Expr))
  Meta.forEachExpr body fun e => do
    if e.isAppOfArity ``NumLean.KernelLang.Expr.load 5 && varIdx? (e.getArg! 3) == some j then
      match readKind? dims size? e.appArg! with
      | some κ => ref.modify fun ks? => ks?.map fun ks => if ks.contains κ then ks else ks.push κ
      | none => ref.set none
  let some ks := (← ref.get).filter (!·.isEmpty) | return none
  -- next to a read at an offset, the read at the index of the work item is the read at the offset `0`
  if ks.any (·.isAppOf ``NumLean.KernelLang.ReadKind.offset) then return some (ownAsOffset ks)
  return some ks

/-- The parameters that hold a multiple of the extent of the second axis: those of the index expressions of the
program in the forms of a launch with two axes (`dimPair?`), and those of the row-major indices of the neighbours
of the work item under a guard (`axisShiftForm?`). -/
def dimPairs (body : Expr) : MetaM (Array (Nat × Nat)) := do
  let ref ← IO.mkRef (#[] : Array (Nat × Nat))
  Meta.forEachExpr body fun e => do
    if let some q := dimPair? e then ref.modify fun a => if a.contains q then a else a.push q
    if let some (_, _, _, _, s) := axisShiftForm? e then
      ref.modify fun a => if a.contains (s, 1) then a else a.push (s, 1)
    if let some (_, _, _, _, _, _, s) := gridShiftForm? e then
      ref.modify fun a => if a.contains (s, 1) then a else a.push (s, 1)
  ref.get

/-- The integer that a closed term of `Int` evaluates to. -/
def intLit? (e : Expr) : MetaM (Option Int) := do
  if e.hasFVar || e.hasMVar then return none
  match ← whnfD e with
  | .app (.const ``Int.ofNat _) n => return (← natLit? n).map Int.ofNat
  | .app (.const ``Int.negSucc _) n => return (← natLit? n).map Int.negSucc
  | _ => return none

/-- What is known of no local or parameter: `fun {_} v => nomatch v`, over the empty list. -/
def nilLits : TermElabM Expr := do
  let tyE := Lean.mkConst ``NumLean.KernelLang.Ty
  let nilTy ← withLocalDecl `τ .implicit tyE fun τ => do
    mkForallFVars #[τ] (← mkArrow (← mkAppM ``NumLean.KernelLang.Var #[← mkListLit tyE [], τ])
      (mkApp (Lean.mkConst ``NumLean.KernelLang.ParamLit) τ))
  let L ← withoutErrToSorry (elabTermEnsuringType (← `(fun {_} v => nomatch v)) nilTy)
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars L

/-- **The literals of a site** (`Site/Literals.lean`): which integer parameters of the kernel `K` hold a literal
at the site (`pEntries`: the parameters of the site, `pTys`: their types), other than the parameters of the
extents. The result is the function `L` of what is known of every parameter, the proof that the parameters hold
it (`ParamLit.Holds`), the body of the kernel with the literals written in, in which the reads are looked at, and
the positions of the literals (none when no parameter is a literal: then `L` keeps every parameter). `R Rt inst`:
the scalar with its small tensors. -/
def siteLits (K : Expr) (pEntries pTys : Array Expr) (R Rt inst : Expr) :
    TermElabM (Expr × Expr × Expr × Array Nat) := do
  let body ← whnfD (← mkAppM ``NumLean.KernelLang.ElemKernel.body #[K])
  let dims ← dimPairs body
  let mut lits : Array (Option Int) := #[]
  for h : i in [0:pEntries.size] do
    if (← whnf pTys[i]!).isConstOf ``NumLean.KernelLang.Ty.int && !dims.any (·.1 == i) then
      lits := lits.push (← intLit? pEntries[i])
    else lits := lits.push none
  let tyE := Lean.mkConst ``NumLean.KernelLang.Ty
  let listFrom (i : Nat) : MetaM Expr := mkListLit tyE (pTys.extract i pTys.size).toList
  let motive := Lean.mkConst ``NumLean.KernelLang.ParamLit
  let mut L ← nilLits
  let mut hL ← mkAppOptM ``NumLean.KernelLang.ParamLit.Lemmas.holds_nil
    #[R, Rt, inst, L, Lean.mkConst ``Unit.unit]
  let mut ρ := Lean.mkConst ``Unit.unit
  for i' in [0:pTys.size] do
    let i := pTys.size - 1 - i'
    let a := pEntries[i]!
    let (l, h) ← match lits[i]! with
      | some n =>
        let l := mkApp (Lean.mkConst ``NumLean.KernelLang.ParamLit.lit) (toExpr n)
        -- the parameter is the literal by evaluation
        let ty ← mkAppOptM ``NumLean.KernelLang.ParamLit.Holds #[R, Rt, inst, pTys[i]!, l, a]
        pure (l, ← mkExpectedTypeHint (← mkEqRefl a) ty)
      | none => pure (mkApp (Lean.mkConst ``NumLean.KernelLang.ParamLit.keep) pTys[i]!, Lean.mkConst ``True.intro)
    let Γ ← listFrom (i + 1)
    hL ← mkAppOptM ``NumLean.KernelLang.ParamLit.Lemmas.holds_cons
      #[R, Rt, inst, pTys[i]!, Γ, l, L, a, ρ, h, hL]
    L ← mkAppOptM ``NumLean.KernelLang.Var.cons #[pTys[i]!, Γ, motive, l, L]
    ρ ← mkAppM ``Prod.mk #[a, ρ]
  -- the program with the literals written in: `Expr.param v` of a literal is `Expr.litInt n`
  let view := body.replace fun t =>
    if t.isAppOfArity ``NumLean.KernelLang.Expr.param 4 then
      match (varIdx? t.appArg!).bind fun i => (lits[i]?).join with
      | some n => some (mkApp3 (Lean.mkConst ``NumLean.KernelLang.Expr.litInt) (t.getArg! 0) (t.getArg! 1) (toExpr n))
      | none => none
    else none
  return (L, hL, view, (Array.range lits.size).filter fun i => lits[i]!.isSome)

/-- The program has a loop that `Stmt.unroll` writes as its iterations: its bounds are literals, at most
`unrollMax` apart. -/
def hasLiteralLoop (view : Expr) : Bool :=
  (view.find? fun t =>
    t.isAppOfArity ``NumLean.KernelLang.Stmt.forRange 5 &&
      match litInt? (t.getArg! 2), litInt? (t.getArg! 3) with
      | some l, some h => (h - l).toNat ≤ NumLean.KernelLang.unrollMax
      | _, _ => false).isSome

/-- The index `i` of a read with the guard that bounds it written at the read, under the conditions `atoms`
(`Expr.guardIdx`): the first condition that bounds it alone, else the two that bound the two indices of a
neighbour along both axes (`Expr.guardPair?`). `S` and `Γ` are the signature and the locals of the expression. -/
def guardIdxE (atoms : Array Expr) (S Γ i : Expr) : Expr :=
  let sel (g : Expr) : Expr :=
    mkAppN (Lean.mkConst ``NumLean.KernelLang.Expr.select)
      #[S, Γ, Lean.mkConst ``NumLean.KernelLang.Ty.int, g, i,
        mkApp3 (Lean.mkConst ``NumLean.KernelLang.Expr.litInt) S Γ (toExpr (-1 : Int))]
  match atoms.find? fun g => (boundsE? g i).isSome || (axisShiftE? g i).isSome with
  | some g => sel g
  | none =>
    match rowMajorParts? i with
    | some (i₀, i₁, _) =>
      match atoms.find? (fun g => (axisNbrE? 0 g i₀).isSome), atoms.find? (fun g => (axisNbrE? 1 g i₁).isSome) with
      | some g₁, some g₂ => sel (mkApp4 (Lean.mkConst ``NumLean.KernelLang.Expr.and) S Γ g₁ g₂)
      | _, _ => i
    | none => i

/-- An integer expression that is not negative by its form (`Expr.nonneg`). -/
partial def nonnegE (e : Expr) : Bool :=
  e.isAppOf ``NumLean.KernelLang.Expr.gid || e.isAppOfArity ``NumLean.KernelLang.Expr.gaxis 4 ||
    (match litInt? e with
      | some c => decide (0 ≤ c)
      | none => false) ||
    (e.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5 && (e.getArg! 2).isConstOf ``NumLean.KernelLang.IBin.add &&
      nonnegE (e.getArg! 3) && nonnegE (e.getArg! 4))

/-- The literal summand of an expression (`Expr.splitLit?`). -/
def splitLitE? (e : Expr) : Option (Expr × Int) := do
  guard (e.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5)
  let a ← litInt? (e.getArg! 4)
  if (e.getArg! 2).isConstOf ``NumLean.KernelLang.IBin.add then return (e.getArg! 3, a)
  if (e.getArg! 2).isConstOf ``NumLean.KernelLang.IBin.sub then return (e.getArg! 3, -a)
  none

/-- The sum of an expression and a literal, in its one form (`Expr.plusC`). -/
def plusCE (S Γ e : Expr) (c : Int) : Expr :=
  let bin (op : Name) (n : Int) : Expr :=
    mkAppN (Lean.mkConst ``NumLean.KernelLang.Expr.ibin)
      #[S, Γ, Lean.mkConst op, e, mkApp3 (Lean.mkConst ``NumLean.KernelLang.Expr.litInt) S Γ (toExpr n)]
  if c == 0 then e else if 0 < c then bin ``NumLean.KernelLang.IBin.add c else bin ``NumLean.KernelLang.IBin.sub (-c)

/-- The integer operation `t` with the literal `y` on the right, joined with the literal summand of its left
operand (`Expr.ibinLit`). -/
def ibinLitE (t : Expr) (y : Int) : Expr :=
  let S := t.getArg! 0
  let Γ := t.getArg! 1
  let op := t.getArg! 2
  let a := t.getArg! 3
  if op.isConstOf ``NumLean.KernelLang.IBin.add then
    match splitLitE? a with
    | some (e, k) => plusCE S Γ e (k + y)
    | none => plusCE S Γ a y
  else if op.isConstOf ``NumLean.KernelLang.IBin.sub then
    match splitLitE? a with
    | some (e, k) => plusCE S Γ e (k - y)
    | none => plusCE S Γ a (-y)
  else if op.isConstOf ``NumLean.KernelLang.IBin.max && y == 0 && nonnegE a then a
  else t

/-- The comparison `t < e` with a literal `t` (`Expr.lowerC`). -/
def lowerCE (S Γ e : Expr) (t : Int) : Expr :=
  if t < 0 && nonnegE e then mkApp3 (Lean.mkConst ``NumLean.KernelLang.Expr.litBool) S Γ (Lean.mkConst ``Bool.true)
  else
    mkAppN (Lean.mkConst ``NumLean.KernelLang.Expr.icmp)
      #[S, Γ, Lean.mkConst ``NumLean.KernelLang.Cmp.lt,
        mkApp3 (Lean.mkConst ``NumLean.KernelLang.Expr.litInt) S Γ (toExpr t), e]

/-- The comparison `t` of a literal with an expression, in its one form (`Expr.icmpC`). -/
def icmpCE (t : Expr) : Expr :=
  let S := t.getArg! 0
  let Γ := t.getArg! 1
  let op := t.getArg! 2
  let b := t.getArg! 4
  match litInt? (t.getArg! 3) with
  | some L =>
    if op.isConstOf ``NumLean.KernelLang.Cmp.le then
      match splitLitE? b with
      | some (e, k) => lowerCE S Γ e (L - k - 1)
      | none => lowerCE S Γ b (L - 1)
    else if op.isConstOf ``NumLean.KernelLang.Cmp.lt then
      match splitLitE? b with
      | some (e, k) => lowerCE S Γ e (L - k)
      | none => lowerCE S Γ b L
    else t
  | none => t

/-- The condition is the literal that holds (`Expr.isTrue`). -/
def isTrueE (e : Expr) : Bool :=
  e.isAppOfArity ``NumLean.KernelLang.Expr.litBool 3 && e.appArg!.isConstOf ``Bool.true

/-- The program with its integer operations on literals evaluated and the guards of its reads written at the
reads, as `Expr.cfold` writes them (`Site/FoldInt.lean`): `atoms` are the conditions under which the expression
is evaluated, and the first branch of a selection is under the conditions of the selection. `guarded` is set
when a read gets its guard. -/
partial def foldViewAt (guarded : IO.Ref Bool) (atoms : Array Expr) (view : Expr) : MetaM Expr :=
  Meta.transform view
    (pre := fun t => do
      if t.isAppOfArity ``NumLean.KernelLang.Expr.select 6 then
        let k ← foldViewAt guarded atoms (t.getArg! 3)
        let a ← foldViewAt guarded (conjunctsE k ++ atoms) (t.getArg! 4)
        let b ← foldViewAt guarded atoms (t.getArg! 5)
        return .done (mkAppN t.getAppFn #[t.getArg! 0, t.getArg! 1, t.getArg! 2, k, a, b])
      return .continue)
    (post := fun t => do
      if t.isAppOfArity ``NumLean.KernelLang.Expr.load 5 then
        let i' := guardIdxE atoms (t.getArg! 0) (t.getArg! 1) t.appArg!
        if i' != t.appArg! then guarded.set true
        return .done (mkApp t.appFn! i')
      if t.isAppOfArity ``NumLean.KernelLang.Expr.ibin 5 then
        if let (some x, some y) := (litInt? (t.getArg! 3), litInt? (t.getArg! 4)) then
          let v ← mkAppM ``NumLean.KernelLang.IBin.eval #[t.getArg! 2, toExpr x, toExpr y]
          if let some n ← intLit? v then
            return .done (mkApp3 (Lean.mkConst ``NumLean.KernelLang.Expr.litInt) (t.getArg! 0) (t.getArg! 1) (toExpr n))
        else if let some y := litInt? (t.getArg! 4) then
          if (litInt? (t.getArg! 3)).isNone then return .done (ibinLitE t y)
      if t.isAppOfArity ``NumLean.KernelLang.Expr.icmp 5 then return .done (icmpCE t)
      if t.isAppOfArity ``NumLean.KernelLang.Expr.and 4 then
        if isTrueE (t.getArg! 2) then return .done (t.getArg! 3)
        if isTrueE (t.getArg! 3) then return .done (t.getArg! 2)
      return .done t)

/-- The program with its integer operations on literals evaluated and the guards of its reads written at the
reads (`foldViewAt` under no condition). -/
def foldView (view : Expr) : MetaM Expr := do
  foldViewAt (← IO.mkRef false) #[] view

/-- The program has a read under a guard that bounds its index, which `Expr.cfold` writes as a read at a guarded
index. -/
def hasGuardedLoad (view : Expr) : MetaM Bool := do
  let guarded ← IO.mkRef false
  discard <| foldViewAt guarded #[] view
  guarded.get

/-- **The loops of literal bounds of a site as their iterations** (`Site/Unroll.lean`), **and its integer
operations on literals evaluated** (`Site/FoldInt.lean`): for the kernel `K`, with `view` the body in which the
reads are looked at, the proof that `K` passes the check of the unrolling (`ElemKernel.unrollOk`) and the body
of the transformed program evaluated to its constructors; `none` when the check fails (the program assigns the
index of a loop). -/
def siteUnroll? (K view : Expr) : TermElabM (Option (Expr × Expr)) := do
  let okE ← mkAppM ``NumLean.KernelLang.ElemKernel.unrollOk #[K]
  unless (← whnfD okE).isConstOf ``Bool.true do
    trace[NumLeanAD.kernelSite] "the loops of literal bounds are not unrolled: the program assigns the index of one"
    return none
  let hok ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq okE (mkConst ``Bool.true))
  let view' ← foldView (← absNF (← mkAppM ``NumLean.KernelLang.Body.unroll #[← nilLits, view]))
  if hasLiteralLoop view then trace[NumLeanAD.kernelSite] "the loops of literal bounds as their iterations"
  return some (hok, view')

/-- **The transformed program of a site as a definition**: for the kernel `K` of the site and its transformed
kernel `K'` (the literals written in, the loops unrolled, the integer operations folded: a term that is not
evaluated), with `view'` the program that the elaborator computed for it, the kernel `foo.ofFnK_1.folded` whose
program is `view'`, and the proof that the program of `K'` is its program, which is the check by the kernel of
Lean that the two are equal by definition. So the program is evaluated once, by the kernel of Lean, and what is
read off it and checked on it afterwards is read off and checked on a term of constructors. `none` when the two
are not equal by definition (`view'` is not what the transformations compute): the caller goes on with `K'`. -/
def foldedKernel? (launch : Name) (K K' view' : Expr) : MetaM (Option (Expr × Expr)) := do
  let name := launch.getPrefix ++ `folded
  let eqName := name ++ `body_eq
  let Kc := Lean.mkConst name
  let stmt : MetaM Expr := do
    mkEq (← mkAppM ``NumLean.KernelLang.ElemKernel.body #[K']) (← mkAppM ``NumLean.KernelLang.ElemKernel.body #[Kc])
  if (← getEnv).contains name then
    -- made at an earlier goal on the site: the same kernel when the statement is the same
    let some thm := (← getEnv).find? eqName | return none
    if thm.type == (← stmt) then return some (Kc, Lean.mkConst eqName) else return none
  let sig ← whnfD (← mkAppM ``NumLean.KernelLang.ElemKernel.sig #[K])
  let real := Lean.mkConst ``NumLean.KernelLang.Ty.real
  let value := mkApp3 (Lean.mkConst ``NumLean.KernelLang.ElemKernel.mk) real sig view'
  -- compiled: the pattern kernel of the site refers to it (the roles of its buffers)
  try
    addAndCompile (.defnDecl {
      name, levelParams := [], type := mkApp (Lean.mkConst ``NumLean.KernelLang.ElemKernel) real, value
      hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  catch ex =>
    trace[NumLeanAD.kernelSite] "{name}: the transformed program is not a definition{indentD ex.toMessageData}"
    return none
  addDocStringCore name s!"The kernel of the site `{launch.getPrefix}` with the literals of the site written in,     its loops of literal bounds as their iterations and its integer operations folded, as a term of     constructors (`NumLeanADKernel/Site/Pattern.lean`)."
  let stmt ← stmt
  let some (_, lhs, rhs) := stmt.eq? | return none
  unless Lean.Kernel.isDefEqGuarded (← getEnv) {} lhs rhs do
    -- a function of a staged index (`Expr.vofFn`): the fold of its entries is not the fold under its binder
    trace[NumLeanAD.kernelSite] "{name}: not the transformed program by definition; the site goes on with the \
      transformations as they are"
    return none
  addDecl (.thmDecl { name := eqName, levelParams := [], type := stmt, value := ← mkEqRefl rhs })
  addDocStringCore eqName s!"The program of `{name}` is the transformed program of the kernel of the site, by     evaluation."
  return some (Kc, Lean.mkConst eqName)

/-- A right-nested tuple that ends in `()`. -/
def mkTuple (es : Array Expr) : MetaM Expr := do
  es.foldrM (fun e acc => mkAppM ``Prod.mk #[e, acc]) (mkConst ``Unit.unit)

/-- The pattern of a kind, as a term over the signature `B` (`nm`: the number of items, `m`: the extent of the
second axis, each an `IntExpr B`). -/
partial def kindPat (B nm m kind : Expr) : MetaM Expr := do
  if kind.isAppOfArity ``NumLean.KernelLang.ReadKind.app 2 then
    mkAppM ``NumLean.KernelLang.AccessPattern.append
      #[← kindPat B nm m (kind.getArg! 0), ← kindPat B nm m (kind.getArg! 1)]
  else if kind.isConstOf ``NumLean.KernelLang.ReadKind.own then
    mkAppM ``NumLean.KernelLang.AccessPattern.identity #[B]
  else if kind.isConstOf ``NumLean.KernelLang.ReadKind.scalar then
    mkAppM ``NumLean.KernelLang.AccessPattern.broadcast #[B, nm]
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.axisFst then
    mkAppM ``NumLean.KernelLang.AccessPattern.axisFst #[B, kind.appArg!, m]
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.axisSnd then
    mkAppM ``NumLean.KernelLang.AccessPattern.axisSnd #[B, kind.appArg!, nm, m]
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.offset then
    mkAppM ``NumLean.KernelLang.AccessPattern.offset #[B, kind.appArg!, nm]
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.fixed then
    mkAppM ``NumLean.KernelLang.AccessPattern.broadcastN #[B, kind.appArg!, nm]
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.shift then
    mkAppM ``NumLean.KernelLang.AccessPattern.shift1 #[B, kind.getArg! 0, nm]
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.shiftFst then
    mkAppM ``NumLean.KernelLang.AccessPattern.shiftFst #[B, kind.getArg! 0, m, nm]
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.shiftSnd then
    mkAppM ``NumLean.KernelLang.AccessPattern.shiftSnd #[B, kind.getArg! 0, m]
  else if kind.isAppOfArity ``NumLean.KernelLang.ReadKind.shiftGrid 6 then
    mkAppM ``NumLean.KernelLang.AccessPattern.shiftGrid #[B, kind.getArg! 0, kind.getArg! 3, m, nm]
  else
    mkAppM ``NumLean.KernelLang.AccessPattern.block #[B, kind.appArg!]

/-- The proof that the pattern of a kind computes its relation, in a context: between the index type of the site
and the entries of the tensor (`Computes.onIndex`); for the kinds of a tensor read in several ways, the proofs
side by side (`AccessPattern.Lemmas.append_computes`). -/
partial def kindComputesAt (kind : Expr) : TermElabM Term := do
  if kind.isAppOfArity ``NumLean.KernelLang.ReadKind.app 2 then
    `(NumLean.KernelLang.AccessPattern.Lemmas.append_computes $(← kindComputesAt (kind.getArg! 0))
        $(← kindComputesAt (kind.getArg! 1)))
  else if kind.isConstOf ``NumLean.KernelLang.ReadKind.own then
    `(NumLean.KernelLang.AccessPattern.Lemmas.Computes.onIndex
        (NumLean.KernelLang.AccessPattern.Lemmas.identity_computes Fin.val _) _ _ rfl rfl)
  else if kind.isConstOf ``NumLean.KernelLang.ReadKind.scalar then
    `(NumLean.KernelLang.AccessPattern.Lemmas.broadcast_computes_toFin _ _ _ (fun _ => rfl))
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.fixed then
    `(NumLean.KernelLang.AccessPattern.Lemmas.Computes.onIndex
        (NumLean.KernelLang.AccessPattern.Lemmas.broadcastN_computes _ _ _ _ (fun _ => rfl)) _ _ rfl rfl)
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.shift then
    `(NumLean.KernelLang.AccessPattern.Lemmas.Computes.onIndex
        (NumLean.KernelLang.AccessPattern.Lemmas.shift1_computes _ _ _ _ (fun _ => rfl)) _ _ rfl rfl)
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.shiftFst then
    `(NumLean.KernelLang.AccessPattern.Lemmas.Computes.onIndex
        (NumLean.KernelLang.AccessPattern.Lemmas.shiftFst_computes _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl))
        _ _ rfl rfl)
  else if kind.isAppOfArity ``NumLean.KernelLang.ReadKind.shiftGrid 6 then
    `(NumLean.KernelLang.AccessPattern.Lemmas.Computes.onIndex
        (NumLean.KernelLang.AccessPattern.Lemmas.shiftGrid_computes _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl))
        _ _ rfl rfl)
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.shiftSnd then
    `(NumLean.KernelLang.AccessPattern.Lemmas.Computes.onIndex
        (NumLean.KernelLang.AccessPattern.Lemmas.shiftSnd_computes _ _ _ _ _ (fun _ => rfl)) _ _ rfl rfl)
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.axisFst then
    `(NumLean.KernelLang.AccessPattern.Lemmas.Computes.onIndex
        (NumLean.KernelLang.AccessPattern.Lemmas.axisFst_computes _ _ _ _ _ (fun _ => rfl)) _ _ rfl
        (by first | rfl | exact (Nat.mul_one _).symm | ring))
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.offset then
    `(NumLean.KernelLang.AccessPattern.Lemmas.Computes.onIndex
        (NumLean.KernelLang.AccessPattern.Lemmas.offset_computes _ _ _ _ (by omega) _ (fun _ => rfl)) _ _ rfl rfl)
  else if kind.isAppOf ``NumLean.KernelLang.ReadKind.axisSnd then
    `(NumLean.KernelLang.AccessPattern.Lemmas.Computes.onIndex
        (NumLean.KernelLang.AccessPattern.Lemmas.axisSnd_computes _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)) _ _ rfl
        (by first | rfl | exact (Nat.mul_one _).symm | ring))
  else
    `(NumLean.KernelLang.AccessPattern.Lemmas.Computes.onIndex
        (NumLean.KernelLang.AccessPattern.Lemmas.block_computes _ _ _) _ _ rfl (by first | rfl | ring))

/-- The proof that the pattern of a kind computes its relation, for `(computes := …)` of `kernel_rev`: at every
work item and all extents. -/
def kindComputes (kind : Expr) : TermElabM Term := do
  `(fun _ _ => $(← kindComputesAt kind))

/-- The extent of the second axis of a launch with the shape `sh` (`1` with one axis): the second entry of
`sh.toList`, as it is written in the shape. -/
def secondExtent (sh : Expr) : MetaM Expr := do
  let l ← whnfD (← mkAppM ``NumLean.HTuple.toList #[sh])
  if l.isAppOfArity ``List.cons 3 then
    let l' ← whnfD l.appArg!
    if l'.isAppOfArity ``List.cons 3 then return l'.appFn!.appArg!
  return mkNatLit 1

/-- What `patternLaunch?` is given: the kernel of the site, its launch `ElemKernel.launch K params ins gdims m`
(`prefixArgs`: the arguments before the kernel), the index type of the site, and the arguments of the launch of
the site as `Site/Lift.lean` makes them (`decls`: name and type; the first `np` are the parameters). -/
structure PatternInput where
  K : Expr
  params : Expr
  ins : Expr
  bEntries : Array Expr
  prefixArgs : Array Expr
  /-- `Tensor.reindex (ElemKernel.launch …) rfl`, the launch of the site. -/
  rhs : Expr
  /-- The index type of the site with its instances: `J nJ [IndexType J nJ] q sh [TensorIndexType J nJ q sh]`. -/
  jArgs : Array Expr
  decls : Array (Name × Expr)
  /-- The arguments of the launch at the site. -/
  actuals : Array Expr
  np : Nat
  /-- For every parameter: whether it is active (a real scalar). -/
  activeParams : Array Bool
  /-- For every buffer: whether it is active. -/
  activeBufs : Array Bool
  /-- The names of the active arguments. -/
  active : Array Name
  /-- A right-nested tuple with its entries replaced, by position. -/
  rebuild : Expr → Array Expr → Expr
  /-- The body of the kernel in which the reads are looked at, when it is not the body of `K` as it evaluates:
  the body with the literals of the site written in, its loops unrolled and its integer operations on literals
  evaluated, for a `K` that is `((k.lits L).unroll).cfold` (`siteLits`, `siteUnroll?`). -/
  view? : Option Expr := none
  /-- The parameters that are literals at the site (`siteLits`): not arguments of the launch. -/
  lits : Array Nat := #[]

/-- **The launch of a site through access patterns, with reverse rules in the active buffers**: the name of the
launch, of the theorem that it is the launch of the kernel of the site, and which of the arguments `decls` are
arguments of the launch (the parameter of the extent is not: it is the extent of the site; a parameter that is a
literal at the site is not); `none` when the
reads are not recognised or a step fails. -/
def patternLaunch? (launch : Name) (inp : PatternInput) : TermElabM (Option (Name × Name × Array Nat)) := do
  let tag := inp.active.foldl (fun s a => s ++ a.toString) "reads_"
  let name := launch.getPrefix ++ Name.mkSimple tag
  let eqName := name ++ `eq_launch
  let body ← whnfD (← mkAppM ``NumLean.KernelLang.ElemKernel.body #[inp.K])
  -- the program in which the reads are looked at (what is read off it is checked on `body`, by evaluation)
  let view := inp.view?.getD body
  -- a parameter that holds an extent is not an argument of the launch: it is the extent of the site. Neither is
  -- one that is a literal at the site, nor one that holds the number of items (the bound of a read under a guard)
  let dims ← dimPairs view
  let items ← itemParams view
  let isDim (i : Nat) : Bool := dims.any (·.1 == i) || inp.lits.contains i || items.contains i
  let bound := (Array.range inp.decls.size).filter fun i => !isDim i
  let sig ← mkAppM ``NumLean.KernelLang.ElemKernel.sig #[inp.K]
  let pTysE ← mkAppM ``NumLean.KernelLang.Sig.params #[sig]
  let bTys ← listEntries (← mkAppM ``NumLean.KernelLang.Sig.bufs #[sig])
  let dpE ← mkListLit (← mkAppM ``Prod #[Lean.mkConst ``Nat, Lean.mkConst ``Nat])
    (← dims.mapM fun (p, s) => mkAppM ``Prod.mk #[mkNatLit p, mkNatLit s]).toList
  -- the arguments of the launch: the variables `ys` of its binders, and the extent at its place
  let declsB := bound.map fun i => inp.decls[i]!
  let full (ys : Array Expr) : Array Expr := Id.run do
    let mut xs : Array Expr := #[]
    let mut k := 0
    for i in [0:inp.decls.size] do
      if isDim i then xs := xs.push inp.actuals[i]!
      else
        xs := xs.push ys[k]!
        k := k + 1
    return xs
  let tyE := Lean.mkConst ``NumLean.KernelLang.Ty
  -- the inputs: the active parameters (scalars), then the active buffers with the kinds of their reads; the
  -- kept buffers
  let pTys ← whnfD pTysE
  let pTyEs ← listEntries pTys
  let nAP := (inp.activeParams.filter id).size
  let mut kinds : Array Expr := Array.replicate nAP (Lean.mkConst ``NumLean.KernelLang.ReadKind.scalar)
  let mut keptTys : Array Expr := #[]
  -- an active buffer is one input, with the kinds of its reads
  for h : j in [0:bTys.size] do
    if inp.activeBufs[j]! then
      -- the number of entries of the tensor, when it is a numeral: a read at a literal is one of its entries
      let size? ← do
        let ty ← whnfR inp.decls[inp.np + j]!.2
        if ty.isAppOf ``NumLean.Tensor && ty.getAppNumArgs > 5 then natLit? (ty.getArg! 5) else pure none
      let some ks ← readKinds? dims view j size?
        | trace[NumLeanAD.kernelSite] "{name}: a read of the buffer {j} is not at the index of the work item, \
            in its row, along an axis or at a fixed distance after the item (`ReadKind`)"
          return none
      -- a tensor with other entries than the launch, read at `gid`: the offset `0`
      let ks ← do
        let ty ← whnfR inp.decls[inp.np + j]!.2
        if ks.any (·.isConstOf ``NumLean.KernelLang.ReadKind.own) && ty.isAppOf ``NumLean.Tensor
            && dims.isEmpty && !(← isDefEq (ty.getArg! 5) inp.jArgs[1]!) then
          pure (ownAsOffset ks)
        else pure ks
      -- its kinds side by side (`ReadKind.app`): the slots of the first, then those of the next, …
      kinds := kinds.push
        (ks.pop.foldr (fun κ acc => mkApp2 (Lean.mkConst ``NumLean.KernelLang.ReadKind.app) κ acc) ks.back!)
    else keptTys := keptTys.push bTys[j]
  -- the names of the inputs: the active arguments
  let mut named : Array Name := #[]
  for i in [0:inp.decls.size] do
    if (i < inp.np && inp.activeParams[i]!) || (i ≥ inp.np && inp.activeBufs[i - inp.np]!) then
      named := named.push inp.decls[i]!.1
  let suffix := Name.mkSimple (named.foldl (fun s a => s ++ a.toString) "arg_")
  let revRule := name ++ suffix ++ `HasRevFDeriv_rule
  if (← getEnv).contains revRule && (← getEnv).contains eqName then return some (name, eqName, bound)
  if (← getEnv).contains name then
    trace[NumLeanAD.kernelSite] "{name} exists without its rules"
    return none
  let P ← mkListLit tyE keptTys.toList
  let kindsE ← mkListLit (mkConst ``NumLean.KernelLang.ReadKind) kinds.toList
  -- the role of every buffer: `Var.cons r₀ (Var.cons r₁ … (fun v => nomatch v))`
  let motive := mkApp (mkConst ``NumLean.KernelLang.BufRole) P
  let listFrom (tys : Array Expr) (i : Nat) : MetaM Expr := mkListLit tyE (tys.extract i tys.size).toList
  let mkVar (tys : Array Expr) (i : Nat) : MetaM Expr := do
    let mut v ← mkAppOptM ``NumLean.KernelLang.Var.here #[tys[i]!, ← listFrom tys (i + 1)]
    for m' in [0:i] do
      let m := i - 1 - m'
      v ← mkAppOptM ``NumLean.KernelLang.Var.there #[tys[i]!, tys[m]!, ← listFrom tys (m + 1), v]
    return v
  let nilTy ← withLocalDecl `τ .implicit tyE fun τ => do
    mkForallFVars #[τ] (← mkArrow (← mkAppM ``NumLean.KernelLang.Var #[← mkListLit tyE [], τ]) (mkApp motive τ))
  let mut role ← withoutErrToSorry (elabTermEnsuringType (← `(fun {_} v => nomatch v)) nilTy)
  synthesizeSyntheticMVarsNoPostponing
  role ← instantiateMVars role
  -- the role of every parameter
  let pmotive := Lean.mkConst ``NumLean.KernelLang.ParamRole
  let pnilTy ← withLocalDecl `τ .implicit tyE fun τ => do
    mkForallFVars #[τ] (← mkArrow (← mkAppM ``NumLean.KernelLang.Var #[← mkListLit tyE [], τ]) (mkApp pmotive τ))
  let mut prole ← withoutErrToSorry (elabTermEnsuringType (← `(fun {_} v => nomatch v)) pnilTy)
  synthesizeSyntheticMVarsNoPostponing
  prole ← instantiateMVars prole
  let mut ap := nAP
  for i' in [0:pTyEs.size] do
    let i := pTyEs.size - 1 - i'
    let r ←
      if inp.activeParams[i]! then
        ap := ap - 1
        pure (mkApp (Lean.mkConst ``NumLean.KernelLang.ParamRole.input) (mkNatLit ap))
      else pure (mkApp (Lean.mkConst ``NumLean.KernelLang.ParamRole.keep) pTyEs[i]!)
    prole ← mkAppOptM ``NumLean.KernelLang.Var.cons #[pTyEs[i]!, ← listFrom pTyEs (i + 1), pmotive, r, prole]
  let mut a := kinds.size
  let mut kept := keptTys.size
  for j' in [0:bTys.size] do
    let j := bTys.size - 1 - j'
    let r ←
      if inp.activeBufs[j]! then
        a := a - 1
        mkAppOptM ``NumLean.KernelLang.BufRole.input #[P, mkNatLit a]
      else
        kept := kept - 1
        mkAppOptM ``NumLean.KernelLang.BufRole.keep #[P, bTys[j]!, ← mkVar keptTys kept]
    role ← mkAppOptM ``NumLean.KernelLang.Var.cons #[bTys[j]!, ← listFrom bTys (j + 1), motive, r, role]
  -- the check of the traversal, by evaluation
  let abs ← mkAppM ``NumLean.KernelLang.siteAbs #[inp.K, P, kindsE, dpE, role, prole]
  let okE ← mkAppM ``NumLean.KernelLang.Body.absOk #[abs, body]
  unless (← whnfD okE).isConstOf ``Bool.true do
    trace[NumLeanAD.kernelSite] "{name}: the program reads an active buffer in a way that is not of the kind \
      of its first read ({kinds}), or looks at its length"
    return none
  let hok ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq okE (mkConst ``Bool.true))
  -- the pattern kernel: a closed literal
  let intTy := Lean.mkConst ``NumLean.KernelLang.Ty.int
  let pTysK ← mkListLit tyE (intTy :: intTy :: pTyEs.toList)
  let B := mkApp3 (mkConst ``NumLean.KernelLang.Sig.mk) pTysK P (← mkListLit tyE [])
  let fn ← absNF (← mkAppM ``NumLean.KernelLang.Body.abs #[abs, body])
  -- the number of items and the extent of the second axis: the first two parameters of the pattern kernel
  let intExpr (stx : Term) : TermElabM Expr := do
    let e ← withoutErrToSorry (elabTermEnsuringType stx (← mkAppM ``NumLean.KernelLang.IntExpr #[B]))
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let nmE ← intExpr (← `(fun {_} => NumLean.KernelLang.Expr.param NumLean.KernelLang.Var.here))
  let mE ← intExpr (← `(fun {_} => NumLean.KernelLang.Expr.param
    (NumLean.KernelLang.Var.there NumLean.KernelLang.Var.here)))
  let pats ← kinds.mapM fun κ => kindPat B nmE mE κ
  let patsE ← mkListLit (← mkAppM ``NumLean.KernelLang.AccessPattern #[B]) pats.toList
  let PK₀ ← mkAppM ``NumLean.KernelLang.PatternKernel.ofReal #[pTysK, P, patsE, fn]
  let PK₀ ← instantiateMVars PK₀
  if PK₀.hasFVar || PK₀.hasMVar then
    trace[NumLeanAD.kernelSite] "{name}: the pattern kernel is not a closed term"
    return none
  let kName := name ++ `kernel
  addAndCompile (.defnDecl {
    name := kName, levelParams := [], type := mkConst ``NumLean.KernelLang.PatternKernel, value := PK₀
    hints := .regular (getMaxHeight (← getEnv) PK₀ + 1), safety := .safe })
  addDocStringCore kName s!"The kernel of the site `{launch.getPrefix}` as access patterns and a local \
    function (`PatternKernel.ofSite`): the reads of `{inp.active.toList}` are slots \
    (`NumLeanADKernel/Site/Pattern.lean`)."
  let PK := Lean.mkConst kName
  -- the launch
  let J := inp.jArgs[0]!
  let nJ := inp.jArgs[1]!
  let nb := bTys.size
  let R := inp.prefixArgs[0]!
  let scalarTy ← withoutErrToSorry (elabType (← `(NumLean.Tensor $(← exprToSyntax R) (Fin 1))))
  synthesizeSyntheticMVarsNoPostponing
  let scalarTy ← instantiateMVars scalarTy
  let mItems ← mkAppOptM ``Nat.cast #[Lean.mkConst ``Int, none, nJ]
  let mSecond ← mkAppOptM ``Nat.cast #[Lean.mkConst ``Int, none, ← secondExtent inp.jArgs[4]!]
  -- the arguments of the pattern kernel, from the arguments `xs` of the launch of the site (all of them), where
  -- `ts[i]` is the tensor with one entry of the active parameter `i`: the parameters (the number of items, and
  -- the extent of the second axis, and zero at an active parameter, which the local function does not read), the
  -- kept buffers, the inputs
  let mkArgs (xs : Array Expr) (ts : Array Expr) : MetaM (Expr × Expr × Expr × Expr) := do
    let zero ← mkAppOptM ``OfNat.ofNat #[R, mkRawNatLit 0, none]
    let psK := (Array.range inp.np).map fun i => if inp.activeParams[i]! then zero else xs[i]!
    let paramsK ← mkAppM ``Prod.mk #[mItems, ← mkAppM ``Prod.mk #[mSecond, inp.rebuild inp.params psK]]
    let bs' := (inp.bEntries.zip (xs.extract inp.np xs.size)).map fun (b, x) =>
      if b.isAppOf ``NumLean.KernelLang.AnyBuf.ofTensor then mkApp b.appFn! x else x
    let ins' := inp.rebuild inp.ins bs'
    let mut keptBs : Array Expr := #[]
    let mut acts : Array Expr := #[]
    for i in [0:inp.np] do
      if inp.activeParams[i]! then acts := acts.push (← mkAppM ``NumLean.KernelLang.AnyBuf.ofTensor #[ts[i]!])
    for j in [0:nb] do
      if inp.activeBufs[j]! then acts := acts.push bs'[j]!
      else keptBs := keptBs.push bs'[j]!
    return (paramsK, ins', ← mkTuple keptBs, ← mkTuple acts)
  -- the binders of the launch: an active parameter is a tensor with one entry
  let declsL := bound.map fun i =>
    if i < inp.np && inp.activeParams[i]! then (inp.decls[i]!.1, scalarTy) else inp.decls[i]!
  -- `KernelOps R` is a binder of the launch: against the instance of a model, the unifier would unfold the
  -- launches of the rules down to the semantics of the program
  let koTy ← inferType inp.prefixArgs[7]!
  let value ← withLocalDecl `inst .instImplicit koTy fun ko => withLocalDeclsDND declsL fun zs => do
    let xs := full zs
    let (paramsK, _, insP, xsT) ← mkArgs xs xs
    let hout ← mkAppM ``Nat.mul_one #[nJ]
    -- the kernel object of the launch: a closed term, which the compiled code builds once
    let obj ← mkAppM ``NumLean.KernelLang.ElemKernel.toKernel #[← mkAppM ``NumLean.KernelLang.PatternKernel.forward #[PK]]
    let app ← mkAppOptM ``NumLean.KernelLang.PatternKernel.run
      (((inp.prefixArgs.set! 7 ko).map some) ++ #[some PK, some paramsK, some insP, some xsT] ++ (inp.jArgs.map some)
        ++ #[some J, some nJ, some inp.jArgs[2]!, some hout, some obj, some (← mkEqRefl obj)])
    mkLambdaFVars (#[ko] ++ zs) (← instantiateMVars app)
  let value ← instantiateMVars value
  if value.hasMVar then
    trace[NumLeanAD.kernelSite] "{name}: the launch has metavariables{indentExpr value}"
    return none
  let cl ← Closure.mkValueTypeClosure (← inferType value) value (zetaDelta := false)
  addAndCompile (.defnDecl {
    name, levelParams := cl.levelParams.toList, type := cl.type, value := cl.value
    hints := .regular (getMaxHeight (← getEnv) cl.value + 1), safety := .safe })
  addDocStringCore name s!"The launch of the kernel site `{launch.getPrefix}` through access patterns: the \
    forward launch of `{kName}`, with the arguments of `{launch}` (`NumLeanADKernel/Site/Pattern.lean`)."
  -- it is the launch of the kernel of the site
  let (thmType, thmValue) ← withLocalDecl `inst .instImplicit koTy fun ko => withLocalDeclsDND declsB fun ys => do
    let pre := inp.prefixArgs.set! 7 ko
    let xs := full ys
    -- the launch at the tensors with one entry of the active parameters
    let ts ← xs.mapIdxM fun i x => do
      if i < inp.np && inp.activeParams[i]! then
        let t ← withoutErrToSorry (elabTermEnsuringType
          (← `(NumLean.Tensor.replicate $(← exprToSyntax x))) scalarTy)
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars t
      else pure x
    let params' := inp.rebuild inp.params (xs.extract 0 inp.np)
    let (paramsK, ins', insP, xsT) ← mkArgs xs ts
    let lhs := mkAppN (mkAppN (mkConst name cl.levelArgs.toList) cl.exprArgs)
      (#[ko] ++ bound.map fun i => ts[i]!)
    -- the launch of the site at the arguments
    let la := inp.rhs.appFn!.appArg!.getAppArgs
    let launch' := mkAppN inp.rhs.appFn!.appArg!.getAppFn (pre ++ #[inp.K, params', ins', la[11]!, la[12]!])
    let rhs' := mkApp2 inp.rhs.appFn!.appFn! launch' inp.rhs.appArg!
    let stmt ← mkEq lhs rhs'
    -- the theorem up to the proof that the buffers are where their roles say, whose statement is read off it
    let thmArgs := (pre.map some) ++ #[some inp.K, some P, some kindsE, some dpE, some role, some prole, some hok,
      some mItems, some mSecond, some params', some paramsK.appArg!.appArg!, some ins', some insP, some xsT]
    let partialApp ← mkAppOptM ``NumLean.KernelLang.PatternKernel.Lemmas.ofSite_run thmArgs
    let .forallE _ holdsTy _ _ ← whnf (← inferType partialApp)
      | throwError "kernel site: `ofSite_run` has no hypothesis on the buffers"
    let hrole ← withoutErrToSorry (elabTermEnsuringType (← `(by site_roles)) holdsTy)
    synthesizeSyntheticMVarsNoPostponing
    let hrole ← instantiateMVars hrole
    -- up to the proof that the parameters are where their roles say
    let partialApp ← mkAppOptM ``NumLean.KernelLang.PatternKernel.Lemmas.ofSite_run (thmArgs.push (some hrole))
    let .forallE _ pholdsTy _ _ ← whnf (← inferType partialApp)
      | throwError "kernel site: `ofSite_run` has no hypothesis on the parameters"
    let scalars ← ((Array.range inp.np).filter (inp.activeParams[·]!)).mapM fun i => exprToSyntax xs[i]!
    let hprole ← withoutErrToSorry (elabTermEnsuringType (← liftMacroM (siteParams scalars)) pholdsTy)
    synthesizeSyntheticMVarsNoPostponing
    let hprole ← instantiateMVars hprole
    -- and up to the proof that the parameter of the extent holds the extent
    let partialApp ← mkAppOptM ``NumLean.KernelLang.PatternKernel.Lemmas.ofSite_run
      (thmArgs ++ #[some hrole, some hprole] ++ (inp.jArgs.map some))
    let .forallE _ dimTy _ _ ← whnf (← inferType partialApp)
      | throwError "kernel site: `ofSite_run` has no hypothesis on the extent"
    let hdim ← withoutErrToSorry (elabTermEnsuringType (← `(by site_dim)) dimTy)
    synthesizeSyntheticMVarsNoPostponing
    -- and that the second parameter holds the extent of the second axis: by evaluation of the shape
    let partialApp := mkApp2 partialApp (← instantiateMVars hdim) (← mkEqRefl mSecond)
    -- and that the parameter that bounds a read under a guard holds the number of items
    let .forallE _ itemsTy _ _ ← whnf (← inferType partialApp)
      | throwError "kernel site: `ofSite_run` has no hypothesis on the number of items"
    let hitems ← withoutErrToSorry (elabTermEnsuringType (← `(by site_items)) itemsTy)
    synthesizeSyntheticMVarsNoPostponing
    let proof := mkApp partialApp (← instantiateMVars hitems)
    let proof ← mkExpectedTypeHint (← instantiateMVars proof) stmt
    return (← mkForallFVars (#[ko] ++ ys) stmt, ← mkLambdaFVars (#[ko] ++ ys) proof)
  let thmType ← instantiateMVars thmType
  let thmValue ← instantiateMVars thmValue
  if thmValue.hasSorry || thmValue.hasMVar then
    trace[NumLeanAD.kernelSite] "{name}: no proof that it is the launch of the site"
    return none
  let clT ← Closure.mkValueTypeClosure thmType thmValue (zetaDelta := false)
  addDecl (.thmDecl { name := eqName, levelParams := clT.levelParams.toList, type := clT.type, value := clT.value })
  addDocStringCore eqName s!"`{name}` is the launch of the kernel of the site `{launch.getPrefix}` \
    (`PatternKernel.Lemmas.ofSite_run`)."
  -- the rules
  let computes ← kinds.mapM kindComputes
  let allOwn := kinds.all (·.isConstOf ``NumLean.KernelLang.ReadKind.own)
  withLCtx {} {} <| withConfig (fun _ => {}) <| withDefault <|
    elabKernelPattern name named computes (rev := true) (adjoint? := if allOwn then some `one else none)
  unless (← getEnv).contains revRule do
    trace[NumLeanAD.kernelSite] "{name}: `kernel_rev` made no rule {revRule}"
    return none
  return some (name, eqName, bound)

end NumLeanADKernel.Site
