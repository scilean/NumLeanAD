/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean

/-!
# Rule compilation

A rule `thm : ∀ args, R K (fun x => body) out` of a relation `R` is compiled once: its kind, a
`Sym.Pattern` over the function **body**, the plan that says where each argument of `thm` comes
from after a match, and the raw function and output of the conclusion (pattern preprocessing
zeta-reduces; the templates keep their lets).

The pattern is matched against a *key* (`mkKey`), not against the body alone. The key of an open
body `c t₁ … tₙ` has the body and one entry for each argument that depends on the bound variable:
the argument, the prefix `@R K _ X _ _ Y _ _` of the type of its proof `h : R K F F'`, and the
instance arguments of that prefix once more as ordinary arguments. In a `fn` rule the arguments
`fᵢ x` are slot variables `aᵢ`, whose entry has the prefix of the premise `hfᵢ`; in a `simple`
rule the entry of `x` has the prefix of a proof whose codomain is the rule's domain.

The stock matcher assigns a variable in an instance position only where the pattern is a bare
variable; anything else goes to `isDefEqI`, and what is left unassigned is synthesized. So the
pattern gets a fresh variable (a *hole*) for every other instance argument, for every proof
argument with free variables (a `Prop` hypothesis of the rule occurring inside an instance) and
for every universe level that is not `u + k`, and a rule is `fn` or `simple` only if the rest
still determines all its variables and universe parameters. A variable that occurs only inside
such an instance
(`Prod.normedAddCommGroup X Y iX iY` for `Prod.snd`) is read off the entry's ordinary copy. A match
then creates no metavariable, synthesizes no instance and calls no `Meta.isDefEq`; that a hole
agrees with the instance the rule states is left to the final kernel check.
-/

public section

namespace NumLeanAD.DataSynth

open Lean Meta

/-- `Key body slots`: the term a rule pattern is matched against; `slots` is a list of `Key.slot`
ending in `True`. The parameter types are type variables, so the matcher treats no argument as an
instance. `_cod`: the instance arguments of the conclusion's codomain as `Key.inst`s, `True` unless the
rule's pattern copies one of them (`Rule.hasCod`). -/
def Key.{u} {α : Sort u} (_body : α) (_slots : Prop) (_cod : Prop) : Prop := True

/-- The entry of an argument `a`: the prefix `pre` of the type of its proof and the instance
arguments of `pre` as a list of `Key.inst` ending in `True`. -/
def Key.slot.{u, v} {α : Sort u} {β : Sort v} (_a : α) (_pre : β) (_insts _rest : Prop) : Prop :=
  True

/-- An instance as an ordinary argument, where the matcher sees its structure. -/
def Key.inst.{u} {α : Sort u} (_i : α) (_rest : Prop) : Prop := True

/-- A relation `R … f f'`: `nargs` arguments, the function and the output are the last two. -/
structure RelDecl where
  name : Name
  nargs : Nat
  fnArg : Nat
  outArg : Nat
  deriving Inhabited, Repr

/-- The positions of the instance arguments in the prefix `@R K _ X _ _ Y _ _`. -/
def RelDecl.instArgs (rel : RelDecl) : MetaM (Array Nat) := do
  let some info ← Sym.mkProofInstInfo? rel.name | return #[]
  return (Array.range (rel.nargs - 2)).filter fun i => info.argsInfo[i]?.any (·.isInstance)

/-- The positions of the instance arguments of the codomain `Y` in the prefix `@R K _ X _ _ Y _ _`
(those whose type mentions `Y`). -/
def RelDecl.codInstArgs (rel : RelDecl) : MetaM (Array Nat) := do
  let insts ← rel.instArgs
  let sig ← getConstInfo rel.name
  forallBoundedTelescope sig.type rel.nargs fun ys _ => do
    let .forallE _ _ Y _ ← inferType ys[rel.fnArg]! | return #[]
    let some iY := ys.idxOf? Y | return #[]
    insts.filterM fun q => return (← inferType ys[q]!).containsFVar ys[iY]!.fvarId!

inductive RuleKind where
  /-- `fun x => x` -/
  | id
  /-- `fun x => c` for an argument `c` -/
  | const
  /-- `fun x => f (g x)` -/
  | comp
  /-- `fun x => let y := g x; f y x` -/
  | letE
  /-- `fun x => c … (fᵢ x) …` with a premise `hfᵢ : R K fᵢ fᵢ'` for every `fᵢ` -/
  | fn
  /-- `fun x => c … x …` without function arguments; applied through the `comp` rule -/
  | simple
  /-- `fun x i₁ … iₖ => f x i₁ … iₖ` for an argument `f`, with a premise `∀ i₁ … iₖ,
  R K (fun x => f x i₁ … iₖ) (f' i₁ … iₖ)` under binders (`HasFwdFDeriv.pi_rule`) -/
  | pi
  /-- a bare function argument `f` with `hf : f = fun x => g (p₁ x)` (SciLean's `proj_rule`); the
  engine instantiates it by the names of the argument positions `f g p₁ p₂ q hg` -/
  | proj
  /-- a bare function argument `f` whose only premise is `h : S K f f'` of a sibling relation `S`
  (`HasRevFDerivUpdate.toHasRevFDeriv`); `slotRels := #[S]` -/
  | conv
  /-- anything else; stored and never selected -/
  | other
  deriving Inhabited, BEq, Repr

/-- Where an argument of the theorem comes from after a match. -/
inductive ArgSource where
  /-- pattern variable `k` (`MatchUnifyResult.args[k]`) -/
  | var (k : Nat)
  /-- the function, the output and the proof of slot `i` -/
  | slotFn (i : Nat)
  | slotOut (i : Nat)
  | slotProof (i : Nat)
  /-- a hypothesis that is not a premise: a side condition to discharge -/
  | side
  /-- a part of the split of slot `i` (a premise `∀ is, TapeSplit (f' is) c (fP is) (fB is)`), which
  the engine computes from the slot's forced pullback: `k` indexes `splitParts` -/
  | split (i k : Nat)
  deriving Inhabited, BEq, Repr

/-- The parts of a split, in the order of `ArgSource.split`'s index: the tape type, the storage and
its `TapeStack` instance, the forward and backward passes, the proof of the split. -/
def splitParts : Array Name := #[`τ, `S, `inst, `fP, `fB, `hs]

/-- A compiled rule. `head`, `pattern`, `args`, `numSlots`, `slotRels`, `slotBinders`,
`slotPacked`, `slotFirst` and `entries` are set for `fn` and `simple`. The pattern variables are
the arguments of the theorem with the source `var`, then the slot variables `a₀ a₁ …` (`fn`) or `x`
(`simple`), then the holes. A rule compiled from a local hypothesis has `thm` the hypothesis,
`thmName` its `FVarId`'s name and no level parameters; the free variables of its type stay
constants of the pattern. -/
structure Rule where
  thmName : Name
  /-- The proof term: `.const thmName` at the level parameters (instantiate with
  `levelParams`), or the hypothesis. -/
  thm : Expr
  /-- The type of `thm`, so that the engine needs no `getConstInfo`. -/
  type : Expr
  relName : Name
  prio : Nat := 1000
  kind : RuleKind := .other
  /-- Whether the pattern copies an instance argument of the conclusion's codomain (a `Tensor`
  class that occurs nowhere else in the rule): the target key then carries the codomain's
  instances (`mkKey`'s `cod`, synthesized on the target side). -/
  hasCod : Bool := false
  /-- The head constant of the body (`fn`, `simple`). -/
  head : Name := .anonymous
  /-- The universe parameters of the theorem; `pattern.levelParams` starts with their images, so
  the first `levelParams.length` levels of a match instantiate `thmName`, `fn` and `out`. -/
  levelParams : List Name
  pattern : Sym.Pattern := default
  /-- One entry per argument of the theorem. -/
  args : Array ArgSource := #[]
  /-- The number of `var` sources: `var k` is pattern variable `k`, for `k < numVars`. -/
  numVars : Nat := 0
  numSlots : Nat := 0
  /-- The relation of each slot's premise (one per slot; for `conv` the relation `S` of its
  premise). Every premise of a forward rule is of the rule's own relation. -/
  slotRels : Array Name := #[]
  /-- The number of binders of each slot's premise `∀ i₁ … iₖ, S K (fun x => f x i₁ … iₖ) (f' i₁ … iₖ)`
  (`0` for `S K f f'`). The slot variable `aᵢ : ∀ is, Yᵢ` stands for the argument
  `fun i₁ … iₖ => f x i₁ … iₖ` (or `f x`) of the body. -/
  slotBinders : Array Nat := #[]
  /-- Whether each slot's premise is *packed*: `∀ is, S K (fun xa : X × A => f xa.1 xa.2 is) (f' is)`
  with `f : X → A → ∀ is, A` an argument (the fold rules). The slot variable `aᵢ : A → ∀ is, A`
  stands for the argument `f x` (or `fun acc is => f x acc is`) of the body. -/
  slotPacked : Array Bool := #[]
  /-- Whether each slot's premise takes its binders *first*: `∀ is, S K (f is) (f' is)` with
  `f : ∀ is, X → Y` an argument (the `dite` rules, `is` the proof of the condition). The slot
  variable `aᵢ : ∀ is, Y` stands for the argument `fun is => f is x` of the body, and the engine
  instantiates `f` with the family `F : ∀ is, X → Y` of the slot's node as it is. -/
  slotFirst : Array Bool := #[]
  /-- Whether each slot has a split (`ArgSource.split`). -/
  slotSplit : Array Bool := #[]
  /-- One element per entry of the key: its slot (`fn`; `0` for `simple`, where it is `x`) and the
  position of its argument among the arguments of the body. -/
  entries : Array Nat := #[]
  pos : Array Nat := #[]
  /-- The positions of the proof arguments of the body (`getElem`'s validity proof): irrelevant to
  the match (a hole in the pattern), and the engine lets them depend on its variable. -/
  proofArgs : Array Nat := #[]
  /-- The number of arguments of the theorem. -/
  numArgs : Nat
  /-- The conclusion `pre fn out`, raw, over the arguments as loose bvars. -/
  pre : Expr
  fn : Expr
  out : Expr
  deriving Inhabited

/-- A term with its type and the universe level of the type. -/
structure Typed where
  e : Expr
  ty : Expr
  lvl : Level
  deriving Inhabited

def Typed.infer (e : Expr) : MetaM Typed := do
  let ty ← inferType e
  return { e, ty, lvl := ← getLevel ty }

/-- A list of `Key.inst`. -/
def mkInsts (insts : Array Typed) (tail : Expr := mkConst ``True) : Expr :=
  insts.foldr (init := tail) fun i r => mkApp3 (mkConst ``Key.inst [i.lvl]) i.ty i.e r

/-- `Key.slot a pre insts`, to be applied to the rest of the entries. -/
def mkSlotCore (a pre : Typed) (insts : Expr) : Expr :=
  mkApp5 (mkConst ``Key.slot [a.lvl, pre.lvl]) a.ty pre.ty a.e pre.e insts

/-- The entry of the argument `a` of a target; `pre` is the type of its proof without the function
and the output, `instArgs` are `RelDecl.instArgs`. It does not depend on the body: build it once
per variable. -/
def mkSlot (instArgs : Array Nat) (a pre : Expr) : MetaM Expr := do
  let args := pre.getAppArgs
  return mkSlotCore (← Typed.infer a) (← Typed.infer pre)
    (mkInsts (← instArgs.mapM (Typed.infer args[·]!)))

/-- The key of an open body: the body and the entries (`mkSlot`) of its arguments that depend on
the bound variable, in the order of the arguments. Used for the patterns and for the targets. -/
def mkKey (body : Typed) (slots : Array Expr) (cod : Expr := mkConst ``True) : Expr :=
  mkApp4 (mkConst ``Key [body.lvl]) body.ty body.e (slots.foldr (init := mkConst ``True) mkApp) cod

/-! ## Compilation -/

/-- The holes of a pattern under construction and what the matcher will assign structurally. -/
structure Holes where
  fvars : Array Expr := #[]
  types : Array Expr := #[]
  lvls : Array Name := #[]
  seen : FVarIdSet := {}
  seenLvls : NameSet := {}
  infos : NameMap (Option Sym.ProofInstInfo) := {}
  /-- A term the pattern cannot have (a binder, a `let`). -/
  bad : Bool := false

abbrev HoleM := StateRefT Holes MetaM

def newLevel : HoleM Level := do
  let n := Name.mkNum `_hole (← get).lvls.size
  modify fun s => { s with lvls := s.lvls.push n, seenLvls := s.seenLvls.insert n }
  return .param n

def newHole (type : Expr) : HoleM Expr := do
  let x := mkFVar (← mkFreshFVarId)
  modify fun s => { s with fvars := s.fvars.push x, types := s.types.push type }
  return x

/-- `e`, or a hole if `e` is `none`, under a wrapper whose type and level are holes. -/
def wrap (e : Option Expr) : HoleM Typed := do
  let lvl ← newLevel
  let ty ← newHole (.sort lvl)
  return { e := ← e.getDM (newHole ty), ty, lvl }

/-- A level the matcher assigns or compares structurally, else a hole. -/
def fixLevel (u : Level) : HoleM Level := do
  if let .param n := u.getLevelOffset then
    modify fun s => { s with seenLvls := s.seenLvls.insert n }
    return u
  if u.hasParam then newLevel else return u

/-- Replaces by holes the instance arguments that are not bare variables and the levels that are
not `u + k`, and records the variables and levels left in positions the matcher assigns. -/
partial def holeify (e : Expr) : HoleM Expr := do
  match e with
  | .const n us => return .const n (← us.mapM fixLevel)
  | .sort u => return .sort (← fixLevel u)
  | .lit _ => return e
  | .fvar x => modify (fun s => { s with seen := s.seen.insert x }); return e
  | .app .. =>
    let f := e.getAppFn
    let info? ← match f with
      | .const n _ =>
        if let some r := (← get).infos.find? n then pure r else
          let r ← Sym.mkProofInstInfo? n
          modify fun s => { s with infos := s.infos.insert n r }
          pure r
      | _ => pure none
    let mut args := e.getAppArgs
    for i in [0:args.size] do
      let a := args[i]!
      let ai := info?.bind (·.argsInfo[i]?)
      if ai.any (·.isProof) then
        -- a proof (a `Prop` class instance included) is irrelevant to the match; a bare hypothesis
        -- of the rule is read like an instance variable, any other proof is a hole (a closed one
        -- too: the target's proof of the same statement may be another term, `getElem`'s validity
        -- proof after `simp` transported it; proof irrelevance makes the match sound)
        if a.isFVar then discard <| holeify a
        else args := args.set! i (← newHole (← inferType a))
      else if ai.any (·.isInstance) then
        if a.isFVar then discard <| holeify a else args := args.set! i (← newHole (← inferType a))
      else
        args := args.set! i (← holeify a)
    return mkAppN (← holeify f) args
  | .lam .. =>
    -- a function argument (`GetElem.getElem`'s `valid := fun _ _ => True`) is a hole, which the
    -- match assigns; a variable of the rule that occurs only inside it stays unseen
    newHole (← inferType e)
  | .forallE n d b bi =>
    -- a function type (a store `Fin n → α` in a rule's prefix): the domain and the codomain, when
    -- the codomain does not depend on the argument; a dependent one is a hole
    if b.hasLooseBVars then newHole (← inferType e)
    else return .forallE n (← holeify d) (← holeify b) bi
  | _ => modify ({ · with bad := true }); return e

/-- For a `simple` rule with the conclusion `@R K _ D _ _ C _ _ f out`: the prefix
`@R K _ ?X _ _ D _ _` of a proof whose codomain is the rule's domain. The domain and the codomain
positions of `R` are paired through its signature (`f : X → Y`, and the instances of `Y` are those
of `X` with `Y` for `X`); the new domain is holes. -/
def argPrefix (rel : RelDecl) (concl : Expr) : HoleM (Option Expr) := do
  let sig ← getConstInfo rel.name
  let .const _ ls := concl.getAppFn | return none
  let c := concl.getAppArgs
  let m := rel.nargs - 2
  let roles? ← forallBoundedTelescope sig.type rel.nargs fun ys _ => do
    let .forallE _ X Y _ ← inferType ys[rel.fnArg]! | return none
    let (some iX, some iY) := (ys.idxOf? X, ys.idxOf? Y) | return none
    let (.sort uX, .sort uY) := (← inferType X, ← inferType Y) | return none
    let (.param nX, .param nY) := (uX.getLevelOffset, uY.getLevelOffset) | return none
    -- `cod[q] = some p`: `q` is a position of the codomain and `p` its position of the domain
    let mut cod : Array (Option Nat) := (Array.replicate m none).set! iY (some iX)
    let mut ys' := #[Y]
    let mut xs' := #[X]
    let mut lvls : Array (Name × Name) := #[(nX, nY)]
    for q in [0:m] do
      let t ← inferType ys[q]!
      if q == iY then continue
      -- another type of the codomain block (the batch `YI` of vectorized forward mode): the type at
      -- the same offset of the domain block
      if !ys'.any (t.containsFVar ·.fvarId!) then
        let p := q - (iY - iX)
        if let (.sort uq, true) := (t, decide (q > iY)) then
          if let (.sort up, true) := (← inferType ys[p]!, decide (p < iY)) then
            if let (.param nq, .param np) := (uq.getLevelOffset, up.getLevelOffset) then
              cod := cod.set! q (some p)
              ys' := ys'.push ys[q]!
              xs' := xs'.push ys[p]!
              lvls := lvls.push (np, nq)
        continue
      let t := (t.replaceFVars ys' xs').instantiateLevelParams (lvls.map (·.2)).toList
        (lvls.map (.param ·.1)).toList
      let some p ← (Array.range m).findM? (fun p => return (← inferType ys[p]!) == t) | return none
      cod := cod.set! q (some p)
      ys' := ys'.push ys[q]!
      xs' := xs'.push ys[p]!
    return some (cod, lvls.map fun (a, b) => (sig.levelParams.idxOf a, sig.levelParams.idxOf b))
  let some (cod, lpairs) := roles? | return none
  let ls ← ls.mapIdxM fun i l => do
    if let some (lX, _) := lpairs.find? (·.2 == i) then pure ls[lX]!
    else if lpairs.any (·.1 == i) then newLevel else pure l
  let mut ty := sig.type.instantiateLevelParams sig.levelParams ls
  let mut args := #[]
  for q in [0:m] do
    let .forallE _ d b _ := ty | return none
    let arg ← match cod[q]! with
      | some p => pure c[p]!
      | none => if cod.contains (some q) then newHole d else pure c[q]!
    args := args.push arg
    ty := b.instantiate1 arg
  return some (mkAppN (.const rel.name ls) args)

/-- The registered relation `S` that `h` is a proof of (`S … f f'` with `f` and `f'` last), if
any. -/
def premRel? (rels : Name → Option RelDecl) (h : Expr) : MetaM (Option RelDecl) := do
  let t ← inferType h
  let some S := t.getAppFn.constName?.bind rels | return none
  return if t.isAppOfArity S.name S.nargs && S.fnArg + 2 == S.nargs && S.outArg + 1 == S.nargs
    then some S else none

/-- The relation `S` and the number `k` of binders of a premise type `∀ i₁ … iₖ, S … f f'`, with
its conclusion (the loose bvars are the binders). -/
def premBinders? (rels : Name → Option RelDecl) (t : Expr) : Option (RelDecl × Nat × Expr) := do
  let k := t.getNumHeadForalls
  let c := t.getForallBodyMaxDepth k
  let S ← c.getAppFn.constName?.bind rels
  guard (c.isAppOfArity S.name S.nargs && S.fnArg + 2 == S.nargs && S.outArg + 1 == S.nargs)
  return (S, k, c)

/-- The bound variables `i₁ … iₖ` of `k` nested binders, as seen inside the innermost one. -/
def binderVars (k : Nat) : Array Expr := (Array.range k).map fun j => mkBVar (k - 1 - j)

/-- The arguments that make up the split of a slot: for a hypothesis `∀ is, TapeSplit (f' is) c (fP
is) (fB is)` with `f'` the output of a slot (`outs` the outputs' positions), that hypothesis, `fP`,
`fB`, the tape type `τ`, and the `TapeStack τ n S` argument with its storage `S`. Maps each
argument's position to the slot and the index in `splitParts`. -/
def splitArgs (xs : Array Expr) (outs : Array Nat) : MetaM (Std.HashMap Nat (Nat × Nat)) := do
  let mut m : Std.HashMap Nat (Nat × Nat) := {}
  for h : j in [0:xs.size] do
    let t ← inferType xs[j]
    let c := t.getForallBodyMaxDepth t.getNumHeadForalls
    unless c.isAppOfArity `NumLeanAD.TapeSplit 9 do continue
    let (τ, f', fP, fB) := (c.getArg! 3, c.getArg! 5, c.getArg! 7, c.getArg! 8)
    let some i := outs.findIdx? (xs[·]? == some f'.getAppFn) | continue
    let some inst ← xs.findM? fun x => do
        let ty ← inferType x
        return ty.isAppOf `NumLeanAD.TapeStack && ty.getArg! 0 == τ
      | continue
    let S := (← inferType inst).getArg! 2
    let parts := #[τ, S, inst, fP.getAppFn, fB.getAppFn]
    for p in parts, k in [0:parts.size] do
      let some q := xs.idxOf? p | continue
      m := m.insert q (i, k)
    m := m.insert j (i, 5)
  return m

/-- The shape of a premise `∀ i₁ … iₖ, S … fn out` with the function argument `F`. -/
structure PremShape where
  /-- The function argument of the rule. -/
  F : Expr
  /-- `fn = fun xa : X × A => F xa.1 xa.2 i₁ … iₖ` (`Rule.slotPacked`). -/
  packed : Bool := false
  /-- `fn = F i₁ … iₖ` (`Rule.slotFirst`). -/
  bindersFirst : Bool := false
  deriving Inhabited, BEq

/-- `F` of a premise function `fun x => F x i₁ … iₖ` under `k` binders (`F` itself for `k = 0`),
whose conclusion `c` has the function and the output at `S.fnArg`/`S.outArg`; or, *packed*, of
`fun xa : X × A => F xa.1 xa.2 i₁ … iₖ`; or, binders *first*, of `F i₁ … iₖ` (`k > 0`). -/
def premFn? (S : RelDecl) (k : Nat) (c : Expr) : Option PremShape :=
  let fn := c.getArg! S.fnArg
  if k == 0 && fn.isFVar then some { F := fn } else
  match fn with
  | .lam _ _ b _ =>
    let F := b.getAppFn
    -- inside the lambda the premise's binders are shifted by one: `x` is bound variable `0`
    let is := (binderVars k).map (·.liftLooseBVars 0 1)
    if !F.isFVar then none
    else if b == mkAppN F (#[mkBVar 0] ++ is) then some { F }
    else
      let args := b.getAppArgs
      let proj (e : Expr) (n : Name) := e.isAppOfArity n 3 && e.appArg! == mkBVar 0
      if args.size == k + 2 && proj args[0]! ``Prod.fst && proj args[1]! ``Prod.snd
          && args.extract 2 == is then some { F, packed := true } else none
  | _ =>
    let F := fn.getAppFn
    if k > 0 && F.isFVar && fn == mkAppN F (binderVars k) then some { F, bindersFirst := true }
    else none

/-- The information of a premise `h : ∀ i₁ … iₖ, S … F F'` of a rule: its relation, its number of
binders, its prefix `@S K _ X _ _ Y _ _` (under the binders, which it does not mention) and its
shape. -/
structure PremInfo where
  S : RelDecl
  k : Nat
  pre : Expr
  shape : PremShape
  deriving Inhabited

/-- `∀ is, Y` from the type `∀ is, X → Y` of a binders-first function argument with `k` binders;
`none` if `Y` depends on `x`. -/
def codFirst : Nat → Expr → Option Expr
  | 0, .forallE _ _ Y _ => if Y.hasLooseBVar 0 then none else some (Y.lowerLooseBVars 1 1)
  | k + 1, .forallE n d b bi => (codFirst k b).map (.forallE n d · bi)
  | _, _ => none

/-- The pattern and the plan of a rule whose body is the application `body` of a constant or of a
free variable of the hypothesis (`outer` is the local context outside the rule); `none` if it is
not of the shape of a `fn` or `simple` rule or the match would not determine it. -/
def compileHead (rel : RelDecl) (rels : Name → Option RelDecl) (outer : LocalContext)
    (rule : Rule) (xs : Array Expr) (concl x body : Expr) : MetaM (Option Rule) := do
  -- the premises `h : ∀ i₁ … iₖ, S … F F'` of a registered relation `S` with arguments `F`, `F'`
  -- (the function and the output under the binders): (function, output, proof), and per premise
  -- its relation, number of binders, prefix `@S K _ X _ _ Y _ _` and shape
  let mut prem : Array (Nat × Nat × Nat) := #[]
  let mut premInfo : Array PremInfo := #[]
  for h : j in [0:xs.size] do
    let some (S, k, c) := premBinders? rels (← inferType xs[j]) | continue
    let pre := c.appFn!.appFn!
    let out := c.getArg! S.outArg
    let some shape := premFn? S k c | continue
    unless !pre.hasLooseBVars && out == mkAppN out.getAppFn (binderVars k) do continue
    if let (some f, some f') := (xs.idxOf? shape.F, xs.idxOf? out.getAppFn) then
      prem := prem.push (f, f', j)
      premInfo := premInfo.push { S, k, pre, shape }
  -- the arguments with `x`: `x` itself (`none`) or the function of a premise (its slot) at `x`:
  -- `F x` or `fun i₁ … iₖ => F x i₁ … iₖ` (a packed premise: `F x` or `fun acc i₁ … iₖ => …`; a
  -- binders-first premise: `fun i₁ … iₖ => F i₁ … iₖ x`)
  let bargs := body.getAppArgs
  let mut slots : Array (Nat × Nat × Nat) := #[]
  let mut occ : Array (Nat × Option Nat) := #[]
  for h : i in [0:bargs.size] do
    let a := bargs[i]
    if !a.containsFVar x.fvarId! then continue
    if a == x then occ := occ.push (i, none); continue
    let mut b := a
    let mut k := 0
    while b.isLambda do
      b := b.bindingBody!
      k := k + 1
    let F := b.getAppFn
    let some q := (Array.range prem.size).find? fun q =>
      let info := premInfo[q]!
      xs[prem[q]!.1]! == F && (k == 0 || info.k + (if info.shape.packed then 1 else 0) == k) | do
        trace[Meta.debug] "compileHead: no premise for the argument {a}"; return none
    let expected := if premInfo[q]!.shape.bindersFirst then mkApp (mkAppN F (binderVars k)) x
      else mkAppN F (#[x] ++ binderVars k)
    unless b == expected do
      trace[Meta.debug] "compileHead: the argument {a} is not `F x is`"; return none
    let p := prem[q]!
    unless slots.contains p do slots := slots.push p
    occ := occ.push (i, slots.idxOf? p)
  let simple := occ.all (·.2.isNone)
  let proofArgs ← (Array.range bargs.size).filterM fun i => isProof bargs[i]!
  if occ.isEmpty || (simple && !prem.isEmpty) || (!simple && occ.any (·.2.isNone))
    || slots.size != prem.size then
    trace[Meta.debug] "compileHead: occurrences {occ.size}, simple {simple}, premises {prem.size}, \
      slots {slots.size}"
    return none
  -- the slot variables `aᵢ : Yᵢ` for `fᵢ : X → Yᵢ` (`Yᵢ` is `∀ is, Y` under binders; for
  -- `fᵢ : ∀ is, X → Y`, binders first, `∀ is, Y`)
  let mut slotTypes := #[]
  for p in slots do
    let t ← inferType xs[p.1]!
    let info := premInfo[prem.idxOf p]!
    let some Y := (if info.shape.bindersFirst then codFirst info.k t
        else match t with
          | .forallE _ _ Y _ => if Y.hasLooseBVars then none else some Y
          | _ => none) | return none
    slotTypes := slotTypes.push Y
  let instArgs ← rel.instArgs
  let codArgs ← rel.codInstArgs
  let slotInfo := slots.map fun p => premInfo[prem.idxOf p]!
  let slotRels := slotInfo.map (·.S.name)
  let slotInstArgs ← slotRels.mapM fun S => do
    (rels S).elim (pure instArgs) (·.instArgs)
  -- the `Prop` class hypotheses (`LawfulROps R`): pattern variables when the key determines them
  -- (a bare proof argument, read like an instance variable), else side conditions
  let propClasses ← (Array.range xs.size).filterM fun j => do
    let t ← inferType xs[j]!
    return (← isProp t) && (← isClass? t).isSome
  -- `propVars`: the `Prop` class hypotheses taken as variables; `.error` the ones of these that
  -- the key does not see
  let attempt (propVars : Array Nat) : MetaM (Except (Array Nat) (Option Rule)) := do
    -- pattern variables: the arguments that are neither of a slot nor hypotheses
    let mut args : Array ArgSource := #[]
    let mut vars : Array Expr := #[]
    let splits ← splitArgs xs (slots.map (·.2.1))
    for h : j in [0:xs.size] do
      if let some (i, k) := splits[j]? then args := args.push (.split i k)
      else if let some i := slots.findIdx? (·.1 == j) then args := args.push (.slotFn i)
      else if let some i := slots.findIdx? (·.2.1 == j) then args := args.push (.slotOut i)
      else if let some i := slots.findIdx? (·.2.2 == j) then args := args.push (.slotProof i)
      else if !propVars.contains j && (← isProp (← inferType xs[j])) then args := args.push .side
      else args := args.push (.var vars.size); vars := vars.push xs[j]
    withLocalDeclsD (slotTypes.map fun Y => (`a, fun _ => pure Y)) fun as => do
    let body := mkAppN body.getAppFn <| occ.foldl (init := bargs) fun bargs (i, s) =>
      bargs.set! i (s.elim x (as[·]!))
    -- the key, with ordinary copies of the instances that `destr` selects
    let build (destr : Expr → Bool) : HoleM (Option Expr) := do
      let simplePre? ← if simple then argPrefix rel concl else pure none
      let mut entries := #[]
      for (_, s) in occ do
        let (a, pre, instArgs) ← match s with
          | some s => pure (as[s]!, slotInfo[s]!.pre, slotInstArgs[s]!)
          | none => let some pre := simplePre? | return none
                    pure (x, pre, instArgs)
        -- the copies up to the last selected one; the rest of the list is one hole
        let pargs := pre.getAppArgs
        let n := ((instArgs.findRev? (destr pargs[·]!)).map (· + 1)).getD 0
        let insts ← (instArgs.filter (· < n)).mapM fun q =>
          wrap (if destr pargs[q]! then some pargs[q]! else none)
        entries := entries.push
          (mkSlotCore (← wrap a) (← wrap pre) (mkInsts insts (← newHole (.sort 0))))
      -- the conclusion's codomain instances, when a copy is selected among them (else `True`)
      let cargs := concl.getAppArgs
      let cod ← if codArgs.any fun q => destr cargs[q]! then
          mkInsts <$> codArgs.mapM fun q => wrap (if destr cargs[q]! then some cargs[q]! else none)
        else pure (mkConst ``True)
      return some (← holeify (mkKey (← wrap body) entries cod))
    let vars := vars ++ (if simple then #[x] else as)
    let (some key, st) ← (build fun _ => false).run {} | return .ok none
    let missing := vars.filter (!st.seen.contains ·.fvarId!)
    -- the copies (`destr`): instance arguments of the entries' prefixes, from the last to the
    -- first, each exposing a missing variable the ones before do not (`holeify` in a scratch state
    -- says what a copy exposes); not one whose head Sym's preprocessing unfolds (`rclikeOfRCOps`,
    -- a `@[reducible]` definition: a structure with binders would mask the types of the variables
    -- it mentions; instances are `instanceReducible` and stay)
    let selectCopies (missing : Array Expr) : MetaM (Array Expr) := do
      let (simplePre?, _) ← (if simple then argPrefix rel concl else pure none).run {}
      let mut needed := missing.map (·.fvarId!)
      let mut selected : Array Expr := #[]
      -- the entries' prefixes, then the conclusion's codomain instances
      let sources := occ.map (fun (_, s) => match s with
          | some s => (some slotInfo[s]!.pre, slotInstArgs[s]!)
          | none => (simplePre?, instArgs))
        |>.push (some concl, codArgs)
      for (pre?, qs) in sources do
        let some pre := pre? | continue
        let pargs := pre.getAppArgs
        for q in qs.reverse do
          if needed.isEmpty then break
          let c := pargs[q]!
          if c.isFVar || selected.contains c then continue
          if let .const n _ := c.getAppFn then
            if (← getReducibilityStatus n) matches .reducible then continue
          let (_, st) ← (holeify c).run {}
          let gain := needed.filter st.seen.contains
          if gain.isEmpty || st.bad then continue
          selected := selected.push c
          needed := needed.filter (!gain.contains ·)
      return selected
    let (some key, st, hasCod) ← (if missing.isEmpty then pure (some key, st, false) else do
      let selected ← selectCopies missing
      let (key?, st) ← (build (selected.contains ·)).run {}
      pure (key?, st, codArgs.any fun q => selected.contains (concl.getArg! q))) | return .ok none
    let unseenProps := propVars.filter fun j => !st.seen.contains xs[j]!.fvarId!
    unless unseenProps.isEmpty do return .error unseenProps
    if st.bad || vars.any (!st.seen.contains ·.fvarId!)
      || rule.levelParams.any (!st.seenLvls.contains ·) then
      trace[Meta.debug] "compileHead: bad {st.bad}, unseen variables \
        {vars.filter (!st.seen.contains ·.fvarId!)}, unseen levels \
        {rule.levelParams.filter (!st.seenLvls.contains ·)}"
      return .ok none
    -- the `Prop` hypotheses of the rule (`side`) that the key or the holes' types mention (a
    -- `LawfulROps R` inside `rclikeOfRCOps R … h` inside `NormedSpace R (R^[n])`) are holes too,
    -- so that the pattern is closed; a match does not read them (`ruleInst` reads the `var`s only)
    -- and the engine discharges them (`discharge`)
    let sides := (Array.range xs.size).filterMap fun j =>
      if args[j]! == .side && (key.containsFVar xs[j]!.fvarId!
          || st.types.any (·.containsFVar xs[j]!.fvarId!)) then some xs[j]! else none
    -- `∀ vars sides holes, key`, as the type of a hypothesis
    let types := (← vars.mapM inferType) ++ (← sides.mapM inferType) ++ st.types
    let vars := vars ++ sides ++ st.fvars
    let mut type := key.abstract vars
    for i in [0:vars.size] do
      let i := vars.size - 1 - i
      type := .forallE `v (types[i]!.abstractRange i vars) type .default
    -- only the free variables of a local hypothesis remain, as constants of the pattern
    if type.hasAnyFVar (!outer.contains ·) then
      let free := (collectFVars {} type).fvarIds.filter (!outer.contains ·) |>.map mkFVar
      trace[Meta.debug] "compileHead: the pattern has the free variables {free} : \
        {← free.mapM inferType}"
      return .ok none
    let pattern ← withLocalDeclD `h type fun h =>
      Sym.mkPatternFromExpr h (rule.levelParams ++ st.lvls.toList) vars.size
    let head ← match (pattern.pattern.getArg! 1).getAppFn with
      | .const head _ => pure head
      | .fvar f => pure f.name
      | _ => return .ok none
    if pattern.checkTypeMask?.isSome || pattern.varTypes.size != vars.size then
      let masked := (pattern.checkTypeMask?.getD #[]).zipIdx.filterMap fun (b, i) =>
        if b then some (vars[i]!, pattern.varTypes[i]!) else none
      let binder := pattern.pattern.find? fun e => e.isForall || e.isLambda || e.isLet
      trace[Meta.debug] "compileHead: type mask {pattern.checkTypeMask?.isSome}, pattern variables \
        {pattern.varTypes.size} of {vars.size}, masked {masked}, \
        binder {binder.map fun e => (toString e).take 600}"
      return .ok none
    return .ok (some { rule with
      kind := if simple then .simple else .fn, head, pattern, args, numSlots := slots.size, hasCod,
      slotRels,
      slotBinders := slotInfo.map (·.k), slotPacked := slotInfo.map (·.shape.packed),
      slotFirst := slotInfo.map (·.shape.bindersFirst),
      slotSplit := (Array.range slots.size).map fun i =>
        args.any fun | .split q _ => q == i | _ => false,
      numVars := (args.filter (· matches .var _)).size,
      entries := occ.map (·.2.getD 0), pos := occ.map (·.1), proofArgs })
  match ← attempt propClasses with
  | .ok r => return r
  | .error unseen =>
    match ← attempt (propClasses.filter (!unseen.contains ·)) with
    | .ok r => return r
    | .error _ => return none

/-- The kind of a rule `∀ args, R K f out` with a bare argument `f`: `proj` if an argument is
`f = fun x => …`, `conv` if its only hypothesis is a premise `S K f f'` of another relation. -/
def bareKind (rel : RelDecl) (rels : Name → Option RelDecl) (xs : Array Expr) (f : Expr) :
    MetaM RuleKind := do
  let mut eq := false
  let mut prems : Array (RelDecl × Expr) := #[]
  let mut others := 0
  for x in xs do
    let t ← inferType x
    -- `hf : f = fun x => … := by rfl` is an `autoParam`
    let e := t.consumeTypeAnnotations
    if e.isAppOfArity ``Eq 3 && e.getArg! 1 == f && (e.getArg! 2).isLambda then eq := true
    if let some S ← premRel? rels x then prems := prems.push (S, t)
    -- an instance of a class of propositions (`AdjointSpace K X`) is not a hypothesis
    else if (← isProp t) && (← isClass? t).isNone then others := others + 1
  if eq then return .proj
  if let #[(S, t)] := prems then
    if S.name != rel.name && t.getArg! S.fnArg == f && others == 0 then return .conv
  return .other

/-- The output `out` of a hypothesis as a lambda over the binders of its type, which the engine's
templates take apart (`outBody`): `f' i` for `f' : Fin n → ℝ → ℝ → ℝ × ℝ` is `fun x dx => f' i x dx`.
A reverse output (one binder, a pair whose second component is a function) is also given as a
pair with a lambda, `fun x => let r := f' x; (r.1, fun dz dx => r.2 dz dx)`: the emitter's closure of
the pullback, equal to `f' x` by the eta rule of the structure and of the function. -/
def etaOutput (out : Expr) : MetaM Expr := do
  if out.isLambda then return out
  forallTelescopeReducing (← inferType out) fun ys _ => do
    let app := mkAppN out ys
    let body ← do
      let T ← whnf (← inferType app)
      if ys.size == 1 && T.isAppOfArity ``Prod 2 && (← whnf T.appArg!).isForall then
        withLetDecl `r T app fun r => do
          let snd ← mkAppM ``Prod.snd #[r]
          let lam ← forallTelescopeReducing T.appArg! fun zs _ => mkLambdaFVars zs (mkAppN snd zs)
          mkLetFVars #[r] (← mkAppM ``Prod.mk #[← mkAppM ``Prod.fst #[r], lam])
      else pure app
    mkLambdaFVars ys body

/-- Compiles the proof `thm : type` (`type : ∀ args, R K (fun x => body) out`, a theorem at its
level parameters or a hypothesis) of the relation `rel`; `rels` gives the premises' relations (by
default `rel` only). -/
def compileRuleCore (rel : RelDecl) (thmName : Name) (thm type : Expr) (levelParams : List Name)
    (prio : Nat := 1000)
    (rels : Name → Option RelDecl := fun n => if n == rel.name then some rel else none) :
    MetaM Rule := do
  unless rel.fnArg + 2 == rel.nargs && rel.outArg + 1 == rel.nargs do
    throwError "data_synth: the function and the output must be the last arguments of {rel.name}"
  let n := type.getNumHeadForalls
  let concl := type.getForallBodyMaxDepth n
  unless concl.isAppOfArity rel.name rel.nargs do
    throwError "data_synth: the conclusion of {thmName} is not an application of {rel.name}"
  let outer ← getLCtx
  let rule : Rule := {
    thmName, thm, type, relName := rel.name, prio, levelParams, numArgs := n,
    pre := concl.appFn!.appFn!, fn := concl.getArg! rel.fnArg, out := concl.getArg! rel.outArg }
  forallBoundedTelescope type n fun xs concl => do
    -- an output that is not a lambda (a hypothesis's `f'`) is eta-expanded over the binders of its type
    let rule ← do
      let o := concl.getArg! rel.outArg
      if o.isLambda then pure rule else pure { rule with out := (← etaOutput o).abstract xs }
    let fn := concl.getArg! rel.fnArg
    if xs.contains fn then
      let kind ← bareKind rel rels xs fn
      let slotRels ← match kind with
        | .conv => xs.filterMapM fun x => return (← premRel? rels x).map (·.name)
        | _ => pure #[]
      return { rule with kind, slotRels }
    -- a bare function of the context (`hf : HasFwdFDeriv K f f'`) is `fun x => f x`
    let fn ← match fn with
      | .fvar f => match ← f.getType with
        | .forallE xn dom _ bi => pure (Expr.lam xn dom (.app fn (.bvar 0)) bi)
        | _ => pure fn
      | _ => pure fn
    let .lam xn dom b _ := fn | return rule
    withLocalDeclD xn dom fun x => do
      let body := b.instantiate1 x
      let isArg (e : Expr) := e.isFVar && xs.contains e
      if body == x then return { rule with kind := .id }
      if isArg body then return { rule with kind := .const }
      if let .app f (.app g y) := body then
        if isArg f && isArg g && y == x then return { rule with kind := .comp }
      if let .letE _ _ (.app g y) (.app (.app f (.bvar 0)) y') _ := body then
        if isArg f && isArg g && y == x && y' == x then return { rule with kind := .letE }
      if body.isLambda then
        -- `fun x i₁ … iₖ => f x i₁ … iₖ` with a premise of `fun x => f x i₁ … iₖ` under `k` binders
        let mut b := body
        let mut k := 0
        while b.isLambda do
          b := b.bindingBody!
          k := k + 1
        let f := b.getAppFn
        unless isArg f && b == mkAppN f (#[x] ++ binderVars k) do return rule
        for h in xs do
          if let some (S, k', c) := premBinders? rels (← inferType h) then
            if k' == k && premFn? S k c == some { F := f } then return { rule with kind := .pi }
        return rule
      let hd := body.getAppFn
      unless hd.isConst || (hd.isFVar && !xs.contains hd && outer.contains hd.fvarId!) do
        return rule
      return (← compileHead rel rels outer rule xs concl x body).getD rule

/-- Compiles the theorem `thm : ∀ args, R K (fun x => body) out` of the relation `rel`; `rels`
gives the premises' relations (by default `rel` only). -/
def compileRule (rel : RelDecl) (thm : Name) (prio : Nat := 1000)
    (rels : Name → Option RelDecl := fun n => if n == rel.name then some rel else none) :
    MetaM Rule := do
  let info := (← getAsyncConstInfo thm).sig.get
  compileRuleCore rel thm (.const thm (info.levelParams.map .param)) info.type info.levelParams
    prio rels

/-- Compiles the local hypothesis `h : type` (`∀ args, R K f out`) as a rule: its `thmName` is the
name of `h`'s `FVarId`, it has no level parameters, and the free variables of `type` stay constants
of the pattern. A bare function `f` is `fun x => f x`, so that `head` is `f`'s `FVarId` name. -/
def compileHypothesis (rel : RelDecl) (h type : Expr)
    (rels : Name → Option RelDecl := fun n => if n == rel.name then some rel else none) :
    MetaM Rule :=
  compileRuleCore rel h.fvarId!.name h type [] 1000 rels

end NumLeanAD.DataSynth
