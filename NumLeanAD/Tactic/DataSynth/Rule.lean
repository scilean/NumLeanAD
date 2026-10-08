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
pattern gets a fresh variable (a *hole*) for every other instance argument and for every universe
level that is not `u + k`, and a rule is `fn` or `simple` only if the rest still determines all
its variables and universe parameters. A variable that occurs only inside such an instance
(`Prod.normedAddCommGroup X Y iX iY` for `Prod.snd`) is read off the entry's ordinary copy. A match
then creates no metavariable, synthesizes no instance and calls no `Meta.isDefEq`; that a hole
agrees with the instance the rule states is left to the final kernel check.
-/

public section

namespace NumLeanAD.DataSynth

open Lean Meta

/-- `Key body slots`: the term a rule pattern is matched against; `slots` is a list of `Key.slot`
ending in `True`. The parameter types are type variables, so the matcher treats no argument as an
instance. -/
def Key.{u} {α : Sort u} (_body : α) (_slots : Prop) : Prop := True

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
  deriving Inhabited, BEq, Repr

/-- A compiled rule. `head`, `pattern`, `args`, `numSlots`, `slotRels` and `entries` are set for `fn`
and `simple`. The pattern variables are the arguments of the theorem with the source `var`, then the
slot variables `a₀ a₁ …` (`fn`) or `x` (`simple`), then the holes. -/
structure Rule where
  thmName : Name
  relName : Name
  prio : Nat := 1000
  kind : RuleKind := .other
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
  /-- One element per entry of the key: its slot (`fn`; `0` for `simple`, where it is `x`) and the
  position of its argument among the arguments of the body. -/
  entries : Array Nat := #[]
  pos : Array Nat := #[]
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
def mkKey (body : Typed) (slots : Array Expr) : Expr :=
  mkApp3 (mkConst ``Key [body.lvl]) body.ty body.e (slots.foldr (init := mkConst ``True) mkApp)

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
      if ai.any (·.isInstance) then
        if a.isFVar then discard <| holeify a else args := args.set! i (← newHole (← inferType a))
      else unless ai.any (·.isProof) do
        args := args.set! i (← holeify a)
    return mkAppN (← holeify f) args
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
    for q in [0:m] do
      let t ← inferType ys[q]!
      if q == iY || !ys'.any (t.containsFVar ·.fvarId!) then continue
      let t := (t.replaceFVars ys' xs').instantiateLevelParams [nY] [.param nX]
      let some p ← (Array.range m).findM? (fun p => return (← inferType ys[p]!) == t) | return none
      cod := cod.set! q (some p)
      ys' := ys'.push ys[q]!
      xs' := xs'.push ys[p]!
    return some (cod, sig.levelParams.idxOf nX, sig.levelParams.idxOf nY)
  let some (cod, lX, lY) := roles? | return none
  let ls ← ls.mapIdxM fun i l => do
    if i == lY then pure ls[lX]! else if i == lX then newLevel else pure l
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

/-- The pattern and the plan of a rule whose body is the application `body` of a constant; `none`
if it is not of the shape of a `fn` or `simple` rule or the match would not determine it. -/
def compileHead (rel : RelDecl) (rels : Name → Option RelDecl) (rule : Rule) (xs : Array Expr)
    (concl x body : Expr) : MetaM (Option Rule) := do
  -- the premises `h : S … f f'` of a registered relation `S` with arguments `f`, `f'`:
  -- (function, output, proof)
  let mut prem : Array (Nat × Nat × Nat) := #[]
  for h : j in [0:xs.size] do
    let (some S, t) := ((← premRel? rels xs[j]), ← inferType xs[j]) | continue
    let (f?, f'?) := (xs.idxOf? (t.getArg! S.fnArg), xs.idxOf? (t.getArg! S.outArg))
    if let (some f, some f') := (f?, f'?) then prem := prem.push (f, f', j)
  -- the arguments with `x`: `x` itself (`none`) or `fᵢ x` for the function of a premise (its slot)
  let bargs := body.getAppArgs
  let mut slots : Array (Nat × Nat × Nat) := #[]
  let mut occ : Array (Nat × Option Nat) := #[]
  for h : i in [0:bargs.size] do
    let a := bargs[i]
    if !a.containsFVar x.fvarId! then continue
    if a == x then occ := occ.push (i, none); continue
    let .app f y := a | return none
    let some p := prem.find? (xs[·.1]! == f) | return none
    unless y == x do return none
    unless slots.contains p do slots := slots.push p
    occ := occ.push (i, slots.idxOf? p)
  let simple := occ.all (·.2.isNone)
  if occ.isEmpty || (simple && !prem.isEmpty) || (!simple && occ.any (·.2.isNone))
    || slots.size != prem.size then return none
  -- pattern variables: the arguments that are neither of a slot nor hypotheses
  let mut args : Array ArgSource := #[]
  let mut vars : Array Expr := #[]
  for h : j in [0:xs.size] do
    if let some i := slots.findIdx? (·.1 == j) then args := args.push (.slotFn i)
    else if let some i := slots.findIdx? (·.2.1 == j) then args := args.push (.slotOut i)
    else if let some i := slots.findIdx? (·.2.2 == j) then args := args.push (.slotProof i)
    else if ← isProp (← inferType xs[j]) then args := args.push .side
    else args := args.push (.var vars.size); vars := vars.push xs[j]
  -- the slot variables `aᵢ : Yᵢ` for `fᵢ : X → Yᵢ`
  let mut slotTypes := #[]
  for (f, _) in slots do
    let .forallE _ _ Y _ ← inferType xs[f]! | return none
    if Y.hasLooseBVars then return none
    slotTypes := slotTypes.push Y
  let instArgs ← rel.instArgs
  let slotRels ← slots.mapM fun (_, _, j) => do
    return ((← premRel? rels xs[j]!).map (·.name)).getD rel.name
  let slotInstArgs ← slotRels.mapM fun S => do
    (rels S).elim (pure instArgs) (·.instArgs)
  withLocalDeclsD (slotTypes.map fun Y => (`a, fun _ => pure Y)) fun as => do
  let body := mkAppN body.getAppFn <| occ.foldl (init := bargs) fun bargs (i, s) =>
    bargs.set! i (s.elim x (as[·]!))
  -- the key, with ordinary copies of the instances that `destr` selects
  let build (destr : Expr → Bool) : HoleM (Option Expr) := do
    let simplePre? ← if simple then argPrefix rel concl else pure none
    let mut entries := #[]
    for (_, s) in occ do
      let (a, pre, instArgs) ← match s with
        | some s => pure (as[s]!, (← inferType xs[slots[s]!.2.2]!).appFn!.appFn!, slotInstArgs[s]!)
        | none => let some pre := simplePre? | return none
                  pure (x, pre, instArgs)
      -- the copies up to the last selected one; the rest of the list is one hole
      let pargs := pre.getAppArgs
      let n := ((instArgs.findRev? (destr pargs[·]!)).map (· + 1)).getD 0
      let insts ← (instArgs.filter (· < n)).mapM fun q =>
        wrap (if destr pargs[q]! then some pargs[q]! else none)
      entries := entries.push
        (mkSlotCore (← wrap a) (← wrap pre) (mkInsts insts (← newHole (.sort 0))))
    return some (← holeify (mkKey (← wrap body) entries))
  let vars := vars ++ (if simple then #[x] else as)
  let (some key, st) ← (build fun _ => false).run {} | return none
  let missing := vars.filter (!st.seen.contains ·.fvarId!)
  let (some key, st) ← (if missing.isEmpty then pure (some key, st) else
    (build fun c => !c.isFVar && missing.any (c.containsFVar ·.fvarId!)).run {}) | return none
  if st.bad || vars.any (!st.seen.contains ·.fvarId!)
    || rule.levelParams.any (!st.seenLvls.contains ·) then return none
  -- `∀ vars holes, key`, as the type of a hypothesis
  let types := (← vars.mapM inferType) ++ st.types
  let vars := vars ++ st.fvars
  let mut type := key.abstract vars
  for i in [0:vars.size] do
    let i := vars.size - 1 - i
    type := .forallE `v (types[i]!.abstractRange i vars) type .default
  if type.hasFVar then return none
  let pattern ← withLocalDeclD `h type fun h =>
    Sym.mkPatternFromExpr h (rule.levelParams ++ st.lvls.toList) vars.size
  let .const head _ := (pattern.pattern.getArg! 1).getAppFn | return none
  if pattern.checkTypeMask?.isSome || pattern.varTypes.size != vars.size then return none
  return some { rule with
    kind := if simple then .simple else .fn, head, pattern, args, numSlots := slots.size, slotRels,
    numVars := (args.filter (· matches .var _)).size,
    entries := occ.map (·.2.getD 0), pos := occ.map (·.1) }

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
    else if (← isProp t) then others := others + 1
  if eq then return .proj
  if let #[(S, t)] := prems then
    if S.name != rel.name && t.getArg! S.fnArg == f && others == 0 then return .conv
  return .other

/-- Compiles the theorem `thm : ∀ args, R K (fun x => body) out` of the relation `rel`; `rels`
gives the premises' relations (by default `rel` only). -/
def compileRule (rel : RelDecl) (thm : Name) (prio : Nat := 1000)
    (rels : Name → Option RelDecl := fun n => if n == rel.name then some rel else none) :
    MetaM Rule := do
  unless rel.fnArg + 2 == rel.nargs && rel.outArg + 1 == rel.nargs do
    throwError "data_synth: the function and the output must be the last arguments of {rel.name}"
  let info := (← getAsyncConstInfo thm).sig.get
  let n := info.type.getNumHeadForalls
  let concl := info.type.getForallBodyMaxDepth n
  unless concl.isAppOfArity rel.name rel.nargs do
    throwError "data_synth: the conclusion of {thm} is not an application of {rel.name}"
  let rule : Rule := {
    thmName := thm, relName := rel.name, prio, levelParams := info.levelParams, numArgs := n,
    pre := concl.appFn!.appFn!, fn := concl.getArg! rel.fnArg, out := concl.getArg! rel.outArg }
  forallBoundedTelescope info.type n fun xs concl => do
    let fn := concl.getArg! rel.fnArg
    if xs.contains fn then
      let kind ← bareKind rel rels xs fn
      let slotRels ← match kind with
        | .conv => xs.filterMapM fun x => return (← premRel? rels x).map (·.name)
        | _ => pure #[]
      return { rule with kind, slotRels }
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
      unless body.getAppFn.isConst do return rule
      return (← compileHead rel rels rule xs concl x body).getD rule

end NumLeanAD.DataSynth
