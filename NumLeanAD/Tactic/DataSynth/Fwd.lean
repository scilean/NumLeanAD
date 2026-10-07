module

public meta import Lean
public meta import NumLeanAD.Tactic.DataSynth.Rule
public meta import NumLeanAD.Tactic.DataSynth.Close
public import NumLeanAD.Tactic.DataSynth.Attr

/-!
# Forward engine

`synthFwd goal` for `goal = @R K _ X _ _ Y _ _ f` returns `f'` and a proof of `goal f'`. The
strategy is the one of the spike (plan note, Phase 1): function variables, connected to the
statement by per-binding equalities. A *node* stands for `x`, a constant or one subterm `v` of the
body of `f = fun x => body`: its atom `y` in open terms, its output variable `p`, the function
variables `F`, `F'`, `h : R K F F'` and the equations `e : F x = y`, `e' : F' x dx = p`. Subterms
are visited bottom-up and memoized by the pointer of the shared open term; an application is
matched in atom form (its arguments at the entries of the rule replaced by their atoms). One rule
application appends O(1) declarations to four telescopes, each closed once at the end:

* the proof: `let F := rule.fn args; let F' := rule.out args; have h := thm args`;
* `f'`: `fun x dx => …; let p := <body of rule.out at x, dx and the slots' p>; …`;
* `A`, under `x`: `let y := v` in atom form and `have e := congrSlots (c ·) e₁ …`;
* `B`, under `x dx`: the `let p := …` of `f'` and `have e' := congrSlots G e₁' …`, where `G` is
  the body of `rule.out` as a function of the slots' outputs, built once per rule instance.

`x` and constants are nodes of the `id` and `const` rules without bindings. A `simple` rule on an
argument other than `x` is the `comp` rule with the `simple` rule for its outer function. The
proof ends in `fwdTransport R h A B`. The kernel checks an equation by one unfolding of each side
and identifies the let telescopes of `f` and `f'` with `A` and `B` by zeta. Nothing is checked
here and no definitional equality is tested by `Meta` (`Stats.isDefEqFallbacks` stays 0, there is
no helper for it yet): instances come from the match and from the rules' conclusions, and for the
type of a constant from `synthInst`, once per type and class.
-/

public section

namespace NumLeanAD.DataSynth

universe u v w

theorem congrSlots₁ {α : Sort u} {β : Sort v} (f : α → β) {a a' : α} (h : a = a') : f a = f a' :=
  h ▸ rfl

theorem congrSlots₂ {α : Sort u} {β : Sort v} {γ : Sort w} (f : α → β → γ) {a a' : α} {b b' : β}
    (ha : a = a') (hb : b = b') : f a b = f a' b' :=
  ha ▸ hb ▸ rfl

/-- `h : R F F'` along the pointwise equalities `F = f` and `F' = f'`. -/
theorem fwdTransport {α : Sort u} {β : Sort v} {γ : Sort w} (R : (α → β) → (α → α → γ) → Prop)
    {F f : α → β} {F' f' : α → α → γ} (h : R F F') (e : ∀ x, F x = f x)
    (e' : ∀ x dx, F' x dx = f' x dx) : R f f' := by
  cases funext e
  cases (funext fun x => funext (e' x) : F' = f')
  exact h

end NumLeanAD.DataSynth

end

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta Sym Sym.Internal

structure Stats where
  isDefEqFallbacks : Nat := 0
  instSyntheses : Nat := 0
  nodes : Nat := 0
  deriving Inhabited, Repr

structure Result where
  «out» : Expr
  proof : Expr
  stats : Stats

/-- A relation prefix `pre = @R K _ X _ _ Y _ _` with what the engine reads off it once: the types
of `F : X → Y` and `F' : X → X → P`, `eqY = @Eq Y`, `eqP = @Eq P`, and the parts of a key entry
(`mkSlotCore`) that do not depend on the argument. -/
structure Pre where
  (pre fT f'T Y P eqY eqP insts : Expr)
  (uY uP : Level)
  preT : Typed
  deriving Inhabited

/-- A node: `Fx = F x`, `e : F x = atom`, `F'xdx = F' x dx`, `e' : F' x dx = p`; `slot` is the key
entry of `atom`. -/
structure Node where
  (atom p F F' h Fx e F'xdx e' slot : Expr)
  pre : Pre
  deriving Inhabited

/-- A rule at its universe levels: the theorem and the templates, maximally shared. -/
structure Tmpl where
  (thm pre fn «out» : Expr)

/-- A rule (after a `simple` rule: the `comp` rule) at its arguments other than those of its
slots. `outBody` is the body of `out` at `x`, `dx` with the slots' outputs as loose bvars,
`congA = @congrSlots Y₁ … Y` and `congB = @congrSlots P₁ … P G`. -/
structure RuleInst where
  tmpl : Tmpl
  /-- The arguments; those of the slots and the side conditions are placeholders. -/
  args : Array Expr
  /-- The positions in `args` of the function, the output and the proof of each slot. -/
  slots : Array (Nat × Nat × Nat)
  /-- The side conditions: position and type over the arguments as loose bvars. -/
  sides : Array (Nat × Expr)
  pre : Pre
  (outBody congA congB : Expr)

structure Ctx where
  rel : RelDecl
  instArgs : Array Nat
  (goalPre X x dx : Expr)

/-- The `comp` rule `fun x => f (g x)` of the relation, read once: the rule, the premise of `f` and
of `g` as (function, output, proof) positions, and the prefixes of the two premises over the
arguments as loose bvars. -/
structure CompRule where
  rule : Rule
  (f g : Nat × Nat × Nat)
  (pf pg : Expr)

structure State where
  stats : Stats := {}
  /-- The local context: the caller's, `x` and the atoms. -/
  lctx : LocalContext
  (decls outs eqA eqB : Array Binder := #[])
  /-- The nodes by the pointer of the open term and by the atom. -/
  memo : Std.HashMap ExprPtr Node := {}
  atoms : Std.HashMap FVarId Node := {}
  pres : Std.HashMap ExprPtr Pre := {}
  /-- The prefix of a codomain, by the type: the first one that occurs (the goal's, a rule's
  conclusion) or else the one with synthesized instances. -/
  types : Std.HashMap ExprPtr Pre := {}
  tmpls : Std.HashMap (Name × List Level) Tmpl := {}
  comp? : Option CompRule := none
  /-- The rule instances by theorem and the values of its pattern variables (shared, so equal
  values are the same pointer). -/
  insts : Std.HashMap (Name × Array Expr) RuleInst := {}

abbrev FwdM := ReaderT Ctx <| StateRefT State SymM

def inCtx (k : SymM α) : FwdM α := do withLCtx (← get).lctx (← getLocalInstances) k

def unsupported (e : Expr) : FwdM α :=
  inCtx <| throwError "data_synth: not supported yet{indentExpr e}"

def noRule (e : Expr) : FwdM α := do
  let rel := (← read).rel.name
  inCtx <| throwError "data_synth: no rule for {e.getAppFn} among the rules of {rel}, in\
    {indentExpr e}"

def newVar : FwdM Expr := do mkFVarS (← mkFreshFVarId)

def bind (x : Expr) (name : Name) (type : Expr) (value : Expr) (nondep := false) : Binder :=
  { fvarId := x.fvarId!, name, type, value? := some value, nondep }

/-- The only place that synthesizes instances; `preOf` calls it once per type and class. It
counts the instance problems that `Meta` solves for it: the growth of its instance cache, which
includes the nested ones and is 0 if the instance is already there. -/
def synthInst (type : Expr) : FwdM Expr := do
  let size : MetaM Nat := return (← getThe Meta.State).cache.synthInstance.toList.length
  let before ← size
  let some i ← Sym.synthInstance? type
    | throwError "data_synth: failed to synthesize{indentExpr type}"
  let n := (← size) - before
  modify fun s => { s with stats.instSyntheses := s.stats.instSyntheses + n }
  shareCommon i

/-- A hypothesis that is neither a premise nor an instance: closed with `sorry` (what `mkSorry`
gives for a proposition), as the naive synthesizer does, until there is a discharger. -/
def discharge (type : Expr) : FwdM Expr := do
  mkAppS₂ (← mkConstS ``sorryAx [.zero]) type (← mkConstS ``Bool.false)

def getPre (pre : Expr) : FwdM Pre := do
  if let some r := (← get).pres[(⟨pre⟩ : ExprPtr)]? then return r
  let β ← Sym.inferType pre
  let .forallE _ fT (.forallE _ f'T _ _) _ := β | unsupported pre
  let (.forallE _ _ Y _, .forallE _ _ (.forallE _ _ P _) _) := (fT, f'T) | unsupported pre
  if f'T.hasLooseBVars || Y.hasLooseBVars || P.hasLooseBVars then unsupported pre
  let (uY, uP) := (← Sym.getLevel Y, ← Sym.getLevel P)
  -- `Sym.inferType`, not `Typed.infer`: `Meta`'s cache would return copies of deep types
  let insts ← (← read).instArgs.mapM fun i => do
    let e := pre.getArg! i
    let ty ← Sym.inferType e
    return { e, ty, lvl := ← Sym.getLevel ty : Typed }
  let r : Pre := {
    pre, fT, f'T, Y, uY, P, uP
    eqY := ← mkAppS (← mkConstS ``Eq [uY]) Y, eqP := ← mkAppS (← mkConstS ``Eq [uP]) P
    preT := { e := pre, ty := β, lvl := ← Sym.getLevel β }, insts := ← share (mkInsts insts) }
  modify fun s => { s with pres := s.pres.insert ⟨pre⟩ r }
  return r

/-- The prefix that all nodes with the codomain of `p` use: the first one that occurs. A rule that
states other instances for this type (`K` as a normed space over itself) then proves `h` up to
the kernel's instance def-eq, and every later use of the node is syntactic; the instances of a
nested product stay those of the goal, which the kernel has checked with the statement. -/
def canon (p : Pre) : FwdM Pre := do
  if let some q := (← get).types[(⟨p.Y⟩ : ExprPtr)]? then return q
  modify fun s => { s with types := s.types.insert ⟨p.Y⟩ p }
  return p

/-- The domains of the first `n` binders of `type`, each under the binders before it. -/
def binderTypes (type : Expr) (n : Nat) : Array Expr := Id.run do
  let mut ty := type
  let mut ts := #[]
  for _ in [0:n] do
    let .forallE _ d b _ := ty | break
    ts := ts.push d
    ty := b
  return ts

/-- The prefix `@R K _ X _ _ Y _ _` for the codomain `Y` of a constant. If none has occurred, the
arguments before `Y` are the goal's and the ones after it are instances and are synthesized: at
most one synthesis per type and class. -/
def preOf (Y : Expr) : FwdM Pre := do
  if let some p := (← get).types[(⟨Y⟩ : ExprPtr)]? then return p
  let c ← read
  let sig ← getConstInfo c.rel.name
  -- the position of the codomain of `f : X → Y` in the signature and its universe parameter
  let tys := binderTypes sig.type c.rel.nargs
  let .forallE _ _ (.bvar b) _ := tys[c.rel.fnArg]! | unsupported Y
  let iY := c.rel.fnArg - b
  let (.sort u, .const _ ls) := (tys[iY]!, c.goalPre.getAppFn) | unsupported Y
  let .param nY := u.getLevelOffset | unsupported Y
  let mut v ← Sym.getLevel Y
  for _ in [0:u.getOffset] do
    let some v' := v.dec | unsupported Y
    v := v'
  let ls := ls.set (sig.levelParams.idxOf nY) v
  let mut ty := sig.type.instantiateLevelParams sig.levelParams ls
  let mut args := #[]
  for j in [0:c.rel.nargs - 2] do
    let .forallE _ d b _ := ty | unsupported Y
    let a ← if j < iY then pure (c.goalPre.getArg! j) else if j == iY then pure Y
      else synthInst (← shareCommon d)
    args := args.push a
    ty := b.instantiate1 a
  canon (← getPre (← shareCommon (mkAppN (.const c.rel.name ls) args)))

def getTmpl (r : Rule) (us : List Level) : FwdM Tmpl := do
  if let some t := (← get).tmpls[(r.thmName, us)]? then return t
  let inst (e : Expr) := shareCommonWithoutChecks (e.instantiateLevelParams r.levelParams us)
  let t : Tmpl := {
    thm := ← mkConstS r.thmName us, pre := ← inst r.pre, fn := ← inst r.fn, «out» := ← inst r.out }
  modify fun s => { s with tmpls := s.tmpls.insert (r.thmName, us) t }
  return t

/-- The types of the arguments of the theorem of `r`, over all its arguments as loose bvars. -/
def argTypes (r : Rule) : FwdM (Array Expr) := do
  let type := (← getAsyncConstInfo r.thmName).sig.get.type
  return (binderTypes type r.numArgs).mapIdx fun j d => d.liftLooseBVars 0 (r.numArgs - j)

/-- Reads arguments and universe levels of a rule with `n` arguments off pairs of a template (an
application over the arguments as loose bvars) and its value: an argument that the template states
as a bare variable is assigned (the first value stays), the levels are paired. -/
def bare (n : Nat) (pairs : Array (Expr × Expr)) :
    Array (Option Expr) × List (Level × Level) := Id.run do
  let mut args : Array (Option Expr) := Array.replicate n none
  let mut ls := []
  for (t, a) in pairs do
    if let (.const _ tls, .const _ als) := (t.getAppFn, a.getAppFn) then ls := ls ++ tls.zip als
    for ta in t.getAppArgs, aa in a.getAppArgs do
      if let .bvar k := ta then
        if args[n - 1 - k]!.isNone then args := args.set! (n - 1 - k) aa
  return (args, ls)

def levelsOf (r : Rule) (ls : List (Level × Level)) : Option (List Level) :=
  r.levelParams.mapM fun n => ls.lookup (.param n)

def congrSlots (us : List Level) (args : Array Expr) : FwdM Expr := do
  match args.size with
  | 2 => mkAppNS (← mkConstS ``congrSlots₁ us) args
  | 3 => mkAppNS (← mkConstS ``congrSlots₂ us) args
  | _ => throwError "data_synth: not supported yet: a rule with {args.size - 1} function arguments"

/-- Registers a node (of the open term `value?`) with its key entry in the tables. -/
def addNode (n : Node) (value? : Option Expr) : FwdM Node := do
  let pre := n.pre
  let slot ← share (mkSlotCore { e := n.atom, ty := pre.Y, lvl := pre.uY } pre.preT pre.insts)
  let n := { n with slot }
  modify fun s => { s with
    stats.nodes := s.stats.nodes + 1
    atoms := match n.atom with | .fvar x => s.atoms.insert x n | _ => s.atoms
    memo := match value? with | some v => s.memo.insert ⟨v⟩ n | none => s.memo }
  return n

/-- A node without bindings, from a rule without premises whose conclusion at `pre` states its
arguments as bare variables: `x` (`id`) or a constant (`const`). The atom stands for itself, `p`
is the output of the rule at `x`, `dx`, and the equations hold by `rfl`. -/
def leafNode (kind : RuleKind) (pre atom : Expr) : FwdM Node := do
  let c ← read
  let some r ← getLambdaRule? c.rel.name kind
    | throwError "data_synth: {c.rel.name} has no rule of the kind {repr kind}"
  let (args, ls) := bare r.numArgs #[(r.pre, pre)]
  -- the constant of the `const` rule is the body of its function
  let args := match r.fn with
    | .lam _ _ (.bvar (k + 1)) _ => args.set! (r.numArgs - 1 - k) atom
    | _ => args
  let (some us, some args) := (levelsOf r ls, args.mapM id) | unsupported pre
  let t ← getTmpl r us
  let pre ← canon (← getPre (← instantiateRevS t.pre args))
  let (F, F', h, e, e') := (← newVar, ← newVar, ← newVar, ← newVar, ← newVar)
  let p ← instantiateRevBetaS t.out.bindingBody!.bindingBody! (args ++ #[c.x, c.dx])
  let (Fx, F'xdx) := (← mkAppS F c.x, ← mkAppS₂ F' c.x c.dx)
  let refl (u : Level) (α a : Expr) := do mkAppS₂ (← mkConstS ``Eq.refl [u]) α a
  let dF := bind F `F pre.fT (← instantiateRevS t.fn args)
  let dF' := bind F' `F' pre.f'T (← instantiateRevS t.out args)
  let dh := bind h `h (← mkAppS₂ pre.pre F F') (← mkAppNS t.thm args) true
  let de := bind e `e (← mkAppS₂ pre.eqY Fx atom) (← refl pre.uY pre.Y atom) true
  let de' := bind e' `e (← mkAppS₂ pre.eqP F'xdx p) (← refl pre.uP pre.P p) true
  modify fun s => { s with
    decls := s.decls.push dF |>.push dF' |>.push dh, eqA := s.eqA.push de, eqB := s.eqB.push de' }
  addNode { atom, p, F, F', h, Fx, e, F'xdx, e', pre, slot := atom } atom

/-- The instance of the rule with the templates `tmpl` at `args`, with the slots `ns`. -/
def mkInst (tmpl : Tmpl) (args : Array Expr) (slots : Array (Nat × Nat × Nat))
    (sides : Array (Nat × Expr)) (ns : Array Node) : FwdM RuleInst := do
  let c ← read
  -- markers for the slots: the output of slot `i` is `fun _ _ => aᵢ`; the function and the proof
  -- must not occur in the output
  let as ← ns.mapM fun _ => newVar
  let bad ← newVar
  let mut margs := args
  for (f, o, h) in slots, a in as do
    let a ← mkLambdaS `x .default c.X (← mkLambdaS `dx .default c.X a)
    margs := margs.set! f bad |>.set! o a |>.set! h bad
  let pre ← canon (← getPre (← instantiateRevS tmpl.pre margs))
  let body ← instantiateRevBetaS tmpl.out.bindingBody!.bindingBody! (margs ++ #[c.x, c.dx])
  if body.containsFVar bad.fvarId! then unsupported tmpl.out
  if ns.isEmpty then
    return { tmpl, args, slots, sides, pre, outBody := body, congA := body, congB := body }
  let G ← closeTelescope
    (as.mapIdx fun i a => { fvarId := a.fvarId!, name := `a, type := ns[i]!.pre.P }) body
  let congA ← congrSlots (ns.toList.map (·.pre.uY) ++ [pre.uY]) (ns.map (·.pre.Y) |>.push pre.Y)
  let congB ← mkAppS (← congrSlots (ns.toList.map (·.pre.uP) ++ [pre.uP])
    (ns.map (·.pre.P) |>.push pre.P)) G
  return { tmpl, args, slots, sides, pre, outBody := G.getLambdaBody, congA, congB }

/-- `args` with the side conditions discharged. -/
def withSides (sides : Array (Nat × Expr)) (args : Array Expr) : FwdM (Array Expr) := do
  let mut args := args
  for (j, t) in sides do
    args := args.set! j (← discharge (← instantiateRevS t args))
  return args

/-- The arguments of an instance: the slots filled by `ns`, the side conditions discharged. -/
def RuleInst.fill (i : RuleInst) (ns : Array Node) : FwdM (Array Expr) := do
  let mut args := i.args
  for (f, o, h) in i.slots, n in ns do
    args := args.set! f n.F |>.set! o n.F' |>.set! h n.h
  withSides i.sides args

/-- The rule `r` at the match `res`: its templates, its arguments (those of the slots and the
side conditions are placeholders) and its side conditions. -/
def ruleArgs (r : Rule) (res : MatchUnifyResult) :
    FwdM (Tmpl × Array Expr × Array (Nat × Expr)) := do
  let us := res.us.take r.levelParams.length
  let args := r.args.map fun | .var k => res.args[k]! | _ => default
  let mut sides := #[]
  if r.args.contains .side then
    let types ← argTypes r
    for h : j in [0:r.args.size] do
      if r.args[j] == .side then
        sides := sides.push (j, ← shareCommonWithoutChecks
          (types[j]!.instantiateLevelParams r.levelParams us))
  return (← getTmpl r us, args, sides)

/-- The rule `r` at the match `res`, with the slots `ns` (none for a `simple` rule at `x`). -/
def ruleInst (r : Rule) (res : MatchUnifyResult) (ns : Array Node) : FwdM RuleInst := do
  let key := (r.thmName, res.args.extract 0 r.numVars)
  if let some i := (← get).insts[key]? then return i
  let (tmpl, args, sides) ← ruleArgs r res
  let idx (s : ArgSource) := (r.args.idxOf? s).getD 0
  let slots := (Array.range ns.size).map fun i =>
    (idx (.slotFn i), idx (.slotOut i), idx (.slotProof i))
  let i ← mkInst tmpl args slots sides ns
  modify fun s => { s with insts := s.insts.insert key i }
  return i

/-- The `comp` rule of the relation, read once per run. -/
def compRule : FwdM CompRule := do
  if let some c := (← get).comp? then return c
  let rel := (← read).rel
  let some c ← getLambdaRule? rel.name .comp
    | throwError "data_synth: {rel.name} has no composition rule"
  let n := c.numArgs
  let .lam _ _ (.app (.bvar kf) (.app (.bvar kg) _)) _ := c.fn | unsupported c.fn
  -- the premise of the function at the position `j`: (function, output, proof) and prefix
  let types ← argTypes c
  let prem (j : Nat) : Option ((Nat × Nat × Nat) × Expr) := (Array.range n).findSome? fun h =>
    let ty := types[h]!
    if ty.isAppOfArity rel.name rel.nargs && ty.appFn!.appArg! == .bvar (n - 1 - j) then
      some ((j, n - 1 - ty.appArg!.bvarIdx!, h), ty.appFn!.appFn!) else none
  let (some (f, pf), some (g, pg)) := (prem (n - kf), prem (n - kg)) | unsupported c.fn
  let r : CompRule := { rule := c, f, g, pf, pg }
  modify fun s => { s with comp? := some r }
  return r

/-- The `comp` rule `fun x => f (g x)` with the `simple` rule `r` at the match `res` for `f`; the
slot is `g`, filled by the node `t` of the argument. The arguments of `comp` are read off the
prefixes of its two premises. -/
def compInst (r : Rule) (res : MatchUnifyResult) (t : Node) : FwdM RuleInst := do
  let key := (r.thmName ++ `comp, (res.args.extract 0 r.numVars).push t.pre.pre)
  if let some i := (← get).insts[key]? then return i
  -- the `simple` rule at its arguments: closed terms, with the rule's own domain
  let (ts, sargs, sides) ← ruleArgs r res
  let sargs ← withSides sides sargs
  let (f, f', hf) := (← instantiateRevS ts.fn sargs, ← instantiateRevS ts.out sargs,
    ← mkAppNS ts.thm sargs)
  let c ← compRule
  let n := c.rule.numArgs
  let ((jf, jf', jhf), (jg, jg', jhg)) := (c.f, c.g)
  let (args, ls) := bare n #[(c.pf, ← instantiateRevS ts.pre sargs), (c.pg, t.pre.pre)]
  let args := args.set! jf f |>.set! jf' f' |>.set! jhf hf
  let some us := levelsOf c.rule ls | unsupported c.rule.fn
  unless (Array.range n).all fun j => args[j]!.isSome || j == jg || j == jg' || j == jhg do
    unsupported c.rule.fn
  let i ← mkInst (← getTmpl c.rule us) (args.map (·.getD default)) #[(jg, jg', jhg)] #[] #[t]
  modify fun s => { s with insts := s.insts.insert key i }
  return i

/-- A new node for the open term `v` in atom form: the instance `i` with the slots `ns`; `S` is `v`
as a function of the atoms of the slots. -/
def applyInst (i : RuleInst) (ns : Array Node) (v S : Expr) : FwdM Node := do
  let c ← read
  let pre := i.pre
  let targs ← i.fill ns
  let (F, F', h, y, p, e, e') :=
    (← newVar, ← newVar, ← newVar, ← newVar, ← newVar, ← newVar, ← newVar)
  let dF := bind F `F pre.fT (← instantiateRevS i.tmpl.fn targs)
  let dF' := bind F' `F' pre.f'T (← instantiateRevS i.tmpl.out targs)
  let dh := bind h `h (← mkAppS₂ pre.pre F F') (← mkAppNS i.tmpl.thm targs) true
  let (Fx, F'xdx) := (← mkAppS F c.x, ← mkAppS₂ F' c.x c.dx)
  -- `e : F x = y` by congruence of `S`, `e' : F' x dx = p` by congruence of `G`; without slots,
  -- `rfl`
  let sides (f g : Node → Expr) := ns.foldl (init := #[]) fun as n => as.push (f n) |>.push (g n)
  let (eA, eB) ← if ns.isEmpty then
      pure (← mkAppS₂ (← mkConstS ``Eq.refl [pre.uY]) pre.Y y,
        ← mkAppS₂ (← mkConstS ``Eq.refl [pre.uP]) pre.P p)
    else
      pure (← mkAppNS (← mkAppS i.congA S) (sides (·.Fx) (·.atom) ++ ns.map (·.e)),
        ← mkAppNS i.congB (sides (·.F'xdx) (·.p) ++ ns.map (·.e')))
  let dy := bind y `y pre.Y v
  let de := bind e `e (← mkAppS₂ pre.eqY Fx y) eA true
  let dp := bind p `p pre.P (← instantiateRevS i.outBody (ns.map (·.p)))
  let de' := bind e' `e (← mkAppS₂ pre.eqP F'xdx p) eB true
  modify fun s => { s with
    lctx := s.lctx.mkLocalDecl y.fvarId! `y pre.Y
    decls := s.decls.push dF |>.push dF' |>.push dh, outs := s.outs.push dp
    eqA := s.eqA.push dy |>.push de, eqB := s.eqB.push dp |>.push de' }
  addNode { atom := y, p, F, F', h, Fx, e, F'xdx, e', pre, slot := y } v

/-- Whether the open term `e` does not depend on `x`: its maximal free variable is the caller's. -/
def isConst (e : Expr) : FwdM Bool := do
  if !e.hasFVar then return true
  let some m ← inCtx (getMaxFVar? e) | return true
  return !(← get).atoms.contains m

mutual

/-- The node of `e` under the environment `env` (bound variable ↦ atom): `let`s are walked, the
rest is instantiated and visited as an open term. -/
partial def visit (e : Expr) (env : Array Expr) : FwdM Node := do
  match e with
  | .letE _ _ v b _ => visit b (env.push (← visit v env).atom)
  | .mdata _ e => visit e env
  | _ => visitOpen (← instantiateRevS e env)

/-- The node of the open term `v`, memoized by its pointer: an atom, a constant (`const` rule), or
an application of a constant, by the first rule of its head that applies. -/
partial def visitOpen (v : Expr) : FwdM Node := do
  let s ← get
  if let some n := v.fvarId?.bind (s.atoms[·]?) then return n
  if let some n := s.memo[(⟨v⟩ : ExprPtr)]? then return n
  if ← isConst v then
    return ← leafNode .const (← preOf (← inCtx (Sym.inferType v))).pre v
  if v.getAppFn.isConst then
    let ty ← inCtx (Sym.inferType v)
    let body : Typed := { e := v, ty, lvl := ← Sym.getLevel ty }
    for r in ← getRules (← read).rel.name v.getAppFn.constName! do
      if let some n ← tryRule r body then
        modify fun s => { s with memo := s.memo.insert ⟨v⟩ n }
        return n
  noRule v

/-- The rule `r` on the application `body`: the arguments at the entries of `r` are visited (a
constant one is a constant node), the others must not depend on `x`; then the application with
the atoms of these nodes is matched. -/
partial def tryRule (r : Rule) (body : Typed) : FwdM (Option Node) := do
  let args := body.e.getAppArgs
  unless r.pos.all (· < args.size) do return none
  for h : j in [0:args.size] do
    unless r.pos.contains j || (← isConst args[j]) do return none
  let es ← r.pos.mapM fun j => visit args[j]! #[]
  let args := (r.pos.zip es).foldl (init := args) fun args (j, n) => args.set! j n.atom
  let v ← mkAppNS body.e.getAppFn args
  if let some n := (← get).memo[(⟨v⟩ : ExprPtr)]? then return n
  let key ← share (mkKey { body with e := v } (es.map (·.slot)))
  let some res ← r.pattern.match? key (zetaDelta := false) | return none
  -- the slots: of a `fn` rule; the argument of a `simple` rule, unless it is `x` itself
  let x := (← read).x
  let (i, ns, slotOf) ← if r.kind == .simple then
      if es[0]!.atom == x then pure (← ruleInst r res #[], #[], r.entries)
      else pure (← compInst r res es[0]!, #[es[0]!], r.entries)
    else
      let ns := (Array.range r.numSlots).map fun s => es[(r.entries.idxOf? s).getD 0]!
      pure (← ruleInst r res ns, ns, r.entries)
  -- `v` as a function of the atoms of the slots: `v` without its last arguments if these are the
  -- slots, in order
  let m := ns.size
  let S ← if (Array.range r.pos.size).all fun j =>
      r.pos.size == m && r.pos[j]! == args.size - m + j && slotOf[j]! == j then
      pure (v.getBoundedAppFn m)
    else do
      let mut args := args
      for j in r.pos, s in slotOf do args := args.set! j (← mkBVarS (m - 1 - s))
      let mut S ← mkAppNS v.getAppFn args
      for k in [0:m] do S ← mkLambdaS `a .default ns[m - 1 - k]!.pre.Y S
      pure S
  return some (← applyInst i ns v S)

end

/-- `f'` and a proof of `goal f'` for `goal = @R K _ X _ _ Y _ _ f`, the relation applied to
everything but the output. Nothing is checked: the consumer's kernel check is the only check. -/
def synthFwd (goal : Expr) : MetaM Result := SymM.run do
  let goal ← shareCommon goal
  let .app goalPre f := goal | throwError "data_synth: not a goal{indentExpr goal}"
  let some rel ← getRelDecl? goalPre.getAppFn.constName
    | throwError "data_synth: not a registered relation{indentExpr goal}"
  -- `f` as `fun x => body`; an eta-reduced `f` is expanded
  let (xn, X, body) ← match f with
    | .lam xn X body _ => pure (xn, X, body)
    | _ =>
      let .forallE xn X _ _ ← Sym.inferType f
        | throwError "data_synth: not a function{indentExpr f}"
      pure (xn, X, ← mkAppS f (← mkBVarS 0))
  let (x, dx) := (← mkFVarS (← mkFreshFVarId), ← mkFVarS (← mkFreshFVarId))
  let lctx := (← getLCtx).mkLocalDecl x.fvarId! xn X
  let ctx : Ctx := { rel, instArgs := ← rel.instArgs, goalPre, X, x, dx }
  let run : FwdM Result := do
    let g ← canon (← getPre goalPre)
    discard <| leafNode .id goalPre x
    let n ← visit body #[x]
    let s ← get
    let bx : Binder := { fvarId := x.fvarId!, name := xn, type := X }
    let bdx : Binder := { fvarId := dx.fvarId!, name := xn.appendAfter "'", type := X }
    let f' ← closeTelescope (#[bx, bdx] ++ s.outs) n.p
    -- `A`, `B` and the head of the proof under the declarations, then the declarations
    let N := s.decls.size
    let A ← closeTelescope (s.decls ++ #[bx] ++ s.eqA) n.e N
    let B ← closeTelescope (s.decls ++ #[bx, bdx] ++ s.eqB) n.e' N
    let head ← mkAppNS (← mkConstS ``fwdTransport [← Sym.getLevel X, g.uY, g.uP])
      #[X, g.Y, g.P, goalPre, n.F, f, n.F', f', n.h]
    let proof ← closeTelescope s.decls (← mkAppS₂ (← closeTelescope s.decls head N) A B)
    return { «out» := f', proof, stats := s.stats }
  (run ctx).run' { lctx }

end NumLeanAD.DataSynth
