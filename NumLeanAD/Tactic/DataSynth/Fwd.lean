module

public meta import Lean
public meta import NumLeanAD.Tactic.DataSynth.Rule
public meta import NumLeanAD.Tactic.DataSynth.Close
public import NumLeanAD.Tactic.DataSynth.Attr

/-!
# Forward engine

`synthFwd goal` for `goal = @R K _ X _ _ Y _ _ f` returns `f'` and a proof of `goal f'`. The
strategy is the one of the spike (plan note, Phase 1): function variables, connected to the
statement by per-binding equalities. A *node* stands for `x` or for one processed value `v` of
`f = fun x => body`: its atom `y` in open terms, its output variable `p`, the function variables
`F`, `F'`, `h : R K F F'` and the equations `e : F x = y`, `e' : F' x dx = p`. One rule application
appends O(1) declarations to four telescopes, each closed once at the end:

* the proof: `let F := rule.fn args; let F' := rule.out args; have h := thm args`;
* `f'`: `fun x dx => …; let p := <body of rule.out at x, dx and the slots' p>; …`;
* `A`, under `x`: the source's `let y := v` and `have e := congrSlots (c ·) e₁ …`;
* `B`, under `x dx`: the `let p := …` of `f'` and `have e' := congrSlots G e₁' …`, where `G` is
  the body of `rule.out` as a function of the slots' outputs, built once per rule instance.

The proof ends in `fwdTransport R h A B`. The kernel checks an equation by one unfolding of each
side and identifies the let telescopes of `f` and `f'` with `A` and `B` by zeta. Nothing is checked
here, no instance is synthesized and no definitional equality is tested by `Meta`: instances come
from the match and from the rules' conclusions, so `Stats.isDefEqFallbacks` and
`Stats.instSyntheses` stay 0 and there is no helper for either yet.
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

/-- A rule at the values of its pattern variables: `outBody` is the body of `out` at `x`, `dx`
with the slots' outputs as loose bvars, `congA = @congrSlots Y₁ … Y` and
`congB = @congrSlots P₁ … P G`. -/
structure RuleInst where
  tmpl : Tmpl
  pre : Pre
  (outBody congA congB : Expr)

structure Ctx where
  rel : RelDecl
  instArgs : Array Nat
  (X x dx : Expr)

structure State where
  stats : Stats := {}
  /-- The local context: the caller's, `x` and the atoms. -/
  lctx : LocalContext
  (decls outs eqA eqB : Array Binder := #[])
  /-- The nodes by the pointer of the open value and by the atom. -/
  memo : Std.HashMap ExprPtr Node := {}
  atoms : Std.HashMap FVarId Node := {}
  pres : Std.HashMap ExprPtr Pre := {}
  tmpls : Std.HashMap (Name × List Level) Tmpl := {}
  insts : Std.HashMap (Name × Array ExprPtr) RuleInst := {}

abbrev FwdM := ReaderT Ctx <| StateRefT State SymM

def unsupported (e : Expr) : FwdM α := do
  withLCtx (← get).lctx (← getLocalInstances) do
    throwError "data_synth: not supported yet{indentExpr e}"

def newVar : FwdM Expr := do mkFVarS (← mkFreshFVarId)

def bind (x : Expr) (name : Name) (type : Expr) (value : Expr) (nondep := false) : Binder :=
  { fvarId := x.fvarId!, name, type, value? := some value, nondep }

def getPre (pre : Expr) : FwdM Pre := do
  if let some r := (← get).pres[(⟨pre⟩ : ExprPtr)]? then return r
  let β ← Sym.inferType pre
  let .forallE _ fT (.forallE _ f'T _ _) _ := β | unsupported pre
  let (.forallE _ _ Y _, .forallE _ _ (.forallE _ _ P _) _) := (fT, f'T) | unsupported pre
  if f'T.hasLooseBVars || Y.hasLooseBVars || P.hasLooseBVars then unsupported pre
  let (uY, uP) := (← Sym.getLevel Y, ← Sym.getLevel P)
  let insts ← (← read).instArgs.mapM fun i => Typed.infer (pre.getArg! i)
  let r : Pre := {
    pre, fT, f'T, Y, uY, P, uP
    eqY := ← mkAppS (← mkConstS ``Eq [uY]) Y, eqP := ← mkAppS (← mkConstS ``Eq [uP]) P
    preT := { e := pre, ty := β, lvl := ← Sym.getLevel β }, insts := ← share (mkInsts insts) }
  modify fun s => { s with pres := s.pres.insert ⟨pre⟩ r }
  return r

def getTmpl (r : Rule) (us : List Level) : FwdM Tmpl := do
  if let some t := (← get).tmpls[(r.thmName, us)]? then return t
  let inst (e : Expr) := shareCommonWithoutChecks (e.instantiateLevelParams r.levelParams us)
  let t : Tmpl := {
    thm := ← mkConstS r.thmName us, pre := ← inst r.pre, fn := ← inst r.fn, «out» := ← inst r.out }
  modify fun s => { s with tmpls := s.tmpls.insert (r.thmName, us) t }
  return t

def congrSlots (us : List Level) (args : Array Expr) : FwdM Expr := do
  match args.size with
  | 2 => mkAppNS (← mkConstS ``congrSlots₁ us) args
  | 3 => mkAppNS (← mkConstS ``congrSlots₂ us) args
  | _ => throwError "data_synth: not supported yet: a rule with {args.size - 1} function arguments"

/-- The rule `r` at the match `res`, whose slots are filled by `ns`. -/
def getInst (r : Rule) (res : MatchUnifyResult) (ns : Array Node) : FwdM RuleInst := do
  let key := (r.thmName, r.args.filterMap fun | .var k => some ⟨res.args[k]!⟩ | _ => none)
  if let some i := (← get).insts[key]? then return i
  let c ← read
  let tmpl ← getTmpl r (res.us.take r.levelParams.length)
  -- markers for the slots; the output of slot `i` is `fun _ _ => aᵢ`
  let as ← ns.mapM fun _ => newVar
  let bad ← newVar
  let margs ← r.args.mapM fun
    | .var k => pure res.args[k]!
    | .slotOut i => do mkLambdaS `x .default c.X (← mkLambdaS `dx .default c.X as[i]!)
    | _ => pure bad
  let pre ← getPre (← instantiateRevS tmpl.pre margs)
  let body ← instantiateRevBetaS tmpl.out.bindingBody!.bindingBody! (margs ++ #[c.x, c.dx])
  if (body.find? (· == bad)).isSome then unsupported tmpl.out
  let G ← closeTelescope
    (as.mapIdx fun i a => { fvarId := a.fvarId!, name := `a, type := ns[i]!.pre.P }) body
  let congA ← congrSlots (ns.toList.map (·.pre.uY) ++ [pre.uY]) (ns.map (·.pre.Y) |>.push pre.Y)
  let congB ← mkAppS (← congrSlots (ns.toList.map (·.pre.uP) ++ [pre.uP])
    (ns.map (·.pre.P) |>.push pre.P)) G
  let i : RuleInst := { tmpl, pre, outBody := G.getLambdaBody, congA, congB }
  modify fun s => { s with insts := s.insts.insert key i }
  return i

/-- Registers a node (of the value `value?`) with its key entry in the tables. -/
def addNode (n : Node) (value? : Option Expr) : FwdM Node := do
  let pre := n.pre
  let slot ← share (mkSlotCore { e := n.atom, ty := pre.Y, lvl := pre.uY } pre.preT pre.insts)
  let n := { n with slot }
  modify fun s => { s with
    stats.nodes := s.stats.nodes + 1
    atoms := s.atoms.insert n.atom.fvarId! n
    memo := match value? with | some v => s.memo.insert ⟨v⟩ n | none => s.memo }
  return n

/-- A new node for the value `v`: the rule `r` at the match `res` with the slots `ns`. -/
def applyRule (r : Rule) (res : MatchUnifyResult) (ns : Array Node) (v : Expr) : FwdM Node := do
  let c ← read
  let i ← getInst r res ns
  let pre := i.pre
  let targs ← r.args.mapM fun
    | .var k => pure res.args[k]!
    | .slotFn i => pure ns[i]!.F
    | .slotOut i => pure ns[i]!.F'
    | .slotProof i => pure ns[i]!.h
    | .side => unsupported v
  let (F, F', h, y, p, e, e') :=
    (← newVar, ← newVar, ← newVar, ← newVar, ← newVar, ← newVar, ← newVar)
  let dF := bind F `F pre.fT (← instantiateRevS i.tmpl.fn targs)
  let dF' := bind F' `F' pre.f'T (← instantiateRevS i.tmpl.out targs)
  let dh := bind h `h (← mkAppS₂ pre.pre F F') (← mkAppNS i.tmpl.thm targs) true
  let (Fx, F'xdx) := (← mkAppS F c.x, ← mkAppS₂ F' c.x c.dx)
  -- `e : F x = y` by congruence of the application without its slots, `e'` by congruence of `G`
  let sides (f g : Node → Expr) := ns.foldl (init := #[]) fun as n => as.push (f n) |>.push (g n)
  let eA ← mkAppNS (← mkAppS i.congA (v.getBoundedAppFn ns.size))
    (sides (·.Fx) (·.atom) ++ ns.map (·.e))
  let eB ← mkAppNS i.congB (sides (·.F'xdx) (·.p) ++ ns.map (·.e'))
  let dy := bind y `y pre.Y v
  let de := bind e `e (← mkAppS₂ pre.eqY Fx y) eA true
  let dp := bind p `p pre.P (← instantiateRevS i.outBody (ns.map (·.p)))
  let de' := bind e' `e (← mkAppS₂ pre.eqP F'xdx p) eB true
  modify fun s => { s with
    lctx := s.lctx.mkLocalDecl y.fvarId! `y pre.Y
    decls := s.decls.push dF |>.push dF' |>.push dh, outs := s.outs.push dp
    eqA := s.eqA.push dy |>.push de, eqB := s.eqB.push dp |>.push de' }
  addNode { atom := y, p, F, F', h, Fx, e, F'xdx, e', pre, slot := y } v

/-- The node of the open value `v : ty`: an application of a constant to atoms, by a `fn` rule. -/
def visitApp (v ty : Expr) : FwdM Node := do
  if let some n := (← get).memo[(⟨v⟩ : ExprPtr)]? then return n
  let .const head _ := v.getAppFn | unsupported v
  -- the slots: the arguments that are atoms; they have to be the last arguments
  let s ← get
  let mut ns : Array Node := #[]
  for a in v.getAppArgs do
    if let some n := a.fvarId?.bind (s.atoms[·]?) then ns := ns.push n; continue
    unless ns.isEmpty do unsupported v
    if a.hasFVar then
      -- an argument with free variables has to be one of the caller's
      let some m ← withLCtx s.lctx (← getLocalInstances) (getMaxFVar? a) | continue
      if s.atoms.contains m then unsupported v
  if ns.isEmpty then unsupported v
  let key ← share (mkKey { e := v, ty, lvl := ← Sym.getLevel ty } (ns.map (·.slot)))
  for r in ← getRules (← read).rel.name head do
    unless r.kind == .fn && r.entries == Array.range ns.size do continue
    if let some res ← r.pattern.match? key (zetaDelta := false) then
      return ← applyRule r res ns v
  unsupported v

/-- The node of `e : ty` under the environment `env` (bound variable ↦ atom): a spine of `let`s
whose values and result are variables or applications. -/
partial def visit (e : Expr) (env : Array Expr) (ty : Expr) : FwdM Node := do
  match e with
  | .letE _ t v b _ =>
    let n ← visit v env (← instantiateRevS t env)
    visit b (env.push n.atom) ty
  | .mdata _ e => visit e env ty
  | .bvar i =>
    let some n := (← get).atoms[env[env.size - 1 - i]!.fvarId!]? | unsupported e
    return n
  | _ => visitApp (← instantiateRevS e env) ty

/-- The universe levels and the arguments of the rule `r` from the prefix `pre` of its conclusion,
which has to state every argument as a bare variable (the `id` rule). -/
def argsOfPre (r : Rule) (pre : Expr) : Option (List Level × Array Expr) := do
  let (.const _ tls, .const _ ls) := (r.pre.getAppFn, pre.getAppFn) | none
  let us ← r.levelParams.mapM fun n => (tls.zip ls).findSome? fun (t, l) =>
    if t == .param n then some l else none
  let mut args : Array (Option Expr) := Array.replicate r.numArgs none
  for t in r.pre.getAppArgs, a in pre.getAppArgs do
    if let .bvar k := t then
      if args[r.numArgs - 1 - k]!.isNone then args := args.set! (r.numArgs - 1 - k) a
  return (us, ← args.mapM id)

/-- The node of `x`, from the `id` rule: `I`, `I'`, `hI`, `e : I x = x`, `e' : I' x dx = p`, where
`p` is the output of the rule at `x`, `dx` (no binding). -/
def idNode (goalPre : Expr) : FwdM Node := do
  let c ← read
  let some r ← getLambdaRule? c.rel.name .id | unsupported goalPre
  let some (us, args) := argsOfPre r goalPre | unsupported goalPre
  let t ← getTmpl r us
  let pre ← getPre (← instantiateRevS t.pre args)
  let (F, F', h, e, e') := (← newVar, ← newVar, ← newVar, ← newVar, ← newVar)
  let p ← instantiateRevBetaS t.out.bindingBody!.bindingBody! (args ++ #[c.x, c.dx])
  let (Fx, F'xdx) := (← mkAppS F c.x, ← mkAppS₂ F' c.x c.dx)
  let refl (u : Level) (α a : Expr) := do mkAppS₂ (← mkConstS ``Eq.refl [u]) α a
  let decls := #[bind F `I pre.fT (← instantiateRevS t.fn args),
    bind F' `I' pre.f'T (← instantiateRevS t.out args),
    bind h `hI (← mkAppS₂ pre.pre F F') (← mkAppNS t.thm args) true]
  let eqA := #[bind e `e (← mkAppS₂ pre.eqY Fx c.x) (← refl pre.uY pre.Y c.x) true]
  let eqB := #[bind e' `e (← mkAppS₂ pre.eqP F'xdx p) (← refl pre.uP pre.P p) true]
  modify fun s => { s with decls, eqA, eqB }
  addNode { atom := c.x, p, F, F', h, Fx, e, F'xdx, e', pre, slot := c.x } none

/-- `f'` and a proof of `goal f'` for `goal = @R K _ X _ _ Y _ _ f`, the relation applied to
everything but the output. Nothing is checked: the consumer's kernel check is the only check. -/
def synthFwd (goal : Expr) : MetaM Result := SymM.run do
  let goal ← shareCommon goal
  let .app goalPre f := goal | throwError "data_synth: not a goal{indentExpr goal}"
  let some rel ← getRelDecl? goalPre.getAppFn.constName
    | throwError "data_synth: not a registered relation{indentExpr goal}"
  let .lam xn X body _ := f | throwError "data_synth: not supported yet{indentExpr f}"
  let (x, dx) := (← mkFVarS (← mkFreshFVarId), ← mkFVarS (← mkFreshFVarId))
  let lctx := (← getLCtx).mkLocalDecl x.fvarId! xn X
  let ctx : Ctx := { rel, instArgs := ← rel.instArgs, X, x, dx }
  let run : FwdM Result := do
    let g ← getPre goalPre
    discard <| idNode goalPre
    let n ← visit body #[x] g.Y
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
