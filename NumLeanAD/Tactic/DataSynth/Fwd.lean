module

public meta import Lean
public meta import NumLeanAD.Tactic.DataSynth.Rule
public meta import NumLeanAD.Tactic.DataSynth.Close
public meta import NumLeanAD.Tactic.DataSynth.Emit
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
* `f'`: `fun x dx => …; let y₁ := …; let y₂ := …; …`, the bindings that the smart constructor
  emits for the body of `rule.out` at `x`, `dx` and the slots' `p`; the node's `p` is the
  materialized value, a pair of atoms `(y₁, y₂)` (or of the variables and atoms it reduced to);
* `A`, under `x`: `let y := v` in atom form and `have e := congrSlots (c ·) e₁ …`;
* `B`, under `x dx`: the emitted bindings of `f'` and `have e' := congrSlots G e₁' …`, where `G`
  is the body of `rule.out` as a function of the slots' outputs, built once per rule instance.

`x` and constants are nodes of the `id` and `const` rules; `(x, dx)` and `(c, 0)` go through the
smart constructor too (a non-atomic constant is bound once, `0` is an atom). A `simple` rule on an
argument other than `x` is the `comp` rule with the `simple` rule for its outer function. The
proof ends in `fwdTransport R h A B`. The kernel checks an equation by one unfolding of each side
and identifies the let telescopes of `f` and `f'` with `A` and `B` by zeta.

The output is normalized on emit (`Emit.lean`): the body of the rule's output at the slots'
pairs is emitted through `emitValue` into the engine's scope, with the engine's variable supply,
so its lets are hoisted, its projections of the slots' pairs reduce, its aliases vanish and its
pair is virtual: only the components are bound. `f'` returns the tuple `(y₁, y₂)` (`Node.p`), but
the proof side never contains it, since it grows with the node's depth on a product family and
closing it would be O(depth) per binder: `B` binds a kernel-only variable `qv := T`, where `T`
is `p` with the slots' outputs and their sub-tuples replaced by their `qv` and its projections
(`nameOut`), and `e' : F' x dx = qv` is the congruence over the raw body at the slots' `qv`
(the kernel identifies it with `T` by zeta of `qv` and the bindings and projection reduction:
local). The final equation of `B` is identified with `f'` by the kernel, by zeta of the lets of
both sides and projection reduction. `f'` is closed without its dead bindings; `A`, `B` and the
proof may keep them (kernel-only: a dead let is harmless under zeta).
With `normalize := false` the Phase 1 output `let p := <raw body>` is kept, for the oracle
comparison. The time in the emitter is `Stats.emitNanos`, its visits `Stats.emitVisits`. The
emission of a rule instance's output body depends only on the instance and the shape of the slots'
outputs (tuples of atoms, numerals included), so the first node of a shape is emitted and the
package (bindings, twins, equalities, `p`, `praw`, proof) abstracted over the variables of its
slots' outputs, and the later ones instantiate that telescope (`emitNode`, `Stats.emitCached`): a
node costs a few `instantiateRev` calls instead of a walk of the body.
With `simp` (and `normalize`), the emitter runs its propositional tier (`Emit.lean`) under the
engine's context: a node's emission adds its twins, `Hₖ` and `qv` to `B` before `e'`, which then
goes through the node proof `s : praw = p` by `Eq.trans` (the kernel identifies the congruence's
raw output with `praw` by zeta of the twins). Nothing is checked here. Counters:
`Stats.isDefEqFallbacks` is the number of `Meta.isDefEq` results the matcher cached for instance
arguments (`Sym.State.defEqI`, by pointer pair) and `Stats.instSyntheses` the growth of `Meta`'s
instance cache over the run, both read once at the end; instances come from the match and from
the rules' conclusions, for the type of a constant from `synthInst` (once per type and class),
and for a firing rewrite from the simp theorem's instance arguments.

Cost model (the engine is interpreted; see the plan note). A rule at given universe levels is
compiled once per run into an `InstTmpl` by running the construction on placeholder variables and
abstracting them: a rule instance (a new value of the pattern variables, for instance a new
product type) is then one instantiation of `instPack`, and a node one instantiation of
`nodePack`. The terms of the declarations are instantiated with `Expr.instantiateRev` rather than
the sharing builders: they are only closed, never matched or memoized, and everything the engine
matches or memoizes (open bodies, atoms, keys, prefixes, types) stays maximally shared. The
engine's variables are `varBase.k` with dense `k`, so `closeTelescope` finds their positions
through an array. `f'` is hash-consed when closed; the proof, consumed by the kernel only, is not.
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
  /-- The instance templates built: one per rule and universe levels, independent of the input's
  size. -/
  templates : Nat := 0
  /-- Nanoseconds spent in the emitter (`Emit.lean`), and its visited template nodes. -/
  emitNanos : Nat := 0
  emitVisits : Nat := 0
  /-- The nodes whose output was the instantiation of a compiled emission (`emitNode`). -/
  emitCached : Nat := 0
  /-- The rewrites of the propositional tier that fired (a cached emission counts its own). -/
  rewrites : Nat := 0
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

/-- A node: `Fx = F x`, `e : F x = atom`, `F'xdx = F' x dx`, `e' : F' x dx = qv`; `slot` is the key
entry of `atom`. `p` is the output as a tuple of atoms (what `f'` returns and the emitter
registers), `qv` the output as the proof side names it: a variable bound in `B` to `nameOut p`
(`p` itself for the leaves), so that no term of the proof side contains a tuple that grows with
the node's depth. -/
structure Node where
  (atom p qv F F' h Fx e F'xdx e' slot : Expr)
  pre : Pre
  deriving Inhabited

/-- A rule at its universe levels: the theorem and the templates, maximally shared. -/
structure Tmpl where
  (thm pre fn «out» : Expr)

/-- A rule (after a `simple` rule: the `comp` rule) at given universe levels, as templates over
the values of its pattern variables (`numVars` loose bvars, in the order of
`MatchUnifyResult.args`), built once by running the construction on placeholder variables and
abstracting them. `instPack` holds the pieces of the prefix of the conclusion (`Pre`);
`nodePack` holds the terms of one node over the values and the node's inputs: for every slot
its `F`, `F'`, `h`, `Fx`, `atom`, `e`, `F'xdx`, `p`, `e'`, then the node's `F`, `F'`, `h`, `y`,
`e`, `e'` and the congruence function `S` (the node's `p` is not an input: without slots, `e'`
is `@Eq.refl P`, applied to `p` by `applyInst`). One `instantiateRevS` per new type and one per
node replace the construction. -/
structure InstTmpl where
  /-- `pack pre fT f'T Y P eqY eqP β insts` over the variables. -/
  instPack : Expr
  /-- `pack F.value F'.value h.value Fx F'xdx e.value e'.value p.value` over the variables and
  the inputs. -/
  nodePack : Expr
  numSlots : Nat
  (uY uP uβ : Level)

/-- A rule instance: the template at the values of the variables, and the prefix all nodes of
its codomain use. -/
structure RuleInst where
  /-- The key in `State.insts`. -/
  key : Name × Array Expr
  tmpl : InstTmpl
  vars : Array Expr
  pre : Pre

structure Ctx where
  rel : RelDecl
  instArgs : Array Nat
  (goalPre X x dx : Expr)
  /-- The engine's variables are `varBase.k` with dense `k`: `closeTelescope` finds their
  positions by the serial. -/
  varBase : Name
  /-- Normalize the output on emit; `false` binds the raw output of each node as `let p := …`. -/
  normalize : Bool
  /-- The simp set of the emitter's propositional tier, if it is on. -/
  simp? : Option Sym.Simp.Theorems

/-- The `comp` rule `fun x => f (g x)` of the relation, read once: the rule, the premise of `f` and
of `g` as (function, output, proof) positions, and the prefixes of the two premises over the
arguments as loose bvars. -/
structure CompRule where
  rule : Rule
  (f g : Nat × Nat × Nat)
  /-- The relations of the two premises (`HasRevFDerivUpdate.comp_rule` has a `HasRevFDeriv` one). -/
  (fRel gRel : Name)
  (pf pg : Expr)

/-- A compiled emission: `fun leaves => let b₁ := …; …; pack p (praw proof)?` with `nb` bindings
of `f'`, then `nt` twins, then the `Hₖ`; `rewrites` fired in it. -/
structure Compiled where
  (tele : Expr) (nb nt rewrites : Nat)

structure State where
  stats : Stats := {}
  /-- The next variable serial. -/
  nextVar : Nat := 2
  /-- The tuples that `emitOut` returned, by the pointer of their term, with their values: the
  next node's output body contains them, and the emitter must not walk or rebuild them. -/
  pairs : Std.HashMap ExprPtr Value := {}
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
  /-- The instance templates by theorem (`thm ++ comp` for a `simple` rule through `comp`) and
  levels. -/
  instTmpls : Std.HashMap (Name × List Level) InstTmpl := {}
  comp? : Option CompRule := none
  /-- The rule instances by theorem and the values of its pattern variables (shared, so equal
  values are the same pointer). -/
  insts : Std.HashMap (Name × Array Expr) RuleInst := {}
  /-- The emission of a rule instance's output body for the shape of its slots' outputs
  (`emitNode`). -/
  compiled : Std.HashMap ((Name × Array Expr) × Array Nat × Array Expr) Compiled := {}

abbrev FwdM := ReaderT Ctx <| StateRefT State SymM

def inCtx (k : SymM α) : FwdM α := do withLCtx (← get).lctx (← getLocalInstances) k

def unsupported (e : Expr) : FwdM α :=
  inCtx <| throwError "data_synth: not supported yet{indentExpr e}"

def noRule (e : Expr) : FwdM α := do
  let rel := (← read).rel.name
  inCtx <| throwError "data_synth: no rule for {e.getAppFn} among the rules of {rel}, in\
    {indentExpr e}"

def newVar : FwdM Expr := do
  let k := (← get).nextVar
  modify fun s => { s with nextVar := k + 1 }
  mkFVarS ⟨.num (← read).varBase k⟩

def bind (x : Expr) (name : Name) (type : Expr) (value : Expr) (nondep := false) : Binder :=
  { fvarId := x.fvarId!, name, type, value? := some value, nondep }

/-- The node's output `p` for the raw output body `v : P` (closed, in the engine's context): with
normalization, `v` goes through the smart constructor as the value `let y : P := v` under an
emitter state on the engine's variable supply, with the tier on if `simp?` is set (under the
engine's context, which keeps the emitter's declarations), and the result is its materialized
term (a pair of atoms) with the binders it emitted and its equalities; without, `let p := v`.
The emitter's time, visits and rewrites go to `Stats`. -/
def emitOut (P v : Expr) : FwdM (Expr × Array Binder × Option NodeEqs) := do
  let c ← read
  unless c.normalize do
    let p ← newVar
    return (p, #[bind p `p P v], none)
  let s ← get
  -- moved out of the state, so that the insertions below do not copy the map
  let pairs ← modifyGet fun s => (s.pairs, { s with pairs := {} })
  let t0 ← IO.monoNanosNow
  let (r, es) ← (show EmitM (Expr × Array Binder × Option NodeEqs) from do
      let (val, r, bs, eqs?) ← emitWithProof `y P v
      if let .pair mk a b none := val then
        modify fun s => { s with pairs := s.pairs.insert ⟨r⟩ (.pair mk a b (some r)) }
      return (r, bs, eqs?)).run {
        varBase := c.varBase, nextVar := s.nextVar, pairs, simp? := c.simp?
        lctx? := c.simp?.map fun _ => s.lctx }
  let t1 ← IO.monoNanosNow
  modify fun s => { s with
    nextVar := es.nextVar, pairs := es.pairs, lctx := es.lctx?.getD s.lctx
    stats.emitNanos := s.stats.emitNanos + (t1 - t0)
    stats.emitVisits := s.stats.emitVisits + es.visits
    stats.rewrites := s.stats.rewrites + es.rewrites }
  return r

/-- The leaves of a tuple of atoms (a leaf is an atom, a node a `Prod.mk`, at most 32 nodes): the
distinct variables in `fvs` in order of first occurrence, the shape in preorder (`1` a pair, `2`
another atom, which is in `others`, `3 + k` the variable `fvs[k]`). -/
partial def tupleLeaves (p : Expr) (acc : Array Expr × Array Nat × Array Expr) :
    Option (Array Expr × Array Nat × Array Expr) :=
  let (fvs, shape, others) := acc
  if 32 < shape.size then none
  else if p.isFVar then
    match fvs.findIdx? (· == p) with
    | some k => some (fvs, shape.push (3 + k), others)
    | none => some (fvs.push p, shape.push (3 + fvs.size), others)
  else if isAtom p then some (fvs, shape.push 2, others.push p)
  else if p.isAppOfArity ``Prod.mk 4 then
    (tupleLeaves (p.getArg! 2) (fvs, shape.push 1, others)).bind (tupleLeaves (p.getArg! 3))
  else none

/-- Whether `p` is a tuple of atoms. -/
partial def isAtomTuple (p : Expr) : Bool :=
  isAtom p || (p.isAppOfArity ``Prod.mk 4 && isAtomTuple (p.getArg! 2) && isAtomTuple (p.getArg! 3))

/-- The value of a tuple of atoms; the top pair knows its term. -/
partial def tupleValue (p : Expr) (top := true) : Value :=
  if p.isAppOfArity ``Prod.mk 4 then
    .pair p.appFn!.appFn! (tupleValue (p.getArg! 2) false) (tupleValue (p.getArg! 3) false)
      (if top then some p else none)
  else .atom p

/-- The output of a node of the rule instance `i` with the slots `ns`, for the raw body `v : P`
(see `emitOut`). The emission of a body depends only on the instance and on the shape of the
slots' outputs (each a tuple of atoms; a numeral leaf is part of the shape, so the rewrites it
causes are too), and its package is the same for any variables: the first node of a shape is
emitted and its package abstracted over the distinct variables of the slots' outputs
(`closeTelescope`); a later one instantiates that telescope (native `instantiateRev`) with its
variables, one fresh variable per binder. Any other node is emitted. -/
def emitNode (i : RuleInst) (ns : Array Node) (P v : Expr) :
    FwdM (Expr × Array Binder × Option NodeEqs) := do
  unless (← read).normalize do return ← emitOut P v
  let some (fvs, shape, others) :=
      ns.foldl (init := some (#[], #[], #[])) fun acc n => acc.bind (tupleLeaves n.p)
    | emitOut P v
  let key := (i.key, shape, others)
  if let some c := (← get).compiled[key]? then
    let t0 ← IO.monoNanosNow
    let mut e := c.tele
    for _ in [0:fvs.size] do e := e.bindingBody!
    let mut vals := fvs
    let mut all : Array Binder := #[]
    while true do
      let .letE n t val b nd := e | break
      let x ← newVar
      let type := t.instantiateRev vals
      let value? := some (val.instantiateRev vals)
      all := all.push { fvarId := x.fvarId!, name := n, type, value?, nondep := nd }
      vals := vals.push x
      e := b
    let args := (e.instantiateRev vals).getAppArgs
    let p := args[0]!
    let eqs? : Option NodeEqs := if args.size == 3 then some {
        twins := all.extract c.nb (c.nb + c.nt), eqs := all.extract (c.nb + c.nt)
        praw := args[1]!, proof := args[2]! } else none
    let bs := all.extract 0 c.nb
    let t1 ← IO.monoNanosNow
    -- the emitter's contract: its atoms are declared while the tier is on
    let declare := (← read).simp?.isSome
    modify fun s => { s with
      pairs := if p.isAppOfArity ``Prod.mk 4 then s.pairs.insert ⟨p⟩ (tupleValue p) else s.pairs
      lctx := if declare then bs.foldl (fun l b => l.mkLocalDecl b.fvarId b.name b.type) s.lctx
        else s.lctx
      stats.emitNanos := s.stats.emitNanos + (t1 - t0)
      stats.emitCached := s.stats.emitCached + 1
      stats.rewrites := s.stats.rewrites + c.rewrites }
    return (p, bs, eqs?)
  let rewrites := (← get).stats.rewrites
  let (p, bs, eqs?) ← emitOut P v
  if isAtomTuple p then
    let lams := fvs.map fun f =>
      ({ fvarId := f.fvarId!, name := Name.mkSimple "_", type := mkSort Level.zero } : Binder)
    let (es, pack) := match eqs? with
      | some e => (e.twins ++ e.eqs, #[p, e.praw, e.proof])
      | none => (#[], #[p])
    let tele ← closeTelescope (lams ++ bs ++ es) (mkAppN (.sort .zero) pack)
    let c : Compiled := {
      tele, nb := bs.size, nt := eqs?.elim 0 (·.twins.size)
      rewrites := (← get).stats.rewrites - rewrites }
    modify fun s => { s with compiled := s.compiled.insert key c }
  return (p, bs, eqs?)

/-- `p` as the proof side names it: a slot's output tuple and its sub-tuples to depth 2 (what a
rule's output projects: `y`, `dy` and their components) replaced, by pointer, by the slot's `qv`
and its projections; the rest is the rule's own tuple, so the term has the size of the rule's
output. -/
partial def nameOut (p : Expr) (ns : Array Node) : Expr :=
  let rec names (t q : Expr) (d : Nat) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
    if t.isAppOfArity ``Prod.mk 4 && d > 0 then
      names (t.getArg! 3) (.proj ``Prod 1 q) (d - 1)
        (names (t.getArg! 2) (.proj ``Prod 0 q) (d - 1) (acc.push (t, q)))
    else acc
  let nm := ns.foldl (init := #[]) fun acc n => if n.qv.isFVar then names n.p n.qv 3 acc else acc
  let rec go (t : Expr) : Expr :=
    if let some (_, q) := nm.find? fun (s, _) => (⟨s⟩ : ExprPtr) == ⟨t⟩ then q
    else if t.isAppOfArity ``Prod.mk 4 then
      mkApp2 t.appFn!.appFn! (go (t.getArg! 2)) (go (t.getArg! 3))
    else t
  go p

/-- `e' : F' x dx = rhs` from `base : F' x dx = mid`: `base` itself, or through the emission's
`s : praw = p` by `Eq.trans` (the kernel identifies `mid` with `praw` by zeta of the twins and
`p` with `rhs` by zeta of `qv`). -/
def eqOut (pre : Pre) (F'xdx mid rhs base : Expr) : Option NodeEqs → Expr
  | none => base
  | some eqs => mkApp6 (mkConst ``Eq.trans [pre.uP]) pre.P F'xdx mid rhs base eqs.proof

/-- The only place the engine synthesizes instances; `preOf` calls it once per type and class
(the tier's rewrites synthesize their lemmas' instances through `Meta`'s cache as well: all are
counted by `Stats.instSyntheses` at the end of the run). -/
def synthInst (type : Expr) : FwdM Expr := do
  let some i ← Sym.synthInstance? type
    | throwError "data_synth: failed to synthesize{indentExpr type}"
  shareCommon i

/-- The number of entries of `Meta`'s instance cache. -/
def instCacheSize : MetaM Nat := return (← getThe Meta.State).cache.synthInstance.toList.length

/-- A hypothesis that is neither a premise nor an instance: closed with `sorry` (what `mkSorry`
gives for a proposition), as the naive synthesizer does, until there is a discharger. -/
def discharge (type : Expr) : FwdM Expr := do
  mkAppS₂ (← mkConstS ``sorryAx [.zero]) type (← mkConstS ``Bool.false)

/-- The prefix `pre` read once (under the engine's context: the prefix of a template is over
placeholder variables). -/
def getPre (pre : Expr) : FwdM Pre := do
  if let some r := (← get).pres[(⟨pre⟩ : ExprPtr)]? then return r
  let β ← inCtx (Sym.inferType pre)
  let .forallE _ fT (.forallE _ f'T _ _) _ := β | unsupported pre
  let (.forallE _ _ Y _, .forallE _ _ (.forallE _ _ P _) _) := (fT, f'T) | unsupported pre
  if f'T.hasLooseBVars || Y.hasLooseBVars || P.hasLooseBVars then unsupported pre
  let (uY, uP) := (← inCtx (Sym.getLevel Y), ← inCtx (Sym.getLevel P))
  -- `Sym.inferType`, not `Typed.infer`: `Meta`'s cache would return copies of deep types
  let insts ← (← read).instArgs.mapM fun i => do
    let e := pre.getArg! i
    let ty ← inCtx (Sym.inferType e)
    return { e, ty, lvl := ← inCtx (Sym.getLevel ty) : Typed }
  let r : Pre := {
    pre, fT, f'T, Y, uY, P, uP
    eqY := ← mkAppS (← mkConstS ``Eq [uY]) Y, eqP := ← mkAppS (← mkConstS ``Eq [uP]) P
    preT := { e := pre, ty := β, lvl := ← inCtx (Sym.getLevel β) }, insts := ← share (mkInsts insts) }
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
  let raw ← instantiateRevBetaS t.out.bindingBody!.bindingBody! (args ++ #[c.x, c.dx])
  -- without normalization the leaf's output is the term itself, unbound
  let (p, bs, eqs?) ← if c.normalize then emitOut pre.P raw else pure (raw, #[], none)
  let (Fx, F'xdx) := (← mkAppS F c.x, ← mkAppS₂ F' c.x c.dx)
  let refl (u : Level) (α a : Expr) := do mkAppS₂ (← mkConstS ``Eq.refl [u]) α a
  let dF := bind F `F pre.fT (← instantiateRevS t.fn args)
  let dF' := bind F' `F' pre.f'T (← instantiateRevS t.out args)
  let dh := bind h `h (← mkAppS₂ pre.pre F F') (← mkAppNS t.thm args) true
  let de := bind e `e (← mkAppS₂ pre.eqY Fx atom) (← refl pre.uY pre.Y atom) true
  -- `F' x dx` is `praw` (or `p`) by beta and zeta: `rfl`, then the node proof if there is one
  let mid := eqs?.elim p (·.praw)
  let de' := bind e' `e (← mkAppS₂ pre.eqP F'xdx p)
    (eqOut pre F'xdx mid p (← refl pre.uP pre.P mid) eqs?) true
  let es := eqs?.elim #[] fun e => e.twins ++ e.eqs
  modify fun s => { s with
    decls := s.decls.push dF |>.push dF' |>.push dh, outs := s.outs ++ bs
    eqA := s.eqA.push de, eqB := s.eqB ++ bs ++ es |>.push de' }
  addNode { atom, p, qv := p, F, F', h, Fx, e, F'xdx, e', pre, slot := atom } atom

/-- `args` with the side conditions discharged. -/
def withSides (sides : Array (Nat × Expr)) (args : Array Expr) : FwdM (Array Expr) := do
  let mut args := args
  for (j, t) in sides do
    args := args.set! j (← discharge (← instantiateRevS t args))
  return args

/-- The side conditions of `r` at the levels `us`: position and type over the arguments as loose
bvars. -/
def sidesOf (r : Rule) (us : List Level) : FwdM (Array (Nat × Expr)) := do
  let mut sides := #[]
  if r.args.contains .side then
    let types ← argTypes r
    for h : j in [0:r.args.size] do
      if r.args[j] == .side then
        sides := sides.push (j, ← shareCommonWithoutChecks
          (types[j]!.instantiateLevelParams r.levelParams us))
  return sides

/-- The pieces of the instance of `tmpl` at `args` whose slots (positions of function, output and
proof) have the prefixes `spres`: the prefix of the conclusion, the body of the output at `x`,
`dx` with the slots' outputs as loose bvars, and the congruence heads `congA`, `congB`. -/
def mkInstCore (tmpl : Tmpl) (args : Array Expr) (slots : Array (Nat × Nat × Nat))
    (spres : Array Pre) : FwdM (Pre × Expr × Expr × Expr) := do
  let c ← read
  -- markers for the slots: the output of slot `i` is `fun _ _ => aᵢ`; the function and the proof
  -- must not occur in the output
  let as ← spres.mapM fun _ => newVar
  let bad ← newVar
  let mut margs := args
  for (f, o, h) in slots, a in as do
    let a ← mkLambdaS `x .default c.X (← mkLambdaS `dx .default c.X a)
    margs := margs.set! f bad |>.set! o a |>.set! h bad
  let pre ← getPre (← instantiateRevS tmpl.pre margs)
  let body ← instantiateRevBetaS tmpl.out.bindingBody!.bindingBody! (margs ++ #[c.x, c.dx])
  if body.containsFVar bad.fvarId! then unsupported tmpl.out
  if spres.isEmpty then return (pre, body, body, body)
  let G ← closeTelescope
    (as.mapIdx fun i a => { fvarId := a.fvarId!, name := `a, type := spres[i]!.P }) body
  let congA ← congrSlots (spres.toList.map (·.uY) ++ [pre.uY]) (spres.map (·.Y) |>.push pre.Y)
  let congB ← mkAppS (← congrSlots (spres.toList.map (·.uP) ++ [pre.uP])
    (spres.map (·.P) |>.push pre.P)) G
  return (pre, G.getLambdaBody, congA, congB)

/-- Placeholders for the pattern variables of `r` at the levels `us`: fresh variables declared
with their types in the engine's context (the context is restored by the caller). Returns the
variables, the theorem's arguments with a dummy at the other positions, and the theorem's
binder types over the preceding arguments. -/
def varPlaceholders (r : Rule) (us : List Level) : FwdM (Array Expr × Array Expr × Array Expr) := do
  let type ← shareCommonWithoutChecks
    ((← getAsyncConstInfo r.thmName).sig.get.type.instantiateLevelParams r.levelParams us)
  let types := binderTypes type r.numArgs
  let mut vars := #[]
  let mut phs := #[]
  for j in [0:r.numArgs] do
    match r.args[j]! with
    | .var _ =>
      let v ← newVar
      let ty ← instantiateRevS types[j]! phs
      modify fun s => { s with lctx := s.lctx.mkLocalDecl v.fvarId! `v ty }
      vars := vars.push v
      phs := phs.push v
    | _ => phs := phs.push default
  return (vars, phs, types)

/-- The templates, arguments, slots, side conditions and slot prefixes of the rule `r` (`fn`, or
`simple` at `x`) over the placeholders `vars`/`phs`. -/
def rulePieces (r : Rule) (us : List Level) (vars phs types : Array Expr) :
    FwdM (Tmpl × Array Expr × Array (Nat × Nat × Nat) × Array (Nat × Expr) × Array Pre) := do
  let args := r.args.map fun | .var k => vars[k]! | _ => default
  let idx (s : ArgSource) := (r.args.idxOf? s).getD 0
  let slots := (Array.range r.numSlots).map fun i =>
    (idx (.slotFn i), idx (.slotOut i), idx (.slotProof i))
  -- the prefix of the premise of each slot: its proof's type without the function and the output
  let spres ← slots.mapM fun (_, _, h) => do
    getPre (← instantiateRevS types[h]!.appFn!.appFn! (phs.extract 0 h))
  return (← getTmpl r us, args, slots, ← sidesOf r us, spres)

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
  let prem (j : Nat) : FwdM (Option ((Nat × Nat × Nat) × Expr × Name)) :=
    (Array.range n).findSomeM? fun h => do
      let ty := types[h]!
      let some S := ty.getAppFn.constName? | return none
      let some d ← getRelDecl? S | return none
      if ty.isAppOfArity S d.nargs && ty.appFn!.appArg! == .bvar (n - 1 - j) then
        return some ((j, n - 1 - ty.appArg!.bvarIdx!, h), ty.appFn!.appFn!, S)
      else return none
  let (some (f, pf, fRel), some (g, pg, gRel)) := (← prem (n - kf), ← prem (n - kg))
    | unsupported c.fn
  let r : CompRule := { rule := c, f, g, fRel, gRel, pf, pg }
  modify fun s => { s with comp? := some r }
  return r

/-- The same for the `comp` rule `fun x => f (g x)` with the `simple` rule `r` as `f`; the slot is
`g`, whose premise's domain is the goal's and whose codomain is the domain of `r`. The arguments
of `comp` are read off the prefixes of its two premises. -/
def compPieces (r : Rule) (us : List Level) (vars : Array Expr) :
    FwdM (Tmpl × Array Expr × Array (Nat × Nat × Nat) × Array (Nat × Expr) × Array Pre) := do
  let ts ← getTmpl r us
  let sargs ← withSides (← sidesOf r us) (r.args.map fun | .var k => vars[k]! | _ => default)
  let (f, f', hf) := (← instantiateRevS ts.fn sargs, ← instantiateRevS ts.out sargs,
    ← mkAppNS ts.thm sargs)
  let c ← compRule
  let n := c.rule.numArgs
  let ((jf, jf', jhf), (jg, jg', jhg)) := (c.f, c.g)
  let (args, ls) := bare n #[(c.pf, ← instantiateRevS ts.pre sargs), (c.pg, (← read).goalPre)]
  let args := args.set! jf f |>.set! jf' f' |>.set! jhf hf
  let some cus := levelsOf c.rule ls | unsupported c.rule.fn
  unless (Array.range n).all fun j => args[j]!.isSome || j == jg || j == jg' || j == jhg do
    unsupported c.rule.fn
  let args := args.map (·.getD default)
  let pg ← shareCommonWithoutChecks (c.pg.instantiateLevelParams c.rule.levelParams cus)
  let gPre ← getPre (← instantiateRevS pg args)
  return (← getTmpl c.rule cus, args, #[(jg, jg', jhg)], #[], #[gPre])

/-- The terms of one node over placeholder inputs (see `InstTmpl.nodePack`): the inputs and the
pieces. -/
def nodePieces (tmpl : Tmpl) (args : Array Expr) (slots : Array (Nat × Nat × Nat))
    (sides : Array (Nat × Expr)) (pre : Pre) (outBody congA congB : Expr) :
    FwdM (Array Expr × Array Expr) := do
  let c ← read
  let m := slots.size
  let sf ← (Array.range (9 * m)).mapM fun _ => newVar
  let nv ← (Array.range 7).mapM fun _ => newVar
  let (F, F', y, S) := (nv[0]!, nv[1]!, nv[3]!, nv[6]!)
  let mut targs := args
  for (f, o, h) in slots, i in [0:m] do
    targs := targs.set! f sf[9 * i]! |>.set! o sf[9 * i + 1]! |>.set! h sf[9 * i + 2]!
  targs ← withSides sides targs
  let (Fv, F'v, hv) := (← instantiateRevS tmpl.fn targs, ← instantiateRevS tmpl.out targs,
    ← mkAppNS tmpl.thm targs)
  let (Fx, F'xdx) := (← mkAppS F c.x, ← mkAppS₂ F' c.x c.dx)
  -- `e : F x = y` by congruence of `S`, `e' : F' x dx = p` by congruence of `G`; without slots,
  -- `rfl` (`e'` without its argument `p`, which is not known yet)
  let field (k : Nat) := (Array.range m).map fun i => sf[9 * i + k]!
  let pairs (k l : Nat) := (Array.range m).foldl (init := #[]) fun as i =>
    as.push sf[9 * i + k]! |>.push sf[9 * i + l]!
  let (eA, eB) ← if m == 0 then
      pure (← mkAppS₂ (← mkConstS ``Eq.refl [pre.uY]) pre.Y y,
        ← mkAppS (← mkConstS ``Eq.refl [pre.uP]) pre.P)
    else
      pure (← mkAppNS (← mkAppS congA S) (pairs 3 4 ++ field 5),
        ← mkAppNS congB (pairs 6 7 ++ field 8))
  let pv ← instantiateRevS outBody (field 7)
  return (sf ++ nv, #[Fv, F'v, hv, Fx, F'xdx, eA, eB, pv])

/-- The template of the rule `r` at the levels `us` (`comp`: through the `comp` rule), built once
per run on placeholders and abstracted over them. -/
def mkInstTmpl (r : Rule) (us : List Level) (comp : Bool) : FwdM InstTmpl := do
  let key := (if comp then r.thmName ++ `comp else r.thmName, us)
  if let some t := (← get).instTmpls[key]? then return t
  let lctx := (← get).lctx
  let (vars, phs, types) ← varPlaceholders r us
  let (tmpl, args, slots, sides, spres) ← if comp then compPieces r us vars
    else rulePieces r us vars phs types
  let (pre, outBody, congA, congB) ← mkInstCore tmpl args slots spres
  let (inputs, pieces) ← nodePieces tmpl args slots sides pre outBody congA congB
  modify fun s => { s with lctx }
  let pack (es : Array Expr) (xs : Array Expr) : FwdM Expr :=
    shareCommonWithoutChecks ((mkAppN (.sort .zero) es).abstract xs)
  let t : InstTmpl := {
    instPack := ← pack #[pre.pre, pre.fT, pre.f'T, pre.Y, pre.P, pre.eqY, pre.eqP, pre.preT.ty,
      pre.insts] vars
    nodePack := ← pack pieces (vars ++ inputs)
    numSlots := slots.size, uY := pre.uY, uP := pre.uP, uβ := pre.preT.lvl }
  modify fun s => { s with instTmpls := s.instTmpls.insert key t }
  return t

/-- The instance of the template `t` at the values `vars`, cached by `key`. -/
def instantiateInst (key : Name × Array Expr) (t : InstTmpl) (vars : Array Expr) :
    FwdM RuleInst := do
  -- plain instantiation (see `applyInst`); the codomain, by whose pointer `canon` finds the
  -- prefix, is a variable's value and keeps its pointer
  let ps := (t.instPack.instantiateRev vars).getAppArgs
  let pre ← canon {
    pre := ps[0]!, fT := ps[1]!, f'T := ps[2]!, Y := ps[3]!, P := ps[4]!, uY := t.uY, uP := t.uP
    eqY := ps[5]!, eqP := ps[6]!, preT := { e := ps[0]!, ty := ps[7]!, lvl := t.uβ }
    insts := ps[8]! }
  let i : RuleInst := { key, tmpl := t, vars, pre }
  modify fun s => { s with insts := s.insts.insert key i }
  return i

/-- The rule `r` at the match `res` (`fn`, or `simple` at `x`). -/
def ruleInst (r : Rule) (res : MatchUnifyResult) : FwdM RuleInst := do
  let vars := res.args.extract 0 r.numVars
  let key := (r.thmName, vars)
  if let some i := (← get).insts[key]? then return i
  instantiateInst key (← mkInstTmpl r (res.us.take r.levelParams.length) false) vars

/-- The `comp` rule with the `simple` rule `r` at the match `res` for `f`; the slot is `g`. -/
def compInst (r : Rule) (res : MatchUnifyResult) : FwdM RuleInst := do
  let vars := res.args.extract 0 r.numVars
  let key := (r.thmName ++ `comp, vars)
  if let some i := (← get).insts[key]? then return i
  instantiateInst key (← mkInstTmpl r (res.us.take r.levelParams.length) true) vars

/-- A new node for the open term `v` in atom form: the instance `i` with the slots `ns`; `S` is `v`
as a function of the atoms of the slots. -/
def applyInst (i : RuleInst) (ns : Array Node) (v S : Expr) : FwdM Node := do
  let pre := i.pre
  let (F, F', h, y, e, e') := (← newVar, ← newVar, ← newVar, ← newVar, ← newVar, ← newVar)
  let inputs := ns.foldl (init := i.vars) fun as n =>
    as ++ #[n.F, n.F', n.h, n.Fx, n.atom, n.e, n.F'xdx, n.qv, n.e']
  -- plain instantiation: these terms are only closed, never matched or memoized, and the closing
  -- pass hash-conses them once
  let ps := (i.tmpl.nodePack.instantiateRev (inputs ++ #[F, F', h, y, e, e', S])).getAppArgs
  let (Fx, F'xdx) := (ps[3]!, ps[4]!)
  -- the output: the raw body `ps[7]`, over the slots' `qv`, with their tuples in place of these
  -- (the emitter knows them), through the smart constructor; the proof side names it `qv`
  let normalize := (← read).normalize
  let olds := ns.filter (·.qv.isFVar)
  let raw := ps[7]!
  let body := if normalize && !olds.isEmpty then
    raw.replaceFVars (olds.map (·.qv)) (olds.map (·.p)) else raw
  let (p, bs, eqs?) ← emitNode i ns pre.P body
  let qv ← if normalize then newVar else pure p
  let bsB := if normalize then
      bs ++ (eqs?.elim #[] fun e => e.twins ++ e.eqs) |>.push (bind qv `q pre.P (nameOut p ns))
    else bs
  let eB := if i.tmpl.numSlots == 0 then mkApp ps[6]! raw else ps[6]!
  let dF := bind F `F pre.fT ps[0]!
  let dF' := bind F' `F' pre.f'T ps[1]!
  let dh := bind h `h (← mkAppS₂ pre.pre F F') ps[2]! true
  let dy := bind y `y pre.Y v
  let de := bind e `e (← mkAppS₂ pre.eqY Fx y) ps[5]! true
  let de' := bind e' `e (← mkAppS₂ pre.eqP F'xdx qv) (eqOut pre F'xdx raw qv eB eqs?) true
  modify fun s => { s with
    lctx := s.lctx.mkLocalDecl y.fvarId! `y pre.Y
    decls := s.decls.push dF |>.push dF' |>.push dh, outs := s.outs ++ bs
    eqA := s.eqA.push dy |>.push de, eqB := s.eqB ++ bsB |>.push de' }
  addNode { atom := y, p, qv, F, F', h, Fx, e, F'xdx, e', pre, slot := y } v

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
      if es[0]!.atom == x then pure (← ruleInst r res, #[], r.entries)
      else pure (← compInst r res, #[es[0]!], r.entries)
    else
      let ns := (Array.range r.numSlots).map fun s => es[(r.entries.idxOf? s).getD 0]!
      pure (← ruleInst r res, ns, r.entries)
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
everything but the output, `f'` normalized on emit unless `normalize := false` (the Phase 1
output, each node's raw output bound as `let p := …`), with the propositional tier unless
`simp := false`. Nothing is checked: the consumer's kernel check is the only check. -/
def synthFwd (goal : Expr) (normalize := true) (simp := true) : MetaM Result := SymM.run do
  let insts ← instCacheSize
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
  let varBase ← mkFreshId
  let (x, dx) := (← mkFVarS ⟨.num varBase 0⟩, ← mkFVarS ⟨.num varBase 1⟩)
  let lctx := (← getLCtx).mkLocalDecl x.fvarId! xn X
    |>.mkLocalDecl dx.fvarId! (xn.appendAfter "'") X
  let simp? ← if simp && normalize then some <$> getSimpTheorems else pure none
  let ctx : Ctx :=
    { rel, instArgs := ← rel.instArgs, goalPre, X, x, dx, varBase, normalize, simp? }
  let run : FwdM Result := do
    let g ← canon (← getPre goalPre)
    discard <| leafNode .id goalPre x
    let n ← visit body #[x]
    let s ← get
    let bx : Binder := { fvarId := x.fvarId!, name := xn, type := X }
    let bdx : Binder := { fvarId := dx.fvarId!, name := xn.appendAfter "'", type := X }
    -- without its dead bindings (`A`, `B` and the proof keep theirs: harmless under zeta)
    let f' ← closeTelescope (#[bx, bdx] ++ s.outs) n.p (dropUnused := normalize)
    -- `A`, `B` and the head of the proof under the declarations, then the declarations
    let N := s.decls.size
    -- the proof is consumed by the kernel only: its telescopes are not hash-consed
    let A ← closeTelescope (s.decls ++ #[bx] ++ s.eqA) n.e N (share := false)
    let B ← closeTelescope (s.decls ++ #[bx, bdx] ++ s.eqB) n.e' N (share := false)
    let head ← mkAppNS (← mkConstS ``fwdTransport [← Sym.getLevel X, g.uY, g.uP])
      #[X, g.Y, g.P, goalPre, n.F, f, n.F', f', n.h]
    let proof ← closeTelescope s.decls
      (mkApp2 (← closeTelescope s.decls head N (share := false)) A B) (share := false)
    let stats := { s.stats with
      templates := s.instTmpls.size, isDefEqFallbacks := (← getThe Sym.State).defEqI.toList.length
      instSyntheses := (← instCacheSize) - insts }
    return { «out» := f', proof, stats }
  (run ctx).run' { lctx }

end NumLeanAD.DataSynth
