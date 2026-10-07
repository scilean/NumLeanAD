module

public meta import Lean
public meta import NumLeanAD.Tactic.DataSynth.Close

/-!
# Normalization on emit

The output of the engine is never built and normalized afterwards. A *template* (a shared term
with loose bound variables: the body of a rule's output, a program) is emitted into the current
scope through one smart constructor, `emitValue`, under an environment that gives every bound
variable of the template its *value class* (`Value`):

* an **atom** (a variable, a literal, a numeral) is never bound: a use is the atom itself;
* a **pair** (`Prod.mk`, nested pairs allowed) is virtual: its components are values of their own,
  a projection of it is the component, and the tuple is rebuilt from the components' terms only
  where it escapes into an opaque position (a tuple the caller has built as a term and registered
  in `EmitState.pairs`, by pointer, is the known pair with its term: a use costs O(1));
* a **closure** (a lambda) is never bound: it is its parameters, its body template and the
  environment it was created under. An application of a closure *replays* it: each argument is
  emitted as a value with the parameter's name and type (an atom, a pair or a closure passes
  through, a computation is bound once in the current scope), and the body is emitted under the
  closure's environment extended by these values, so its bindings land in the current scope and
  go through the smart constructor again (this is the beta reduction, and where a body is
  simplified by what is known about its arguments). A partial application is the closure over
  the remaining parameters; surplus arguments are applied to the replayed body, which may be a
  closure again. A closure is replayed at every application (no size threshold). Where a term is
  needed (an opaque argument, a bare use, the result) it is *materialized* in a child scope: the
  parameters become lambda binders on fresh variables, the body is emitted there, and the scope
  is closed into a lambda whose lets stay inside;
* a **computation** (anything else) is bound once, as a `Binder` in `EmitState.binders`, and its
  variable is the atom of every later use.

`emitTerm` normalizes a template in term position: the lets met on the way are hoisted into the
current scope (strict positions: application function and arguments, the type, condition and
instance of an `ite`, projections), projections of a known pair reduce, aliases and nested lets
vanish, a lambda is materialized, the two branches of `@ite α c inst a b` are child scopes closed
as let telescopes (`dite` and matchers need nothing: their branches are lambdas), and the rest is
rebuilt with the plain constructors (hash-consed once when the outermost scope is closed).
`normalizeFun` runs it on a closed `fun x₁ … xₖ => body`: the function materialized in the
outermost scope, every scope closed once without its dead bindings (`closeTelescope` with
`dropUnused`).

Cost contract. Every node of the template is visited once per emission (`EmitState.visits` counts
the calls of `emitTerm`, `emitValue` and the application dispatch), plus O(1) per use of an
environment entry: an atom is itself, a pair's tuple is one application node per level of its
nesting over the components' terms (an atom each; none for a registered pair), and a projection of a
pair reads the component; the template of a value is traversed once, when the value is created, and
never again at its uses, except a closure's body, which is emitted once per application and once per
materialization (SciLean's behaviour). Nothing is substituted into or traversed in the remaining
template per binding: the environment grows by one entry per let or parameter, and the bindings are
appended in scope order. Instantiating a type, or another term that is not normalized (a sort, a
constant, a forall), with the environment costs the size of the term, and only the entries it
mentions are materialized; a term without loose bound variables costs nothing. Closing a scope
traverses each of its binders once.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta Sym Sym.Internal

/-- The value class of a bound variable of a template. `mk` is the head `Prod.mk α β` of the pair,
instantiated, and `term?` the tuple's term if it is already built; a closure's parameters are name,
binder info and type (a template under the environment and the previous parameters), its body a
template under the environment and the parameters. -/
inductive Value where
  | atom (e : Expr)
  | pair (mk : Expr) (fst snd : Value) (term? : Option Expr := none)
  | closure (params : Array (Name × BinderInfo × Expr)) (body : Expr) (env : Array Value)
  deriving Inhabited

structure EmitState where
  /-- The bindings of the current scope, in order. -/
  binders : Array Binder := #[]
  /-- The variables are `varBase.k` with dense `k`, so `closeTelescope` finds their positions
  through an array. -/
  varBase : Name
  nextVar : Nat
  /-- The calls of `emitTerm`, `emitValue` and the application dispatch: one per visited node of
  the templates. -/
  visits : Nat := 0
  /-- The pairs the caller has built as terms, by the pointer of the term: a template that is such
  a term (a tuple in the next rule's output) is the pair itself, with its term, in O(1). -/
  pairs : Std.HashMap ExprPtr Value := {}

abbrev EmitM := StateRefT EmitState SymM

/-- A fresh variable `varBase.k` (`Fwd.newVar` is the forward engine's). -/
def EmitM.newVar : EmitM Expr := do
  let s ← get
  set { s with nextVar := s.nextVar + 1 }
  mkFVarS ⟨.num s.varBase s.nextVar⟩

/-- A variable, a literal or a numeral `@OfNat.ofNat _ (lit _) _`: a value that is never bound
(the oracle's predicate on closed terms). -/
def isAtom (e : Expr) : Bool :=
  match e with
  | .fvar _ | .lit _ => true
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit _)) _ => true
  | _ => false

/-- The environment's entry of the bound variable `i`. -/
def lookup? (i : Nat) (env : Array Value) : Option Value :=
  if i < env.size then env[env.size - 1 - i]? else none

/-- The `i`-th component of a pair; a component that is a pair inherits its term from the term of
the whole (a subterm of it), so that registered tuples stay O(1) at every depth. -/
def Value.proj? : Value → Nat → Option Value
  | .pair _ a b t?, i =>
    let c := if i == 0 then a else b
    match c, t? with
    | .pair mk a' b' none, some t => some (.pair mk a' b' (some (t.getArg! (2 + i))))
    | c, _ => some c
  | _, _ => none

/-- The component and the pair of a projection of a `Prod`: `Prod.fst X Y p`, `Prod.snd X Y p`
or `.proj Prod i p`. -/
def projOf? (e : Expr) : Option (Nat × Expr) :=
  match e with
  | .proj ``Prod i p => some (i, p)
  | .app (.app (.app (.const ``Prod.fst _) _) _) p => some (0, p)
  | .app (.app (.app (.const ``Prod.snd _) _) _) p => some (1, p)
  | _ => none

/-- The value of a template that is a bound variable or a projection chain of one over pairs:
known without emitting anything. -/
partial def resolve? (e : Expr) (env : Array Value) : Option Value :=
  match e with
  | .bvar i => lookup? i env
  | .mdata _ e => resolve? e env
  | e =>
    match projOf? e with
    | some (i, p) =>
      (resolve? p env).bind (·.proj? i)
    | none => none

/-- The leading lambdas of `e` as closure parameters, and the body under them. -/
def lamTelescope (e : Expr) : Array (Name × BinderInfo × Expr) × Expr := Id.run do
  let mut ps := #[]
  let mut e := e
  while e.isLambda do
    let .lam n t b bi := e | unreachable!
    ps := ps.push (n, bi, t)
    e := b
  return (ps, e)

/-- An application head that `emitTerm` handles itself: a projection of a `Prod` or an `ite`. -/
def strictHead (h : Expr) : Bool := (projOf? h).isSome || h.isAppOfArity ``ite 5

def countVisit : EmitM Unit := modify fun s => { s with visits := s.visits + 1 }

/-- The arguments of an application, each a template under its own environment. -/
abbrev Args := Array (Expr × Array Value)

/-- The application `e` (not itself a strict head) split into a head and its arguments under
`env`: the head is the longest prefix of the spine that is a strict head (`Prod.snd X Y p` in
`p.2 dz`), else the function. -/
def splitApp (e : Expr) (env : Array Value) : Expr × Args := Id.run do
  let mut h := e
  let mut rargs : Args := #[]
  while h.isApp && !strictHead h do
    rargs := rargs.push (h.appArg!, env)
    h := h.appFn!
  return (h, rargs.reverse)

mutual

/-- The term of a value in the current scope: an atom is itself, a pair is its tuple over the
components' terms (plain constructors), a closure is materialized. -/
partial def Value.toExpr : Value → EmitM Expr
  | .atom e => pure e
  | .pair mk a b none => return mkApp2 mk (← a.toExpr) (← b.toExpr)
  | .pair _ _ _ (some t) => pure t
  | .closure ps b env => materialize ps b env

/-- `e` with its loose bound variables (those of index at least `d`, under `d` binders of `e`)
replaced by the terms of the environment's entries: `e` itself when it has none, and only the
entries that occur are materialized. -/
partial def inst (e : Expr) (env : Array Value) (d : Nat := 0) : EmitM Expr := do
  if e.looseBVarRange ≤ d then return e
  match e with
  | .bvar i =>
    let some v := lookup? (i - d) env | throwError "data_synth: loose bound variable {e}"
    v.toExpr
  | .app f a => return .app (← inst f env d) (← inst a env d)
  | .lam n t b bi => return .lam n (← inst t env d) (← inst b env (d + 1)) bi
  | .forallE n t b bi => return .forallE n (← inst t env d) (← inst b env (d + 1)) bi
  | .letE n t v b nd => return .letE n (← inst t env d) (← inst v env d) (← inst b env (d + 1)) nd
  | .mdata m e => return .mdata m (← inst e env d)
  | .proj s i e => return .proj s i (← inst e env d)
  | _ => return e

/-- The closure `fun ps => body` under `env` as a lambda: a child scope, in which the parameters
are lambda binders on fresh variables whose atoms extend the environment and the body is emitted,
closed without its dead bindings; the parent's bindings are untouched. Hash-consed only if
`share` (the outermost scope: the parent's close shares a child's result). -/
partial def materialize (ps : Array (Name × BinderInfo × Expr)) (body : Expr) (env : Array Value)
    (share := false) : EmitM Expr := do
  let saved := (← get).binders
  modify fun s => { s with binders := #[] }
  let mut lams : Array Binder := #[]
  let mut env := env
  for (n, bi, t) in ps do
    let x ← EmitM.newVar
    lams := lams.push { fvarId := x.fvarId!, name := n, type := ← inst t env, bi }
    env := env.push (.atom x)
  let body' ← emitTerm body env
  let r ← closeTelescope (lams ++ (← get).binders) body' (share := share) (dropUnused := true)
  modify fun s => { s with binders := saved }
  return r

/-- A branch of an `ite`: emitted in a child scope and closed as a let telescope. -/
partial def emitBranch (e : Expr) (env : Array Value) : EmitM Expr := do
  let saved := (← get).binders
  modify fun s => { s with binders := #[] }
  let e' ← emitTerm e env
  let r ← closeTelescope (← get).binders e' (share := false) (dropUnused := true)
  modify fun s => { s with binders := saved }
  return r

/-- `@ite α c inst a b`: `α`, `c`, `inst` strict, the branches scopes. -/
partial def emitIte (e : Expr) (env : Array Value) : EmitM Expr := do
  let args := e.getAppArgs
  let strict ← (args.extract 0 3).mapM (emitTerm · env)
  return mkAppN e.getAppFn (strict ++ #[← emitBranch args[3]! env, ← emitBranch args[4]! env])

/-- The template `e` normalized as a term in the current scope under `env`: its lets are hoisted
into `EmitState.binders`, a projection of a pair is the component, a lambda is materialized, an
application goes through `emitApp`, and a term that is not normalized (a type, a sort, a
constant, a literal, a variable) is instantiated with the environment. -/
partial def emitTerm (e : Expr) (env : Array Value) : EmitM Expr := do
  countVisit
  match e with
  | .bvar i =>
    let some v := lookup? i env | throwError "data_synth: loose bound variable {e}"
    v.toExpr
  | .letE n t v b _ => emitTerm b (env.push (← emitValue n t v env))
  | .mdata _ e => emitTerm e env
  | .lam .. => let (ps, b) := lamTelescope e; materialize ps b env
  | .proj ``Prod i p => projTerm i p env fun p' => pure (.proj ``Prod i p')
  | .proj s i p => return .proj s i (← emitTerm p env)
  | .app f _ =>
    if e.isAppOfArity ``ite 5 then emitIte e env
    else if let some (i, p) := projOf? e then
      projTerm i p env fun p' => return mkApp (← inst f env) p'
    else let (h, args) := splitApp e env; emitApp h env args
  | _ => inst e env

/-- The `i`-th projection of `p` in term position: the component if `p` is a known pair or
normalizes to a tuple, else `rebuild` applied to the normalized `p`. -/
partial def projTerm (i : Nat) (p : Expr) (env : Array Value) (rebuild : Expr → EmitM Expr) :
    EmitM Expr := do
  if let some c := (resolve? p env).bind (·.proj? i) then return ← c.toExpr
  let p' ← emitTerm p env
  if p'.isAppOfArity ``Prod.mk 4 then return p'.getArg! (2 + i) else rebuild p'

partial def emitArgs (args : Args) : EmitM (Array Expr) :=
  args.mapM fun (a, env) => emitTerm a env

/-- The application of the head `h` (under `henv`) to `args`, as a term: a let in head position
is emitted, a closure (a lambda, a variable or a pair component bound to one, a let that ends in
a lambda) is replayed, anything else is applied to the normalized arguments. -/
partial def emitApp (h : Expr) (henv : Array Value) (args : Args) : EmitM Expr := do
  countVisit
  match h with
  | .letE n t v b _ => emitApp b (henv.push (← emitValue n t v henv)) args
  | .mdata _ h => emitApp h henv args
  | .lam .. => let (ps, b) := lamTelescope h; replay ps b henv args
  | _ =>
    match resolve? h henv with
    | some (.closure ps b env) => replay ps b env args
    | some v => return mkAppN (← v.toExpr) (← emitArgs args)
    | none =>
      if h.isApp && !strictHead h then
        let (h', args') := splitApp h henv; emitApp h' henv (args' ++ args)
      else
        let h' ← emitTerm h henv
        if h'.isLambda then let (ps, b) := lamTelescope h'; replay ps b #[] args
        else return mkAppN h' (← emitArgs args)

/-- The same, as the value of `let n : t := h args` (`t` closed): a computation is bound. -/
partial def emitAppV (n : Name) (t : Expr) (h : Expr) (henv : Array Value) (args : Args) :
    EmitM Value := do
  countVisit
  match h with
  | .letE n' t' v b _ => emitAppV n t b (henv.push (← emitValue n' t' v henv)) args
  | .mdata _ h => emitAppV n t h henv args
  | .lam .. => let (ps, b) := lamTelescope h; replayV n t ps b henv args
  | _ =>
    match resolve? h henv with
    | some (.closure ps b env) => replayV n t ps b env args
    | some v => ofTerm n t (mkAppN (← v.toExpr) (← emitArgs args))
    | none =>
      if h.isApp && !strictHead h then
        let (h', args') := splitApp h henv; emitAppV n t h' henv (args' ++ args)
      else
        let h' ← emitTerm h henv
        if h'.isLambda then let (ps, b) := lamTelescope h'; replayV n t ps b #[] args
        else ofTerm n t (mkAppN h' (← emitArgs args))

/-- The closure's environment extended by the values of the arguments of its first parameters
(the parameter's name and type, instantiated, name the binding of a computation). -/
partial def bindParams (ps : Array (Name × BinderInfo × Expr)) (env : Array Value) (args : Args) :
    EmitM (Array Value) := do
  let mut env := env
  for (n, _, t) in ps, (a, aenv) in args do
    env := env.push (← emitValue n (← inst t env) a aenv)
  return env

/-- The closure `fun ps => body` under `env` applied to `args`, as a term: the closure over the
remaining parameters materialized if there are fewer arguments than parameters, else the body
replayed, applied to the surplus arguments. -/
partial def replay (ps : Array (Name × BinderInfo × Expr)) (body : Expr) (env : Array Value)
    (args : Args) : EmitM Expr := do
  let env ← bindParams ps env args
  if args.size < ps.size then materialize (ps.extract args.size ps.size) body env
  else if args.size == ps.size then emitTerm body env
  else emitApp body env (args.extract ps.size args.size)

/-- The same, as the value of `let n : t := …` (`t` closed): a partial application is a
closure. -/
partial def replayV (n : Name) (t : Expr) (ps : Array (Name × BinderInfo × Expr)) (body : Expr)
    (env : Array Value) (args : Args) : EmitM Value := do
  let env ← bindParams ps env args
  if args.size < ps.size then return .closure (ps.extract args.size ps.size) body env
  else if args.size == ps.size then emitValue n t body env
  else emitAppV n t body env (args.extract ps.size args.size)

/-- The value class of `let n : t := v` under `env`: an alias is the variable's value, an atom is
itself, a nested let is emitted first, a lambda is a closure over `env`, a pair's components are
values of their own (`n₁`, `n₂`), a projection of a known pair is the component, an `ite` and a
projection of anything else are computations of their normalized term (`ofTerm`), and any other
application goes through `emitAppV`. -/
partial def emitValue (n : Name) (t : Expr) (v : Expr) (env : Array Value) : EmitM Value := do
  countVisit
  match v with
  | .bvar i =>
    let some r := lookup? i env | throwError "data_synth: loose bound variable {v}"
    return r
  | .mdata _ v => emitValue n t v env
  | .letE n' t' v' b _ =>
    -- `t` is under `env`: instantiated before the environment grows (closed, it stays untouched)
    let t ← inst t env
    emitValue n t b (env.push (← emitValue n' t' v' env))
  | .lam .. => let (ps, b) := lamTelescope v; return .closure ps b env
  | _ =>
    if isAtom v then return .atom (← inst v env)
    if v.isAppOfArity ``Prod.mk 4 then
      if let some r := (← get).pairs[(⟨v⟩ : ExprPtr)]? then return r
      return .pair (← inst v.appFn!.appFn! env)
        (← emitValue (n.appendAfter "₁") (v.getArg! 0) (v.getArg! 2) env)
        (← emitValue (n.appendAfter "₂") (v.getArg! 1) (v.getArg! 3) env)
    if v.isAppOfArity ``ite 5 then return ← ofTerm n (← inst t env) (← emitIte v env)
    if let some (i, p) := projOf? v then
      if let some c := (resolve? p env).bind (·.proj? i) then return c
      return ← ofTerm n (← inst t env) (← emitTerm v env)
    if v.isApp then
      let (h, args) := splitApp v env
      return ← emitAppV n (← inst t env) h env args
    ofTerm n (← inst t env) (← emitTerm v env)

/-- The value class of the normalized term `r` of `let n : t := r`: an atom is itself, a lambda
is a closure (closed: an empty environment), a tuple is a pair of the values of its components,
anything else is bound. -/
partial def ofTerm (n : Name) (t : Expr) (r : Expr) : EmitM Value := do
  if isAtom r then return .atom r
  if r.isLambda then let (ps, b) := lamTelescope r; return .closure ps b #[]
  if r.isAppOfArity ``Prod.mk 4 then
    if let some v := (← get).pairs[(⟨r⟩ : ExprPtr)]? then return v
    return .pair r.appFn!.appFn! (← ofTerm (n.appendAfter "₁") (r.getArg! 0) (r.getArg! 2))
      (← ofTerm (n.appendAfter "₂") (r.getArg! 1) (r.getArg! 3))
  let x ← EmitM.newVar
  modify fun s => { s with
    binders := s.binders.push { fvarId := x.fvarId!, name := n, type := t, value? := some r } }
  return .atom x

end

/-- The closed function `f = fun x₁ … xₖ => body` normalized: `f` is shared on entry and
materialized as the outermost scope (each `xᵢ` a lambda binder on a fresh variable whose atom
extends the environment, `body` emitted as a term, the telescope closed once without its dead
bindings and hash-consed). Returns the result and the number of visited nodes. -/
def normalizeFun (f : Expr) (varBase : Name) : SymM (Expr × Nat) := do
  let (ps, body) := lamTelescope (← shareCommon f)
  let (r, s) ← (materialize ps body #[] (share := true)).run { varBase, nextVar := 0 }
  return (r, s.visits)

end NumLeanAD.DataSynth
