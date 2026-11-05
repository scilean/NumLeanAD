module

public meta import Lean
public meta import NumLeanAD.Tactic.DataSynth.Close
public meta import NumLeanAD.Tactic.DataSynth.Simp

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

Propositional tier (`EmitState.simp?`, Phase 3). A computation that reaches `ofTerm` is rewritten
once with the simp set (`rewriteValue`: one traversal, lambdas not entered) and the result
re-enters the definitional tier (an atom is not bound, a tuple is a pair of its components; a
lambda is bound, since its replay would emit bindings the twin run does not); child scopes run
with the tier off. The proof is local to one emission (`withTwins`): the emission runs a second
time with the tier off into the *twins* `let rₖ := wₖ^raw`, with the same control flow (atoms
differ, shapes do not: a tuple result is mirrored by a pair over the twin's projections), so the
k-th twin pairs with `results[k]`; `Hₖ : rₖ = resultₖ` and the node proof `praw = p` are
`congrArg` chains over the twins that occur (`congrTwins`), the kernel comparing the chain's end
with the rewrite's left-hand side.

Families (Phase 5). A free variable registered with a closure is a *family*: the program of a
scope's output over the scope's parameters (`Fwd.famOut`); an application of it is replayed. In the
twin run a family is kept opaque (`EmitState.opaqueFams`), so that the twin's output is the kernel-only
pullback up to beta and zeta, and a materialized lambda that met a family with a bridge (`famHit`: the
real run replayed it, the twin run kept it; a forward family, without a bridge, needs no pairing,
`Eq.refl` identifying the opaque application with the replay through the family's bindings) is
paired: the real run records the lambda with its type
(`lamResults`), the twin run binds its lambda as a twin, and the twin's equation (`lamBridge`) is
`cur = rhs` for the twin's lambda `cur` and `rhs` with every pullback application
`Prod.snd (qv ps) a₁ a₂` of a bridged family replaced by its tape `tape ps a₁ a₂` through the bridge
`t : ∀ ps dy dx, Prod.snd (qv ps) dy dx = tape ps dy dx` (`EmitState.tFams`, the reverse engine's
`forceFam`): `funext` over lambdas, `congrArg` over the components of a pair and at a `let` whose
value is such an application (the fold rules' `let' (b, dfᵢ) := f' i (x, a)`), other lets
zeta-reduced, `Eq.refl` where only the primal `(qv ps).1` occurs; the kernel identifies `rhs` with
the real run's lambda by beta, zeta and the families' own bindings. A run with a paired lambda
always gets a twin run, a rewrite or not.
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

/-- A family's bridge (`Fwd.famOut`, reverse mode): the heads `t` and `tape` of `t : ∀ ps dy dx,
Prod.snd (qv ps) dy dx = tape ps dy dx`, the family's primal type `Y` and cotangent type `X`. -/
structure FamInfo where
  (t tape Y X : Expr)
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
  a term (a tuple in the next rule's output) is the pair itself, with its term, in O(1). A free
  variable registered here (a context variable of the reverse engine) stands for its value: a
  projection chain of it is the component, a bare use in term position is the tuple rebuilt from
  the components, and nothing is bound for it. A free variable registered with a closure (the
  forward engine's family of a scope's output, the child's program over the scope's parameters)
  is replayed where it is applied (`emitApp`, `emitAppV` through `resolve?`). -/
  pairs : Std.HashMap ExprPtr Value := {}
  /-- The tier's simp set; `none`: the tier is off (Phase 2, child scopes, the twin run). -/
  simp? : Option Sym.Simp.Theorems := none
  /-- The rewrites that fired. -/
  rewrites : Nat := 0
  /-- One entry per computation that reached `ofTerm` with the tier on in the current emission, in
  order: its result (the bound variable, or the atom or tuple it became) and the rewrite's proof
  `h : raw = value` if one fired. -/
  results : Array (Expr × Option Expr) := #[]
  /-- The twin run: its k-th binding pairs with `results[k]`. -/
  twin : Bool := false
  /-- While the tier is on in the current scope, the local context with the emitter's variables
  declared (`Sym.simp` infers the type of a variable in head position); else `none`. -/
  lctx? : Option LocalContext := none
  /-- The families' bridges by the family's head (the module doc). -/
  tFams : Std.HashMap FVarId FamInfo := {}
  /-- The twin run of an emission (also in its child scopes): a family is not replayed. -/
  opaqueFams : Bool := false
  /-- A family was met (replayed or kept opaque) in the current materialization. -/
  famHit : Bool := false
  /-- The indices of `results` that are materialized lambdas which met a family, with the lambda's
  type: the twin run binds the lambda as a twin of that type, bridged by `lamBridge`. -/
  lamResults : Std.HashMap Nat Expr := {}

abbrev EmitM := StateRefT EmitState SymM

/-- The equalities of one emission in which a rewrite fired: the twins `let rₖ := wₖ^raw`, the
`have Hₖ : rₖ = resultₖ`, the raw output `praw` and `proof : praw = p` (telescope order: the
bindings of `f'`, the twins, the equalities). -/
structure NodeEqs where (twins eqs : Array Binder) (praw proof : Expr)

/-- A fresh variable `varBase.k` (`Fwd.newVar` is the forward engine's). -/
def EmitM.newVar : EmitM Expr := do
  let s ← get
  set { s with nextVar := s.nextVar + 1 }
  mkFVarS ⟨.num s.varBase s.nextVar⟩

/-- Declares `x : t` in `lctx?`, if the tier is on in the current scope. -/
def declare (x : Expr) (n : Name) (t : Expr) : EmitM Unit :=
  modify fun s => { s with lctx? := s.lctx?.map (·.mkLocalDecl x.fvarId! n t) }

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

/-- The value of a template that is a bound variable, a registered free variable or tuple term
(`pairs`: a context variable standing for the virtual tuple of its components, a tuple the caller
built, by the pointer of the shared `Expr`) or a projection chain of one over pairs: known without
emitting anything. -/
partial def resolve? (e : Expr) (env : Array Value) (pairs : Std.HashMap ExprPtr Value) :
    Option Value :=
  match e with
  | .bvar i => lookup? i env
  | .fvar _ => pairs[(⟨e⟩ : ExprPtr)]?
  | .mdata _ e => resolve? e env pairs
  | e =>
    if e.isAppOfArity ``Prod.mk 4 then pairs[(⟨e⟩ : ExprPtr)]?
    else match projOf? e with
      | some (i, p) =>
        (resolve? p env pairs).bind (·.proj? i)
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

/-- A family with a bridge (`tFams`) was met: noted for the pairing of the enclosing lambda. -/
def noteFam (h : Expr) : EmitM Unit := do
  if (← get).tFams.contains h.fvarId! then modify fun s => { s with famHit := true }

/-- The closure of a family head `h` (a free variable registered with a closure), noting the hit. -/
def famClosure? (h : Expr) :
    EmitM (Option (Array (Name × BinderInfo × Expr) × Expr × Array Value)) := do
  unless h.isFVar do return none
  let some (.closure ps b env) := (← get).pairs[(⟨h⟩ : ExprPtr)]? | return none
  noteFam h
  return some (ps, b, env)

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

/-- The value mirroring the tuple `T` over the projections of `x` (the atom `x` if `T` is none),
with its term at every level, registered in `pairs`. -/
partial def shaped (T x : Expr) : EmitM (Value × Expr) := do
  unless T.isAppOfArity ``Prod.mk 4 do return (.atom x, x)
  let (a, ta) ← shaped (T.getArg! 2) (.proj ``Prod 0 x)
  let (b, tb) ← shaped (T.getArg! 3) (.proj ``Prod 1 x)
  let term := mkApp2 T.appFn!.appFn! ta tb
  let v := Value.pair T.appFn!.appFn! a b (some term)
  modify fun s => { s with pairs := s.pairs.insert ⟨term⟩ v }
  return (v, term)

/-- `let n : t := r` bound in the current scope, its variable the value; in the twin run the k-th
twin takes the shape of `results[k]`, so that both runs resolve a tuple result's projections. -/
def bindTerm (n : Name) (t : Expr) (r : Expr) : EmitM Value := do
  let x ← EmitM.newVar
  declare x n t
  let s ← get
  set { s with
    binders := s.binders.push { fvarId := x.fvarId!, name := n, type := t, value? := some r } }
  if s.twin then if let some (T, _) := s.results[s.binders.size]? then return (← shaped T x).1
  return .atom x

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

/-- The parameters `ps` as lambda binders on fresh variables, and `env` extended by their atoms. -/
partial def lamBinders (ps : Array (Name × BinderInfo × Expr)) (env : Array Value) :
    EmitM (Array Binder × Array Value) := do
  let mut lams : Array Binder := #[]
  let mut env := env
  for (n, bi, t) in ps do
    let x ← EmitM.newVar
    let t ← inst t env
    declare x n t
    lams := lams.push { fvarId := x.fvarId!, name := n, type := t, bi }
    env := env.push (.atom x)
  return (lams, env)

/-- `k` emitted in a child scope (fresh bindings, the tier off, not the twin run), closed over
`lams` and the scope's bindings without the dead ones; hash-consed only if `share` (the outermost
scope: the parent's close shares a child's result). The parent's bindings are untouched. -/
partial def inScope (lams : Array Binder) (k : EmitM Expr) (share : Bool) : EmitM Expr := do
  let saved ← get
  set { saved with binders := #[], simp? := none, twin := false, lctx? := none }
  let body ← k
  let r ← closeTelescope (lams ++ (← get).binders) body (share := share) (dropUnused := true)
  modify fun s => { s with
    binders := saved.binders, simp? := saved.simp?, twin := saved.twin, lctx? := saved.lctx? }
  return r

/-- The closure `fun ps => body` under `env` as a lambda: a child scope in which the parameters
are lambda binders whose atoms extend the environment. A lambda that met a family is paired
(the module doc): recorded with its type by the real run with the tier on, bound as a twin by the
twin run. -/
partial def materialize (ps : Array (Name × BinderInfo × Expr)) (body : Expr) (env : Array Value)
    (share := false) : EmitM Expr := do
  let s0 ← get
  modify fun s => { s with famHit := false }
  let (lams, env) ← lamBinders ps env
  let r ← inScope lams (emitTerm body env) share
  let hit := (← get).famHit
  modify fun s => { s with famHit := s0.famHit || hit }
  unless hit do return r
  if s0.twin then
    let some T := s0.lamResults[s0.binders.size]?
      | throwError "data_synth: the twin emission diverged at a lambda{indentExpr r}"
    return ← (← bindTerm `lam T r).toExpr
  if s0.simp?.isSome then
    let T ← withLCtx (s0.lctx?.getD (← getLCtx)) (← getLocalInstances) (Meta.inferType r)
    modify fun s => { s with
      lamResults := s.lamResults.insert s.results.size T, results := s.results.push (r, none) }
  return r

/-- `@ite α c inst a b`: `α`, `c`, `inst` strict, the branches child scopes closed as let
telescopes. -/
partial def emitIte (e : Expr) (env : Array Value) : EmitM Expr := do
  let args := e.getAppArgs
  let strict ← (args.extract 0 3).mapM (emitTerm · env)
  let branches ← (args.extract 3 5).mapM fun b => inScope #[] (emitTerm b env) false
  return mkAppN e.getAppFn (strict ++ branches)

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
  | .fvar _ =>
    -- a registered variable in term position: its tuple, rebuilt from the components (a family
    -- stays opaque in the twin run)
    match (← get).pairs[(⟨e⟩ : ExprPtr)]? with
    | some v@(.closure ..) =>
      noteFam e
      if (← get).opaqueFams then pure e else v.toExpr
    | some v => v.toExpr
    | none => pure e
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
  if let some c := (resolve? p env (← get).pairs).bind (·.proj? i) then return ← c.toExpr
  -- a projection of a family's application: the component of the replayed pair (opaque in the
  -- twin run)
  if p.isApp then
    let (h, args) := splitApp p env
    if let some (ps, b, cenv) ← famClosure? h then
      unless (← get).opaqueFams do
        if let some c := (← replayV `p (.sort .zero) ps b cenv args).proj? i then
          return ← c.toExpr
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
    -- a family: replayed, or opaque in the twin run
    if let some (ps, b, env) ← famClosure? h then
      if (← get).opaqueFams then return mkAppN h (← emitArgs args) else return ← replay ps b env args
    match resolve? h henv (← get).pairs with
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
    if let some (ps, b, env) ← famClosure? h then
      if (← get).opaqueFams then return ← ofTerm n t (mkAppN h (← emitArgs args))
      else return ← replayV n t ps b env args
    match resolve? h henv (← get).pairs with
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
(the parameter's name and type, instantiated, name the binding of a computation). An argument of a
parameter that another parameter's type depends on, or whose own type depends on another parameter
(an index and its proof, `fun i (h : i ∈ s) => …`), is substituted and never bound: binding it would
make a dependent `let`, which `simp` cannot go under. -/
partial def bindParams (ps : Array (Name × BinderInfo × Expr)) (env : Array Value) (args : Args) :
    EmitM (Array Value) := do
  let dependent (k : Nat) : Bool :=
    (ps[k]!.2.2.looseBVarRange > 0 && (Array.range k).any fun j => ps[k]!.2.2.hasLooseBVar (k - 1 - j))
      || ((Array.range ps.size).any fun j => k < j && ps[j]!.2.2.hasLooseBVar (j - 1 - k))
  let mut env := env
  let mut k := 0
  for (n, _, t) in ps, (a, aenv) in args do
    let v ← if dependent k then pure (.atom (← emitTerm a aenv))
      else emitValue n (← inst t env) a aenv
    env := env.push v
    k := k + 1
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
    -- a registered variable is its value (a pair, or an atom; a family stays opaque in the twin
    -- run)
    if v.isFVar then if let some r := (← get).pairs[(⟨v⟩ : ExprPtr)]? then
      if let .closure .. := r then
        noteFam v
        if (← get).opaqueFams then return .atom v
      return r
    if isAtom v then return .atom (← inst v env)
    if v.isAppOfArity ``Prod.mk 4 then
      if let some r := (← get).pairs[(⟨v⟩ : ExprPtr)]? then return r
      return .pair (← inst v.appFn!.appFn! env)
        (← emitValue (n.appendAfter "₁") (v.getArg! 0) (v.getArg! 2) env)
        (← emitValue (n.appendAfter "₂") (v.getArg! 1) (v.getArg! 3) env)
    if v.isAppOfArity ``ite 5 then return ← ofTerm n (← inst t env) (← emitIte v env)
    if let some (i, p) := projOf? v then
      if let some c := (resolve? p env (← get).pairs).bind (·.proj? i) then return c
      return ← ofTerm n (← inst t env) (← emitTerm v env)
    if v.isApp then
      let (h, args) := splitApp v env
      return ← emitAppV n (← inst t env) h env args
    ofTerm n (← inst t env) (← emitTerm v env)

/-- The value class of the normalized term `r` of `let n : t := r`: an atom is itself, a lambda
is a closure (closed: an empty environment), a tuple is a pair of the values of its components,
anything else is a computation, bound; with the tier on, it is rewritten first and the result
classified with the tier off (a lambda bound), the result and proof recorded in `results`. -/
partial def ofTerm (n : Name) (t : Expr) (r : Expr) : EmitM Value := do
  if r.isFVar then if let some v := (← get).pairs[(⟨r⟩ : ExprPtr)]? then return v
  if isAtom r then return .atom r
  if r.isLambda then let (ps, b) := lamTelescope r; return .closure ps b #[]
  if r.isAppOfArity ``Prod.mk 4 then
    if let some v := (← get).pairs[(⟨r⟩ : ExprPtr)]? then return v
    return .pair r.appFn!.appFn! (← ofTerm (n.appendAfter "₁") (r.getArg! 0) (r.getArg! 2))
      (← ofTerm (n.appendAfter "₂") (r.getArg! 1) (r.getArg! 3))
  let some thms := (← get).simp? | bindTerm n t r
  let lctx := (← get).lctx?.getD (← getLCtx)
  modify fun s => { s with simp? := none }
  let (v, h?) ← match ← withLCtx lctx (← getLocalInstances) (rewriteValue thms r) with
    | some (r', h) =>
      modify fun s => { s with rewrites := s.rewrites + 1 }
      pure (← if r'.isLambda then bindTerm n t r' else ofTerm n t r', some h)
    | none => pure (← bindTerm n t r, none)
  let res ← v.toExpr
  modify fun s => { s with simp? := some thms, results := s.results.push (res, h?) }
  return v

end

/-- `w = w[rⱼ ↦ resultⱼ]` over the twins `rⱼ` in `w : β` (level `v`): one
`congrArg (fun z => …) Hⱼ` per distinct twin, chained with `Eq.trans`; the end of the chain and
its proof (`none`: no twin). -/
def congrTwins (twins eqs : Array Binder) (results : Array (Expr × Option Expr))
    (idx : Std.HashMap FVarId Nat) (β : Expr) (v : Level) (w : Expr) :
    SymM (Expr × Option Expr) := do
  let mut cur := w
  let mut proof? := none
  for x in (collectFVars {} w).fvarIds do
    let some j := idx[x]? | continue
    let α := twins[j]!.type
    let body := cur.abstract #[.fvar x]
    let next := body.instantiate1 results[j]!.1
    let step := mkApp6 (mkConst ``congrArg [← Sym.getLevel α, v]) α β (.fvar x) results[j]!.1
      (.lam `z α body .default) (.fvar eqs[j]!.fvarId)
    proof? := some <| match proof? with
      | none => step
      | some p => mkApp6 (mkConst ``Eq.trans [v]) β w cur next p step
    cur := next
  return (cur, proof?)

/-- The lets of `e` zeta-reduced (`mdata` stripped). -/
partial def zetaAll (e : Expr) : Expr :=
  match e with
  | .letE _ _ v b _ => zetaAll (b.instantiate1 v)
  | .mdata _ e => zetaAll e
  | e => e

/-- `Prod.snd (q ps) a₁ a₂` (the pullback of a bridged family `q`, `tFams`) as the family's
application and the arguments. -/
def famPullback? (tFams : Std.HashMap FVarId FamInfo) (v : Expr) : Option (Expr × Array Expr × FamInfo) := do
  let (q, args) ← match v with
    | .app (.app (.app (.app (.app (.const ``Prod.snd _) _) _) q) a₁) a₂ => some (q, #[a₁, a₂])
    | .app (.app (.proj ``Prod 1 q) a₁) a₂ => some (q, #[a₁, a₂])
    | _ => none
  let info ← q.getAppFn.fvarId?.bind (tFams[·]?)
  return (q, args, info)

/-- The twin's equation of a paired lambda (the module doc): for the twin run's term `cur` (the
families opaque, the outer twins already replaced) a proof of `cur = rhs`, where `rhs` is `cur`
with every application `Prod.snd (qv ps) a₁ a₂` of a bridged family's pullback replaced by its
tape `tape ps a₁ a₂`, by the family's bridge `t ps a₁ a₂` (`tFams`); the kernel identifies `rhs`
with the real run's term `res` by beta, zeta and the families' own bindings. Structurally:
`funext` over a lambda, `congrArg` over the components of a pair, at a `let r := V; rest` whose
value is such an application `congrArg (fun r => rest) (t ps a₁ a₂)` and then the rest at the tape
(`Eq.trans`), any other let zeta-reduced, the application itself at the end of a body, and nothing
elsewhere (the primal `(qv ps).1`: `Eq.refl`). Returns `none` when nothing was bridged (the proof
is `Eq.refl`). -/
partial def lamBridge (cur : Expr) : EmitM (Option Expr) := do
  let lctx := (← get).lctx?.getD (← getLCtx)
  let tFams := (← get).tFams
  let level (lctx : LocalContext) (e : Expr) : EmitM Level := do
    withLCtx lctx (← getLocalInstances) (Sym.getLevel e)
  let infer (lctx : LocalContext) (e : Expr) : EmitM Expr := do
    withLCtx lctx (← getLocalInstances) (Meta.inferType e)
  let congr (lctx : LocalContext) (α β a₁ a₂ f h : Expr) : EmitM Expr := do
    return mkApp6 (mkConst ``congrArg [← level lctx α, ← level lctx β]) α β a₁ a₂ f h
  -- `(rhs, proof?)` for `cur`, a term without loose bound variables under `lctx`
  let rec go (cur : Expr) (lctx : LocalContext) : EmitM (Expr × Option Expr) := do
    match cur with
    | .mdata _ e => go e lctx
    | .lam n T b bi =>
      let x ← EmitM.newVar
      let lctx' := lctx.mkLocalDecl x.fvarId! n T
      let bx := b.instantiate1 x
      let (rb, p?) ← go bx lctx'
      let some p := p? | return (cur, none)
      let rhs := Expr.lam n T (rb.abstract #[x]) bi
      -- `funext {T} {fun _ => Tb} cur rhs (fun x => p)`, `Tb` the body's type
      let Tb ← infer lctx' bx
      let (uT, uTb) := (← level lctx' T, ← level lctx' Tb)
      return (rhs, some (mkApp5 (mkConst ``funext [uT, uTb]) T
        (.lam n T (Tb.abstract #[x]) .default) cur rhs (.lam n T (p.abstract #[x]) .default)))
    | .letE n T v b _ =>
      let some (q, args, info) := famPullback? tFams v | go (b.instantiate1 v) lctx
      let v' := mkAppN info.tape (q.getAppArgs ++ args)
      let h := mkAppN info.t (q.getAppArgs ++ args)
      let C := Expr.lam n T b .default
      let β ← infer lctx (b.instantiate1 v)
      let cong ← congr lctx T β v v' C h
      let (rhs₂, p₂?) ← go (b.instantiate1 v') lctx
      let mid := mkApp C v'
      match p₂? with
      | none => return (mid, some cong)
      | some p₂ =>
        return (rhs₂, some (mkApp6 (mkConst ``Eq.trans [← level lctx β]) β cur mid rhs₂ cong p₂))
    | _ =>
      if let some (q, args, info) := famPullback? tFams cur then
        return (mkAppN info.tape (q.getAppArgs ++ args), some (mkAppN info.t (q.getAppArgs ++ args)))
      if cur.isAppOfArity ``Prod.mk 4 then
        let (α, β, a, b) := (cur.getArg! 0, cur.getArg! 1, cur.getArg! 2, cur.getArg! 3)
        let (ra, pa?) ← go a lctx
        let (rb, pb?) ← go b lctx
        if pa?.isNone && pb?.isNone then return (cur, none)
        let mk := cur.appFn!.appFn!
        let P ← infer lctx cur
        -- `(a, b) = (a', b)` by `congrArg (fun z => (z, b))`, then `(a', b) = (a', b')`
        let mid := mkApp2 mk ra b
        let rhs := mkApp2 mk ra rb
        let p₁ ← pa?.mapM fun pa => congr lctx α P a ra (.lam `z α (mkApp2 mk (.bvar 0) b) .default) pa
        let p₂ ← pb?.mapM fun pb => congr lctx β P b rb (mkApp mk ra) pb
        let proof ← match p₁, p₂ with
          | some p₁, none => pure p₁
          | none, some p₂ => pure p₂
          | some p₁, some p₂ =>
            pure (mkApp6 (mkConst ``Eq.trans [← level lctx P]) P cur mid rhs p₁ p₂)
          | none, none => unreachable!
        return (rhs, some proof)
      return (cur, none)
  return (← go cur lctx).2

/-- The emission `k` (its output and the output's term, of type `t`) with the tier on; if a rewrite
fired or a lambda was paired, once more with the tier off and the families opaque into the twins,
and the equalities built (the module doc). Returns the first run's output and term, the bindings
it added, and the equalities. -/
def withTwins (t : EmitM Expr) (k : EmitM (α × Expr)) :
    EmitM (α × Expr × Array Binder × Option NodeEqs) := do
  let s0 ← get
  let lctx ← getLCtx
  let lctx? := if s0.simp?.isSome then some (s0.lctx?.getD lctx) else none
  set { s0 with results := #[], lamResults := {}, twin := false, lctx? }
  let (a, p) ← k
  let s1 ← get
  let binders := s1.binders.extract s0.binders.size
  if s1.rewrites == s0.rewrites && s1.lamResults.isEmpty then return (a, p, binders, none)
  set { s1 with binders := #[], simp? := none, twin := true, opaqueFams := true, lctx? := none }
  let (_, praw) ← k
  let twins := (← get).binders
  modify fun s => { s with
    binders := s1.binders, simp? := s1.simp?, twin := false, opaqueFams := false, pairs := s1.pairs
    lctx? := s1.lctx? }
  withLCtx (s1.lctx?.getD (← getLCtx)) (← getLocalInstances) do
    unless twins.size == s1.results.size do
      throwError "data_synth: the twin emission diverged: {twins.size} twins, \
        {s1.results.size} results"
    let idx : Std.HashMap FVarId Nat := Std.HashMap.insertMany {} (twins.map (·.fvarId) |>.zipIdx)
    let mut eqs : Array Binder := #[]
    for h : j in [0:twins.size] do
      let tw := twins[j]
      let (res, h?) := s1.results[j]!
      let u ← Sym.getLevel tw.type
      let (cur, c?) ← congrTwins twins eqs s1.results idx tw.type u tw.value?.get!
      -- a paired lambda's equation is the `funext` bridge
      let h? ← if s1.lamResults.contains j then lamBridge cur else pure h?
      let proof := match c?, h? with
        | none, none => mkApp2 (mkConst ``Eq.refl [u]) tw.type res
        | some c, none => c | none, some h => h
        | some c, some h => mkApp6 (mkConst ``Eq.trans [u]) tw.type tw.value?.get! cur res c h
      let x ← EmitM.newVar
      eqs := eqs.push {
        fvarId := x.fvarId!, name := (`H).appendIndexAfter j, nondep := true,
        type := mkApp3 (mkConst ``Eq [u]) tw.type (.fvar tw.fvarId) res, value? := some proof }
    let t ← t
    let v ← Sym.getLevel t
    let (_, c?) ← congrTwins twins eqs s1.results idx t v praw
    let proof := c?.getD (mkApp2 (mkConst ``Eq.refl [v]) t p)
    return (a, p, binders, some { twins, eqs, praw, proof })

/-- The engine's entry point: the value of `let n : t := v` (`v` closed), its term `p`, the bindings
of `f'` and the equalities. -/
def emitWithProof (n : Name) (t v : Expr) :
    EmitM (Value × Expr × Array Binder × Option NodeEqs) :=
  withTwins (pure t) do let val ← emitValue n t v #[]; return (val, ← val.toExpr)

/-- The reverse engine's entry point: the value of `let n : t := v` (`v` closed) whose normalized
value is a pair `(a, b)` with `b` a closure that is never materialized here: the pair's value, the
term of the primal `a : tA`, the bindings of `f'` and the equalities about `a` alone. -/
def emitPairWithProof (n : Name) (t tA v : Expr) :
    EmitM (Value × Expr × Array Binder × Option NodeEqs) :=
  withTwins (pure tA) do
    let val ← emitValue n t v #[]
    let .pair _ a _ _ := val | throwError "data_synth: the output is not a pair{indentExpr v}"
    return (val, ← a.toExpr)

/-- The closure value `clo` replayed on the argument values `args` (each passed as the template
`.bvar 0` under the environment `#[v]`, so that an atom, a pair or a closure passes through), as
the value of `let n : t := …` (`t` closed): the reverse engine forces a pullback chain level by
level with the cotangents as values. -/
def applyClosure (n : Name) (t : Expr) (clo : Value) (args : Array Value) : EmitM Value := do
  let .closure ps body env := clo | throwError "data_synth: not a closure"
  replayV n t ps body env (args.map fun v => (.bvar 0, #[v]))

/-- The closed lambda `f` replayed on the argument values `args`, as `applyClosure` (its parameters
and body under the empty environment). -/
def applyLambda (n : Name) (t f : Expr) (args : Array Value) : EmitM Value := do
  let (ps, body) := lamTelescope f
  replayV n t ps body #[] (args.map fun v => (.bvar 0, #[v]))

/-- The closed function `f = fun x₁ … xₖ => body` normalized as the outermost scope (`f` shared
on entry, each `xᵢ` a lambda binder on a fresh variable whose atom extends the environment,
`body` emitted as a term through `withTwins`, the telescope closed once without its dead bindings
and hash-consed), with the tier on if `simp?` is set. Returns also the final state, the lambda
binders, the bindings, the body's term and the equalities (for tests). -/
def normalizeFunEqs (f : Expr) (varBase : Name) (simp? : Option Sym.Simp.Theorems := none) :
    SymM (Expr × EmitState × Array Binder × Array Binder × Expr × Option NodeEqs) := do
  let f ← shareCommon f
  let (ps, body) := lamTelescope f
  let lctx ← getLCtx
  let ((lams, p, binders, eqs?), s) ← (show EmitM _ from do
      let (lams, env) ← lamBinders ps #[]
      let bodyType : EmitM Expr := do
        let mut T ← Meta.inferType f
        for b in lams do T := T.bindingBody!.instantiate1 (.fvar b.fvarId)
        return T
      let (_, p, binders, eqs?) ← withTwins bodyType do return ((), ← emitTerm body env)
      return (lams, p, binders, eqs?)).run
        { varBase, nextVar := 0, simp?, lctx? := if simp?.isSome then some lctx else none }
  let r ← closeTelescope (lams ++ binders) p (share := true) (dropUnused := true)
  return (r, s, lams, binders, p, eqs?)

/-- `normalizeFunEqs`: the result and the number of visited nodes. -/
def normalizeFun (f : Expr) (varBase : Name) (simp? : Option Sym.Simp.Theorems := none) :
    SymM (Expr × Nat) := do
  let (r, s, _) ← normalizeFunEqs f varBase simp?
  return (r, s.visits)

end NumLeanAD.DataSynth
