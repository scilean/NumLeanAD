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
  where it escapes into an opaque position;
* a **closure** (a lambda) is its parameters, its body template and its environment (declared
  here, implemented in the next step: an application replays the body);
* a **computation** (anything else) is bound once, as a `Binder` in `EmitState.binders`, and its
  variable is the atom of every later use.

`emitTerm` normalizes a template in term position: the lets met on the way are hoisted into the
current scope (strict positions only in this step: lambdas and branches are scopes, next step),
projections of a known pair reduce, aliases and nested lets vanish, and the rest is rebuilt with
the plain constructors (the result is hash-consed once when the scope is closed). `normalizeFun`
runs it on a closed `fun x₁ … xₖ => body` and closes the lambda binders and the emitted bindings
once, dropping the dead ones (`closeTelescope` with `dropUnused`).

Cost contract. Every node of the template is visited once (`EmitState.visits` counts the calls of
`emitTerm` and `emitValue`), plus O(1) per use of an environment entry: an atom is itself, a
pair's tuple is one application node per level of its nesting over the components' terms (an
atom each), and a projection of a pair reads the component; the template of a value is traversed
once, when the value is created, and never again at its uses. Nothing is substituted into or
traversed in the remaining template per binding: the environment grows by one entry per let, and
the bindings are appended in scope order. Instantiating a type, or another term that is not
normalized (a sort, a constant, a forall), with the environment costs the size of the term plus
the range of its loose bound variables (the entries materialized for it); a term without loose
bound variables costs nothing. The closing pass at the end traverses every binder once.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta Sym Sym.Internal

/-- The value class of a bound variable of a template. `mk` is the head `Prod.mk α β` of the
pair, instantiated; a closure's parameters are name, binder info and type (under the previous
parameters). -/
inductive Value where
  | atom (e : Expr)
  | pair (mk : Expr) (fst snd : Value)
  | closure (params : Array (Name × BinderInfo × Expr)) (body : Expr) (env : Array Value)
  deriving Inhabited

structure EmitState where
  /-- The bindings of the current scope, in order. -/
  binders : Array Binder := #[]
  /-- The variables are `varBase.k` with dense `k`, so `closeTelescope` finds their positions
  through an array. -/
  varBase : Name
  nextVar : Nat
  /-- The calls of `emitTerm` and `emitValue`: one per visited node of the templates. -/
  visits : Nat := 0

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

/-- The term of a value in the current scope: an atom is itself, a pair is its tuple over the
components' terms (plain constructors), a closure is the next step's. -/
partial def Value.toExpr : Value → EmitM Expr
  | .atom e => pure e
  | .pair mk a b => return mkApp2 mk (← a.toExpr) (← b.toExpr)
  | .closure _ body _ => throwError "data_synth: not supported yet{indentExpr body}"

/-- `e` with its loose bound variables replaced by the terms of the environment's entries: `e`
itself when it has none, else the last `looseBVarRange` entries are materialized. -/
def inst (e : Expr) (env : Array Value) : EmitM Expr := do
  if !e.hasLooseBVars then return e
  let k := min e.looseBVarRange env.size
  return e.instantiateRev (← (env.extract (env.size - k) env.size).mapM Value.toExpr)

/-- The environment's entry of the bound variable `i`. -/
def lookup? (i : Nat) (env : Array Value) : Option Value :=
  if i < env.size then env[env.size - 1 - i]? else none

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
      match resolve? p env with
      | some (.pair _ a b) => some (if i == 0 then a else b)
      | _ => none
    | none => none

def countVisit : EmitM Unit := modify fun s => { s with visits := s.visits + 1 }

mutual

/-- The template `e` normalized as a term in the current scope under `env`: its lets are hoisted
into `EmitState.binders`, a projection of a tuple is the component, a strict application is
rebuilt over its normalized function and argument, and a term that is not normalized (a type, a
sort, a constant, a literal, a variable) is instantiated with the environment. -/
partial def emitTerm (e : Expr) (env : Array Value) : EmitM Expr := do
  countVisit
  match e with
  | .bvar i =>
    let some v := lookup? i env | throwError "data_synth: loose bound variable {e}"
    v.toExpr
  | .letE n t v b _ => emitTerm b (env.push (← emitValue n t v env))
  | .mdata _ e => emitTerm e env
  | .lam .. => throwError "data_synth: not supported yet{indentExpr e}"
  | .proj ``Prod i p => projTerm i p env fun p' => pure (.proj ``Prod i p')
  | .proj s i p => return .proj s i (← emitTerm p env)
  | .app f a =>
    if let some (i, p) := projOf? e then projTerm i p env fun p' => return mkApp (← inst f env) p'
    else return mkApp (← emitTerm f env) (← emitTerm a env)
  | _ => inst e env

/-- The `i`-th projection of `p` in term position: the component if `p` normalizes to a tuple,
else `rebuild` applied to the normalized `p`. -/
partial def projTerm (i : Nat) (p : Expr) (env : Array Value) (rebuild : Expr → EmitM Expr) :
    EmitM Expr := do
  let p' ← emitTerm p env
  if p'.isAppOfArity ``Prod.mk 4 then return p'.getArg! (2 + i) else rebuild p'

/-- The value class of `let n : t := v` under `env`: an alias is the variable's value, an atom is
itself, a nested let is emitted first, a pair's components are values of their own (`n₁`, `n₂`),
a projection of a known pair is the component, and anything else is a computation: its
normalized term, bound once (`ofTerm`). -/
partial def emitValue (n : Name) (t : Expr) (v : Expr) (env : Array Value) : EmitM Value := do
  countVisit
  match v with
  | .bvar i =>
    let some r := lookup? i env | throwError "data_synth: loose bound variable {v}"
    return r
  | .mdata _ v => emitValue n t v env
  | .letE n' t' v' b _ => emitValue n t b (env.push (← emitValue n' t' v' env))
  | .lam .. => throwError "data_synth: not supported yet{indentExpr v}"
  | _ =>
    if isAtom v then return .atom (← inst v env)
    if v.isAppOfArity ``Prod.mk 4 then
      return .pair (← inst v.appFn!.appFn! env)
        (← emitValue (n.appendAfter "₁") (v.getArg! 0) (v.getArg! 2) env)
        (← emitValue (n.appendAfter "₂") (v.getArg! 1) (v.getArg! 3) env)
    if let some (i, p) := projOf? v then
      if let some (.pair _ a b) := resolve? p env then return if i == 0 then a else b
    ofTerm n (← inst t env) (← emitTerm v env)

/-- The value class of the normalized term `r` of `let n : t := r`: an atom is itself, a tuple is
a pair of the values of its components, anything else is bound. -/
partial def ofTerm (n : Name) (t : Expr) (r : Expr) : EmitM Value := do
  if isAtom r then return .atom r
  if r.isAppOfArity ``Prod.mk 4 then
    return .pair r.appFn!.appFn! (← ofTerm (n.appendAfter "₁") (r.getArg! 0) (r.getArg! 2))
      (← ofTerm (n.appendAfter "₂") (r.getArg! 1) (r.getArg! 3))
  let x ← EmitM.newVar
  modify fun s => { s with
    binders := s.binders.push { fvarId := x.fvarId!, name := n, type := t, value? := some r } }
  return .atom x

end

/-- The closed function `f = fun x₁ … xₖ => body` normalized: `f` is shared on entry, each `xᵢ`
is a lambda binder on a fresh variable whose atom extends the environment, `body` is emitted as a
term, and the telescope is closed once without its dead bindings. Returns the result and the
number of visited nodes. -/
def normalizeFun (f : Expr) (varBase : Name) : SymM (Expr × Nat) := do
  let f ← shareCommon f
  let run : EmitM Expr := do
    let mut lams : Array Binder := #[]
    let mut env : Array Value := #[]
    let mut body := f
    while body.isLambda do
      let .lam n t b bi := body | unreachable!
      let x ← EmitM.newVar
      lams := lams.push { fvarId := x.fvarId!, name := n, type := ← inst t env, bi }
      env := env.push (.atom x)
      body := b
    let body' ← emitTerm body env
    closeTelescope (lams ++ (← get).binders) body' (dropUnused := true)
  let (r, s) ← run.run { varBase, nextVar := 0 }
  return (r, s.visits)

end NumLeanAD.DataSynth
