/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean

/-!
# `assuming … in … rewrite_by …`

```
assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfRCOps R) in
  (revFDeriv R (fun x => x.dot y) x).2 1
rewrite_by simp only [revFDeriv_simproc]
```

A term elaborator in the shape of SciLean's `rewrite_by … assuming` (`SciLean/Util/RewriteBy.lean`).
The binders are the assumptions: hypotheses and local instances, elaborated as local variables
(`elabBinders`), and a binder with a default value `(x : T := v)` as a *let-bound* local instance,
which is a `letI x : T := v` around the term: inlined, so that the term is elaborated exactly as a
statement with `letI := rclikeOfRCOps R` is (the engine matches a rule's instance arguments
structurally, and the same class found through a local variable is another term). A let-bound
assumption comes after the hypotheses its value uses. The term is elaborated under the
assumptions, the `conv` sequence rewrites it (`rewrite_by` is optional; it runs with the let-bound
assumptions also present as let-bound local instances, so that the engine can synthesize the
instances of the types its rules introduce, and their occurrences are replaced by the values
afterwards), and the result is returned free of them:

1. **instance normalization**: for every subterm in an instance position (an instance-implicit
   argument, or an argument whose type is a class) that depends on an assumption (mentions an
   assumed variable or the value of a let-bound one) and whose type does not, the class is
   synthesized again *outside* the assumptions (the assumed variables removed from the local
   context and the local instances) and the subterm replaced by the instance found when the two
   are definitionally equal at instances transparency (the engine fills a rule's
   `[NormedSpace K X]` with a lawful-tier instance whose `SMul` is the operations' `SMul` up to
   unfolding instances, and only the latter is meaningful without the laws);
2. the result must not mention any assumption; otherwise the error names the first instance
   subterm that could not be normalized (and why) or the first assumed variable left, with its
   type.

The term is parsed at precedence 2, above NumLean's trailing `term rewrite_by convSeq`
(precedence 1): `assuming bs in t rewrite_by cs` is always `assuming`'s own `rewrite_by`, on the
term with the let-bound values inlined, never `assuming bs in (t rewrite_by cs)`, where `t` would be
elaborated and rewritten with the let-bound variable as its instance (the engine's keys then carry
that variable in place of the stated instance, and a `simple` rule at the scalar does not match).

`set_option trace.NumLeanAD.assuming true` shows the term after each step;
`set_option NumLeanAD.assuming.check false` logs the final error instead of failing.

The definition keeps the rewritten term only, so the equation `t = t'` of `rewrite_by` also goes to
the kernel as an auxiliary theorem (`rewriteBy`); without it no proof of a synthesized program in a
`def` would ever be checked.
-/

public meta section

namespace NumLeanAD.Assuming

open Lean Meta Elab Term

initialize registerTraceClass `NumLeanAD.assuming

register_option NumLeanAD.assuming.check : Bool := {
  defValue := true
  descr := "`assuming`: fail when the result still depends on an assumption (off: log the error \
    and return the result anyway, to inspect what is left)" }

open Lean.Parser.Tactic.Conv in
/-- `assuming bs in t rewrite_by conv`: compute a program with the help of facts that the program
itself must not depend on.

The typical use is to get a runnable derivative at a generic scalar. Derivatives are defined over
Mathlib's real analysis (`RCLike R`, normed spaces), which a scalar like `Float64` does not have;
but the program that `revFDeriv_simproc` produces only uses the arithmetic operations. So:

```
def gradDot {R Rs : Type} [RealModelOps R Rs] {n : Nat} (x y : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfRCOps R) in
    (revFDeriv R (fun x => x.dot y) x).2 1
  rewrite_by simp only [revFDeriv_simproc]
```

`t` is elaborated with the binders `bs` (hypotheses, instances, and `(x : T := v)` for an instance
given by a value) in scope, rewritten by `conv`, and the result must then make sense **without**
them: every instance found through an assumption is replaced by the same instance found without
it, and anything that still mentions an assumption is an error naming it. The rewriting is proved;
the proof goes to the kernel as an auxiliary theorem. So `gradDot` above runs at `Float64`, and is
known to be the gradient at every lawful scalar.

`set_option trace.NumLeanAD.assuming true` shows each step; `set_option NumLeanAD.assuming.check
false` turns the final check into a logged error, to inspect what is left. -/
syntax (name := assumingRewriteBy)
  "assuming" (ppSpace bracketedBinder)* " in " term:2 (" rewrite_by " convSeq)? : term

/-- A binder `(x : T := v)`: a let-bound assumption. -/
structure LetBinder where
  id : Syntax
  type : Syntax
  value : Syntax

/-- The hypotheses (for `elabBinders`) and the let-bound assumptions, in order. -/
def splitBinders (bs : Array Syntax) : TermElabM (Array Syntax × Array LetBinder) := do
  let mut hyps := #[]
  let mut lets := #[]
  for b in bs do
    let b := if b.isOfKind nullKind && b.getNumArgs == 1 then b[0] else b
    if b.isOfKind ``Lean.Parser.Term.explicitBinder && !b[3].isNone
        && b[3][0].isOfKind ``Lean.Parser.Term.binderDefault then
      if b[2].isNone then
        throwErrorAt b "assuming: a let-bound assumption needs its type: `(x : T := v)`"
      for id in b[1].getArgs do
        lets := lets.push { id, type := b[2][1], value := b[3][0][1] }
    else
      hyps := hyps.push b
  return (hyps, lets)

/-- `e` rewritten by the `conv` sequence `cs` (as SciLean's `rewrite_by`). -/
def rewriteBy (e : Expr) (cs : TSyntax ``Lean.Parser.Tactic.Conv.convSeq) : TermElabM Expr := do
  let (rhs, eq) ← Tactic.Conv.mkConvGoalFor e
  let goals ← Tactic.run eq.mvarId! do
    let (lhsNew, proof) ← Tactic.Conv.convert e (Tactic.evalTactic (← `(conv| ($cs))))
    Tactic.Conv.updateLhs lhsNew proof
  match goals with
  | [g] => g.refl
  | _ => throwError "assuming: `rewrite_by` left {goals.length} goals"
  -- the definition keeps the rewritten term only, so the equation goes to the kernel on its own
  discard <| mkAuxTheorem (← mkEq e (← instantiateMVars rhs)) (← instantiateMVars eq) (zetaDelta := true)
  instantiateMVars rhs

/-- An instance subterm that could not be normalized, with its type and the reason. -/
structure Failure where
  term : Expr
  type : Expr
  reason : MessageData

/-- The instance normalization pass of the module docstring: `assumed` are the hypotheses,
`values` the values of the let-bound assumptions. The failures are collected for the error
message. -/
partial def normalizeInstances (assumed : Array FVarId) (values : Array Expr) (e : Expr) :
    StateRefT (Array Failure) MetaM Expr :=
  go e
where
  depends (e : Expr) : Bool := e.hasAnyFVar (assumed.contains ·) || values.any (·.occurs e)
  /-- The instance of the type of `a` outside the assumptions, if it is definitionally `a`. -/
  synthOutside (a : Expr) : StateRefT (Array Failure) MetaM (Option Expr) := do
    let ty ← instantiateMVars (← inferType a)
    if depends ty then return none
    let lctx := assumed.foldl (fun (l : LocalContext) x => l.erase x) (← getLCtx)
    let insts := (← getLocalInstances).filter fun li => !assumed.contains li.fvar.fvarId!
    let inst? ← withLCtx lctx insts do
      try synthInstance? ty catch _ => pure none
    match inst? with
    | none =>
      modify (·.push { term := a, type := ty, reason := m!"no instance outside the assumptions" })
      return none
    | some inst =>
      if ← withTransparency .instances (isDefEq inst a) then return some inst
      let reason := m!"not definitionally equal (at instances transparency) to the instance \
        found outside the assumptions" ++ indentExpr inst
      modify (·.push { term := a, type := ty, reason })
      return none
  go (e : Expr) : StateRefT (Array Failure) MetaM Expr := do
    unless depends e do return e
    match e with
    | .app .. =>
      let f := e.getAppFn
      let mut args := e.getAppArgs
      let finfo ← getFunInfoNArgs f args.size
      for i in [0:args.size] do
        let a := args[i]!
        unless depends a do continue
        let isInst ← pure (finfo.paramInfo[i]?.any (·.isInstImplicit))
          <||> (return (← isClass? (← inferType a)).isSome)
        if isInst then
          if let some a' ← synthOutside a then
            args := args.set! i a'
            continue
        args := args.set! i (← go a)
      return mkAppN (← go f) args
    | .lam n t b bi =>
      withLocalDecl n bi (← go t) fun x => do
        mkLambdaFVars #[x] (← go (b.instantiate1 x))
    | .forallE n t b bi =>
      withLocalDecl n bi (← go t) fun x => do
        mkForallFVars #[x] (← go (b.instantiate1 x))
    | .letE n t v b _ =>
      withLetDecl n (← go t) (← go v) fun x => do
        mkLetFVars #[x] (← go (b.instantiate1 x))
    | .mdata _ b => return e.updateMData! (← go b)
    | .proj _ _ b => return e.updateProj! (← go b)
    | _ => return e

/-- `k` under the let-bound assumptions as let-bound local instances, with their values: the term
is elaborated with the values inlined (a rule's instance arguments match structurally), but the
engine synthesizes the instances of the types a rule introduces (`NormedAddCommGroup (X × A)` for
a fold with state `A`, through `NormedAddCommGroup R` of the assumed `RCLike R`), which needs the
assumption as a local instance; the caller replaces the variables by their values afterwards. -/
def withLetInstances (lets : List LetBinder) (values : List Expr)
    (k : Array (Expr × Expr) → TermElabM α) : TermElabM α :=
  go lets values #[]
where
  go : List LetBinder → List Expr → Array (Expr × Expr) → TermElabM α
    | l :: ls, v :: vs, acc => do
      let name := if l.id.isIdent then l.id.getId else `inst
      withLetDecl name (← inferType v) v fun x =>
        withNewLocalInstances #[x] 0 do go ls vs (acc.push (x, v))
    | _, _, acc => k acc

/-- `e` free of the assumptions `assumed` and of the `values` of the let-bound ones: the instance
normalization, then the check (module doc). -/
def freeOfAssumptions (assumed : Array FVarId) (values : Array Expr) (e : Expr) :
    TermElabM Expr := do
  let (r, failures) ← (normalizeInstances assumed values e).run #[]
  trace[NumLeanAD.assuming] "normalized{indentExpr r}"
  if r.hasAnyFVar (assumed.contains ·) then
    let mut msg := m!"assuming: the result depends on the assumptions{indentExpr r}"
    if let some f := failures[0]? then
      msg := msg ++ m!"\nthe instance subterm{indentExpr f.term}\nof type{indentExpr f.type}"
        ++ m!"\ncould not be normalized: {f.reason}"
    else if let some x := r.find? fun s => s.isFVar && assumed.contains s.fvarId! then
      msg := msg ++ m!"\nthe assumption {x} : {← inferType x} is left"
    if NumLeanAD.assuming.check.get (← getOptions) then throwError msg else logError msg
  return r

/-- `assuming` over a context that is already open: `assumed` are local variables (hypotheses and
local instances), `lets` the let-bound local instances of the context with their values. `t` is
elaborated here, the let-bound instances inlined (as the `letI` of `elabAssumingCore`), rewritten
by `cs?` and freed of all of them. For a caller that elaborates several terms and statements under
the same assumptions (`autodiff`): the instances are synthesized once for all of them, and the
engine's derivations can be shared (`DataSynth.withMemo`). -/
def elabInContext (assumed : Array Expr) (lets : Array (Expr × Expr)) (t : Term)
    (cs? : Option (TSyntax ``Lean.Parser.Tactic.Conv.convSeq)) : TermElabM Expr := do
  let inline (e : Expr) := lets.foldl (init := e) fun e (x, v) => e.replaceFVar x v
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e := inline (← instantiateMVars e)
  trace[NumLeanAD.assuming] "elaborated{indentExpr e}"
  let e ← match cs? with
    | some cs => pure (inline (← rewriteBy e cs))
    | none => pure e
  trace[NumLeanAD.assuming] "rewritten{indentExpr e}"
  freeOfAssumptions ((assumed ++ lets.map (·.1)).map (·.fvarId!)) (lets.map (·.2)) e

/-- Elaborates `t` under the assumptions, rewrites it and frees the result of them. -/
def elabAssumingCore (bs : Array Syntax) (t : Syntax)
    (cs? : Option (TSyntax ``Lean.Parser.Tactic.Conv.convSeq)) (expectedType? : Option Expr) :
    TermElabM Expr := do
  let (hyps, lets) ← splitBinders bs
  elabBinders hyps fun xs => do
    -- the let-bound assumptions, as `letI`s around the term
    let mut t : Term := ⟨t⟩
    for l in lets.reverse do
      let id : Ident := if l.id.isIdent then ⟨l.id⟩ else mkIdent `inst
      t ← `(letI $id : $(⟨l.type⟩) := $(⟨l.value⟩); $t)
    let values ← lets.mapM fun l => do
      let v ← elabTermEnsuringType l.value (← elabType l.type)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v
    let e ← elabTerm t expectedType?
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    trace[NumLeanAD.assuming] "elaborated (mvars {e.hasMVar}, fvars \
      {(collectFVars {} e).fvarIds.map mkFVar}){indentExpr e}"
    let e ← match cs? with
      | some cs => withLetInstances lets.toList values.toList fun insts => do
        let r ← rewriteBy e cs
        -- the instances the engine synthesized through the let-bound assumptions, by value
        pure (insts.foldl (init := r) fun r (x, v) => r.replaceFVar x v)
      | none => pure e
    trace[NumLeanAD.assuming] "rewritten{indentExpr e}"
    freeOfAssumptions (xs.map (·.fvarId!)) values e

@[term_elab assumingRewriteBy] def elabAssuming : TermElab := fun stx expectedType? => do
  match stx with
  | `(assuming $bs* in $t $[rewrite_by $cs?]?) =>
    elabAssumingCore (bs.map (·.raw)) t cs? expectedType?
  | _ => throwUnsupportedSyntax

end NumLeanAD.Assuming
