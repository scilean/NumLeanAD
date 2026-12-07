/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanAD.Meta.Tactic.DataSynth.Rule

/-!
# Rule compilation: kinds, patterns and sample matches for the forward rules
-/

open Lean Meta NumLeanAD.DataSynth

meta section

/-- `HasFwdFDeriv K f f'`, registered by `@[data_synth out f' in f]`. -/
def getFwd : MetaM RelDecl := do
  let some d ← getRelDecl? ``NumLeanAD.HasFwdFDeriv | throwError "HasFwdFDeriv is not registered"
  return d

-- 10 arguments, `f` at 8, `f'` at 9
#eval show MetaM Unit from do
  let d ← getFwd
  unless d.nargs == 10 && d.fnArg == 8 && d.outArg == 9 do throwError "{repr d}"
  unless (← getRelDecl? ``Nat).isNone do throwError "Nat is a relation"

/-- The 19 forward rules with the expected kind and head. -/
def fwdRules : List (Name × RuleKind × Name) := [
  (``NumLeanAD.HasFwdFDeriv.id_rule, .id, .anonymous),
  (``NumLeanAD.HasFwdFDeriv.const_rule, .const, .anonymous),
  (``NumLeanAD.HasFwdFDeriv.comp_rule, .comp, .anonymous),
  (``NumLeanAD.HasFwdFDeriv.let_rule, .letE, .anonymous),
  (``NumLeanAD.HasFwdFDeriv.proj_rule, .proj, .anonymous),
  (``Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule, .fn, ``Prod.mk),
  (``Prod.fst.arg_self.HasFwdFDeriv_proj_rule, .simple, ``Prod.fst),
  (``Prod.snd.arg_self.HasFwdFDeriv_proj_rule, .simple, ``Prod.snd),
  (``HAdd.hAdd.arg_a0a1.HasFwdFDeriv_comp_rule, .fn, ``HAdd.hAdd),
  (``HSub.hSub.arg_a0a1.HasFwdFDeriv_comp_rule, .fn, ``HSub.hSub),
  (``Neg.neg.arg_a0.HasFwdFDeriv_comp_rule, .fn, ``Neg.neg),
  (``Neg.neg.arg_a0.HasFwdFDeriv_simple_rule, .simple, ``Neg.neg),
  (``HSMul.hSMul.arg_a0a1.HasFwdFDeriv_comp_rule, .fn, ``HSMul.hSMul),
  (``HMul.hMul.arg_a0a1.HasFwdFDeriv_comp_rule, .fn, ``HMul.hMul),
  (``HDiv.hDiv.arg_a0a1.HasFwdFDeriv_comp_rule, .fn, ``HDiv.hDiv),
  (``HDiv.hDiv.arg_a0.HasFwdFDeriv_comp_rule, .fn, ``HDiv.hDiv),
  (``Real.exp.arg_x.HasFwdFDeriv_simple_rule, .simple, ``Real.exp),
  (``Real.sin.arg_x.HasFwdFDeriv_simple_rule, .simple, ``Real.sin),
  (``Real.cos.arg_x.HasFwdFDeriv_simple_rule, .simple, ``Real.cos)]

-- Kinds and heads; no type checks in the `fn`/`simple` patterns; the templates keep their lets.
#eval show MetaM Unit from do
  let fwd ← getFwd
  for (thm, kind, head) in fwdRules do
    let r ← compileRule fwd thm
    unless r.kind == kind && r.head == head do
      throwError "{thm}: kind {repr r.kind}, head {r.head}"
    if kind == .fn || kind == .simple then
      unless r.pattern.checkTypeMask?.isNone do throwError "{thm}: the pattern checks types"
      unless r.args.size == (← getConstInfo thm).type.getNumHeadForalls do
        throwError "{thm}: {r.args.size} argument sources"
  let r ← compileRule fwd ``HMul.hMul.arg_a0a1.HasFwdFDeriv_comp_rule
  let numLets (e : Expr) : Nat := Id.run do
    let mut n := 0
    let mut todo := #[e]
    while !todo.isEmpty do
      let e := todo.back!
      todo := todo.pop
      match e with
      | .letE _ t v b _ => n := n + 1; todo := todo ++ #[t, v, b]
      | .app f a => todo := todo ++ #[f, a]
      | .lam _ t b _ | .forallE _ t b _ => todo := todo ++ #[t, b]
      | _ => pure ()
    return n
  unless r.fn.isLambda && numLets r.out == 6 do
    throwError "mul: fn{indentExpr r.fn}\nout has {numLets r.out} lets"
  unless r.args == #[.var 0, .var 1, .var 2, .var 3, .var 4, .slotFn 0, .slotFn 1, .slotOut 0,
      .slotOut 1, .slotProof 0, .slotProof 1] && r.numSlots == 2 && r.entries == #[0, 1] do
    throwError "mul: {repr r.args}"
  let r ← compileRule fwd ``HDiv.hDiv.arg_a0a1.HasFwdFDeriv_comp_rule
  unless r.args.back? == some .side do throwError "div: {repr r.args}"

/-- A variable `a : Y` of an open body under `x : X` with `F`, `F'` and `h : HasFwdFDeriv ℝ F F'`
for `fun x => a`. -/
def withSlot (X Y : Expr) (k : Expr × Expr × Expr × Expr → MetaM α) : MetaM α := do
  withLocalDeclD `F (← mkArrow X Y) fun F => do
  withLocalDeclD `F' (← mkArrow X (← mkArrow X (← mkAppM ``Prod #[Y, Y]))) fun F' => do
  withLocalDeclD `h (← mkAppM ``NumLeanAD.HasFwdFDeriv #[mkConst ``Real, F, F']) fun h => do
  withLocalDeclD `a Y fun a => k (a, F, F', h)

/-- The key of `body`, whose arguments `slots` depend on the variable. -/
def keyOf (body : Expr) (slots : Array (Expr × Expr × Expr × Expr)) : MetaM Expr := do
  let fwd ← getFwd
  let instArgs ← fwd.instArgs
  let entries ← slots.mapM fun (a, _, _, h) => do mkSlot instArgs a (← inferType h).appFn!.appFn!
  let key := mkKey (← Typed.infer body) entries
  check key
  return key

/-- The rule `thm` does not match the key of `body`. -/
def checkNoMatch (thm : Name) (body : Expr) (slots : Array (Expr × Expr × Expr × Expr)) :
    MetaM Unit := do
  let fwd ← getFwd
  let r ← compileRule fwd thm
  let key ← keyOf body slots
  if (← Sym.SymM.run do r.pattern.match? (← Sym.shareCommon key)).isSome then
    throwError "{thm}: matches{indentExpr key}"

/-- Matches the rule `thm` with the key of `body`: every variable is assigned by the match alone,
and the application of `thm` type-checks. -/
def checkMatch (thm : Name) (body : Expr) (slots : Array (Expr × Expr × Expr × Expr)) :
    MetaM Unit := do
  let fwd ← getFwd
  let r ← compileRule fwd thm
  let key ← keyOf body slots
  let res ← Sym.SymM.run do
    let key ← Sym.shareCommon key
    modifyThe Meta.State fun s => { s with cache := { s.cache with synthInstance := {} } }
    let some res ← r.pattern.match? key | throwError "{thm}: no match with{indentExpr key}"
    unless (← getThe Meta.State).cache.synthInstance.isEmpty do
      throwError "{thm}: the match synthesized an instance"
    unless (← getThe Sym.State).defEqI.isEmpty do
      throwError "{thm}: the match compared instances with `isDefEq`"
    return res
  unless res.unresolvedInsts.isEmpty && res.args.size == r.pattern.varTypes.size
      && res.args.all (!·.hasMVar) && res.us.all (!·.hasMVar) do
    throwError "{thm}: the match left something open: {res.args} {res.us}"
  let args ← r.args.mapM fun
    | .var k => pure res.args[k]!
    | .slotFn i => pure slots[i]!.2.1
    | .slotOut i => pure slots[i]!.2.2.1
    | .slotProof i => pure slots[i]!.2.2.2
    | .side => throwError "{thm}: side condition"
    | .split .. => throwError "{thm}: split"
  let us := res.us.take r.levelParams.length
  let pf := mkAppN (mkConst thm us) args
  check pf
  -- the raw templates at the arguments are the function and the output of the conclusion
  let inst (e : Expr) := (e.instantiateLevelParams r.levelParams us).instantiateRev args
  let type ← inferType pf
  unless type.isAppOf fwd.name && inst r.fn == type.getArg! fwd.fnArg
      && inst r.out == type.getArg! fwd.outArg do
    throwError "{thm}: the templates do not give the conclusion{indentExpr type}"
  if r.kind == .simple then
    -- the rule's domain is the codomain of the argument: `comp_rule` accepts the two proofs
    check (← mkAppM ``NumLeanAD.HasFwdFDeriv.comp_rule #[pf, slots[0]!.2.2.2])

#eval show MetaM Unit from do
  let R := mkConst ``Real
  let RR ← mkAppM ``Prod #[R, R]
  withSlot R R fun s₁ => withSlot R R fun s₂ => do
    checkMatch ``HMul.hMul.arg_a0a1.HasFwdFDeriv_comp_rule (← mkAppM ``HMul.hMul #[s₁.1, s₂.1])
      #[s₁, s₂]
    checkMatch ``HAdd.hAdd.arg_a0a1.HasFwdFDeriv_comp_rule (← mkAppM ``HAdd.hAdd #[s₁.1, s₂.1])
      #[s₁, s₂]
    checkMatch ``Real.sin.arg_x.HasFwdFDeriv_simple_rule (← mkAppM ``Real.sin #[s₁.1]) #[s₁]
    withLocalDeclD `c R fun c => do
      checkMatch ``HDiv.hDiv.arg_a0.HasFwdFDeriv_comp_rule (← mkAppM ``HDiv.hDiv #[s₁.1, c]) #[s₁]
      -- the slot is the first argument; two arguments with the variable need the other rule
      checkNoMatch ``HDiv.hDiv.arg_a0.HasFwdFDeriv_comp_rule (← mkAppM ``HDiv.hDiv #[c, s₁.1]) #[s₁]
      checkNoMatch ``HDiv.hDiv.arg_a0.HasFwdFDeriv_comp_rule (← mkAppM ``HDiv.hDiv #[s₁.1, s₂.1])
        #[s₁, s₂]
    checkNoMatch ``HMul.hMul.arg_a0a1.HasFwdFDeriv_comp_rule (← mkAppM ``HAdd.hAdd #[s₁.1, s₂.1])
      #[s₁, s₂]
  withSlot R R fun s₁ => withSlot R RR fun s₂ => do
    checkMatch ``Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule (← mkAppM ``Prod.mk #[s₁.1, s₂.1])
      #[s₁, s₂]
  withSlot R (← mkAppM ``Prod #[R, RR]) fun s => do
    checkMatch ``Prod.snd.arg_self.HasFwdFDeriv_proj_rule (← mkAppM ``Prod.snd #[s.1]) #[s]

/-! ## `@[data_synth]`: the registered rules, in selection order -/

#eval show MetaM Unit from do
  let rel := ``NumLeanAD.HasFwdFDeriv
  let names (head : Name) : MetaM (Array Name) := return (← getRules rel head).map (·.thmName)
  let expect (head : Name) (thms : Array Name) : MetaM Unit := do
    let got ← names head
    unless got == thms do throwError "{head}: {got} instead of {thms}"
  expect ``HMul.hMul #[``HMul.hMul.arg_a0a1.HasFwdFDeriv_comp_rule]
  expect ``HDiv.hDiv #[``HDiv.hDiv.arg_a0.HasFwdFDeriv_comp_rule,
    ``NumLeanAD.HDiv.hDiv.arg_a0.HasFwdFDeriv_const_rule, ``HDiv.hDiv.arg_a0a1.HasFwdFDeriv_comp_rule]
  expect ``Neg.neg #[``Neg.neg.arg_a0.HasFwdFDeriv_simple_rule,
    ``Neg.neg.arg_a0.HasFwdFDeriv_comp_rule]
  expect ``Real.sin #[``Real.sin.arg_x.HasFwdFDeriv_simple_rule]
  expect ``Real.sqrt #[]
  -- every `fn` and `simple` rule is found under its head, with the kind it was compiled to
  for (thm, kind, head) in fwdRules do
    if kind == .fn || kind == .simple then
      let rs ← getRules rel head
      let some r := rs.find? (·.thmName == thm) | throwError "{thm} is not registered"
      unless r.kind == kind && r.head == head && r.relName == rel do throwError "{thm}: {repr r.kind}"
  for (kind, thm) in [(RuleKind.id, ``NumLeanAD.HasFwdFDeriv.id_rule),
      (.const, ``NumLeanAD.HasFwdFDeriv.const_rule), (.comp, ``NumLeanAD.HasFwdFDeriv.comp_rule),
      (.letE, ``NumLeanAD.HasFwdFDeriv.let_rule)] do
    let some r ← getLambdaRule? rel kind | throwError "no {repr kind} rule"
    unless r.thmName == thm && r.kind == kind do throwError "{repr kind}: {r.thmName}"
  unless (← getLambdaRule? rel .fn).isNone && (← getLambdaRule? `Nat .id).isNone do
    throwError "a lambda rule where there is none"

/-! ## Reverse rules: premises in sibling relations, `proj` and `conv` -/

def getRev (n : Name) : MetaM RelDecl := do
  let some d ← getRelDecl? n | throwError "{n} is not registered"
  return d

open NumLeanAD in
/-- The reverse rules with the expected kind, head and the relations of the slots. -/
def revRules : List (Name × Name × RuleKind × Name × Array Name) :=
  let U := ``HasRevFDerivUpdate
  let R := ``HasRevFDeriv
  [(R, ``HasRevFDeriv.id_rule, .id, .anonymous, #[]),
   (R, ``HasRevFDeriv.const_rule, .const, .anonymous, #[]),
   (R, ``HasRevFDeriv.comp_rule, .comp, .anonymous, #[]),
   (R, ``HasRevFDeriv.let_rule, .letE, .anonymous, #[]),
   (R, ``HasRevFDeriv.proj_rule, .proj, .anonymous, #[]),
   (U, ``HasRevFDerivUpdate.id_rule, .id, .anonymous, #[]),
   (U, ``HasRevFDerivUpdate.const_rule, .const, .anonymous, #[]),
   (U, ``HasRevFDerivUpdate.comp_rule, .comp, .anonymous, #[]),
   (U, ``HasRevFDerivUpdate.let_rule, .letE, .anonymous, #[]),
   (U, ``HasRevFDerivUpdate.proj_rule, .proj, .anonymous, #[]),
   (R, ``HasRevFDerivUpdate.toHasRevFDeriv, .conv, .anonymous, #[U]),
   (U, ``HasRevFDeriv.toHasRevFDerivUpdate, .conv, .anonymous, #[R]),
   (R, ``Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule, .fn, ``Prod.mk, #[R, U]),
   (U, ``Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule, .fn, ``Prod.mk, #[U, U]),
   (R, ``Prod.fst.arg_self.HasRevFDeriv_simple_rule, .simple, ``Prod.fst, #[]),
   (U, ``Prod.fst.arg_self.HasRevFDerivUpdate_simple_rule, .simple, ``Prod.fst, #[]),
   (R, ``Prod.snd.arg_self.HasRevFDeriv_simple_rule, .simple, ``Prod.snd, #[]),
   (U, ``Prod.snd.arg_self.HasRevFDerivUpdate_simple_rule, .simple, ``Prod.snd, #[]),
   (R, ``HAdd.hAdd.arg_a0a1.HasRevFDeriv_rule, .fn, ``HAdd.hAdd, #[R, U]),
   (U, ``HAdd.hAdd.arg_a0a1.HasRevFDerivUpdate_rule, .fn, ``HAdd.hAdd, #[U, U]),
   (R, ``HSub.hSub.arg_a0a1.HasRevFDeriv_rule, .fn, ``HSub.hSub, #[R, U]),
   (U, ``HSub.hSub.arg_a0a1.HasRevFDerivUpdate_rule, .fn, ``HSub.hSub, #[U, U]),
   (R, ``Neg.neg.arg_a0.HasRevFDeriv_rule, .fn, ``Neg.neg, #[R]),
   (U, ``Neg.neg.arg_a0.HasRevFDerivUpdate_rule, .fn, ``Neg.neg, #[U]),
   (R, ``Neg.neg.arg_a0.HasRevFDeriv_simple_rule, .simple, ``Neg.neg, #[]),
   (U, ``Neg.neg.arg_a0.HasRevFDerivUpdate_simple_rule, .simple, ``Neg.neg, #[]),
   (R, ``HSMul.hSMul.arg_a0a1.HasRevFDeriv_rule, .fn, ``HSMul.hSMul, #[U, R]),
   (U, ``HSMul.hSMul.arg_a0a1.HasRevFDerivUpdate_rule, .fn, ``HSMul.hSMul, #[U, U]),
   (R, ``HMul.hMul.arg_a0a1.HasRevFDeriv_rule, .fn, ``HMul.hMul, #[U, R]),
   (U, ``HMul.hMul.arg_a0a1.HasRevFDerivUpdate_rule, .fn, ``HMul.hMul, #[U, U]),
   (R, ``HDiv.hDiv.arg_a0a1.HasRevFDeriv_rule, .fn, ``HDiv.hDiv, #[U, R]),
   (U, ``HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule, .fn, ``HDiv.hDiv, #[U, U]),
   (R, ``Real.exp.arg_x.HasRevFDeriv_simple_rule, .simple, ``Real.exp, #[]),
   (U, ``Real.exp.arg_x.HasRevFDerivUpdate_simple_rule, .simple, ``Real.exp, #[]),
   (R, ``Real.sin.arg_x.HasRevFDeriv_simple_rule, .simple, ``Real.sin, #[]),
   (U, ``Real.sin.arg_x.HasRevFDerivUpdate_simple_rule, .simple, ``Real.sin, #[]),
   (R, ``Real.cos.arg_x.HasRevFDeriv_simple_rule, .simple, ``Real.cos, #[]),
   (U, ``Real.cos.arg_x.HasRevFDerivUpdate_simple_rule, .simple, ``Real.cos, #[])]

-- Kinds, heads and slot relations, compiled with the registered relations as in `@[data_synth]`;
-- the forward rules above are compiled without them and agree.
#eval show MetaM Unit from do
  let decls := (dataSynthExt.getState (← getEnv)).decls
  for (rel, thm, kind, head, slotRels) in revRules do
    let r ← compileRule (← getRev rel) thm 1000 decls.find?
    unless r.kind == kind && r.head == head && r.slotRels == slotRels && r.relName == rel do
      throwError "{thm}: kind {repr r.kind}, head {r.head}, slots {r.slotRels}"
    if kind == .fn || kind == .simple then
      unless r.pattern.checkTypeMask?.isNone do throwError "{thm}: the pattern checks types"
      unless r.numSlots == slotRels.size do throwError "{thm}: {r.numSlots} slots"
  for (thm, kind, head, slotRels) in [(``HAdd.hAdd.arg_a0a1.HasFwdFDeriv_comp_rule, RuleKind.fn,
      ``HAdd.hAdd, #[``NumLeanAD.HasFwdFDeriv, ``NumLeanAD.HasFwdFDeriv]),
      (``Real.sin.arg_x.HasFwdFDeriv_simple_rule, .simple, ``Real.sin, #[])] do
    let r ← compileRule (← getFwd) thm 1000 decls.find?
    unless r.kind == kind && r.head == head && r.slotRels == slotRels do throwError "{thm}"
  -- the registered rules and the lookups of the engine
  unless !(← getRules ``NumLeanAD.HasRevFDerivUpdate ``HMul.hMul).isEmpty do
    throwError "no HMul rule"
  for k in [RuleKind.letE, .proj, .comp] do
    unless (← getLambdaRule? ``NumLeanAD.HasRevFDerivUpdate k).isSome do throwError "no {repr k}"
  let some c ← getConvRule? ``NumLeanAD.HasRevFDerivUpdate ``NumLeanAD.HasRevFDeriv
    | throwError "no conversion"
  unless c.thmName == ``NumLeanAD.HasRevFDerivUpdate.toHasRevFDeriv do throwError "{c.thmName}"
  unless (← getConvRule? ``NumLeanAD.HasRevFDeriv ``NumLeanAD.HasRevFDeriv).isNone
      && (← getConvRule? ``NumLeanAD.HasFwdFDeriv ``NumLeanAD.HasRevFDeriv).isNone do
    throwError "a conversion where there is none"

/-- A variable `a : Y` of an open body under `x : X` with `F`, `F'` and `h : HasRevFDerivUpdate ℝ F F'`
for `fun x => a`. -/
def withRevSlot (X Y : Expr) (k : Expr × Expr × Expr × Expr → MetaM α) : MetaM α := do
  let YY ← mkAppM ``Prod #[Y, ← mkArrow Y (← mkArrow X X)]
  withLocalDeclD `F (← mkArrow X Y) fun F => do
  withLocalDeclD `F' (← mkArrow X YY) fun F' => do
  withLocalDeclD `h (← mkAppM ``NumLeanAD.HasRevFDerivUpdate #[mkConst ``Real, F, F']) fun h => do
  withLocalDeclD `a Y fun a => k (a, F, F', h)

-- The sample match of the `HMul` rule: the key of `a₁ * a₂`, every variable assigned by the match.
#eval show MetaM Unit from do
  let thm := ``HMul.hMul.arg_a0a1.HasRevFDerivUpdate_rule
  let R := mkConst ``Real
  let upd ← getRev ``NumLeanAD.HasRevFDerivUpdate
  let r ← compileRule upd thm
  withRevSlot R R fun s₁ => withRevSlot R R fun s₂ => do
    let instArgs ← upd.instArgs
    let entries ← #[s₁, s₂].mapM fun (a, _, _, h) => do mkSlot instArgs a (← inferType h).appFn!.appFn!
    let key := mkKey (← Typed.infer (← mkAppM ``HMul.hMul #[s₁.1, s₂.1])) entries
    check key
    let res ← Sym.SymM.run do
      let key ← Sym.shareCommon key
      modifyThe Meta.State fun s => { s with cache := { s.cache with synthInstance := {} } }
      let some res ← r.pattern.match? key | throwError "{thm}: no match with{indentExpr key}"
      unless (← getThe Meta.State).cache.synthInstance.isEmpty do
        throwError "{thm}: the match synthesized an instance"
      unless (← getThe Sym.State).defEqI.isEmpty do
        throwError "{thm}: the match compared instances with `isDefEq`"
      return res
    unless res.unresolvedInsts.isEmpty && res.args.size == r.pattern.varTypes.size
        && res.args.all (!·.hasMVar) && res.us.all (!·.hasMVar) do
      throwError "{thm}: the match left something open: {res.args} {res.us}"
    let args ← r.args.mapM fun
      | .var k => pure res.args[k]!
      | .slotFn i => pure (#[s₁, s₂][i]!).2.1
      | .slotOut i => pure (#[s₁, s₂][i]!).2.2.1
      | .slotProof i => pure (#[s₁, s₂][i]!).2.2.2
      | .side => throwError "{thm}: side condition"
      | .split .. => throwError "{thm}: split"
    check (mkAppN (mkConst thm (res.us.take r.levelParams.length)) args)

/-! ## Higher-order premises (Phase 5): premises under binders, `pi`, local hypotheses -/

open NumLeanAD in
/-- The pi, sum and fold rules of the three relations: the relation, the theorem, the kind, the
head, the binders of the slots and whether each is packed. The fold rules' slots are in the order
of the body `Fin.foldl n (f x) (init x)`: the packed `f` (one binder) first, then `init`. -/
def higherOrderRules : List (Name × Name × RuleKind × Name × Array Nat × Array Bool) :=
  [(``HasFwdFDeriv, ``HasFwdFDeriv.pi_rule, .pi, .anonymous, #[], #[]),
   (``HasFwdFDeriv, ``Finset.sum.arg_f.HasFwdFDeriv_rule, .fn, ``Finset.sum, #[1], #[false]),
   (``HasFwdFDeriv, ``Fin.foldl.arg_initf.HasFwdFDeriv_rule, .fn, ``Fin.foldl, #[1, 0],
    #[true, false]),
   (``HasRevFDeriv, ``HasRevFDeriv.pi_rule, .pi, .anonymous, #[], #[]),
   (``HasRevFDerivUpdate, ``HasRevFDerivUpdate.pi_rule, .pi, .anonymous, #[], #[]),
   (``HasRevFDeriv, ``Finset.sum.arg_f.HasRevFDeriv_rule, .fn, ``Finset.sum, #[1], #[false]),
   (``HasRevFDerivUpdate, ``Finset.sum.arg_f.HasRevFDerivUpdate_rule, .fn, ``Finset.sum, #[1],
    #[false]),
   (``HasRevFDeriv, ``Fin.foldl.arg_initf.HasRevFDeriv_rule, .fn, ``Fin.foldl, #[1, 0],
    #[true, false]),
   (``HasRevFDerivUpdate, ``Fin.foldl.arg_initf.HasRevFDerivUpdate_rule, .fn, ``Fin.foldl, #[1, 0],
    #[true, false])]

#eval show MetaM Unit from do
  let decls := (dataSynthExt.getState (← getEnv)).decls
  for (rel, thm, kind, head, binders, packed) in higherOrderRules do
    let r ← compileRule (← getRev rel) thm 1000 decls.find?
    unless r.kind == kind && r.head == head && r.relName == rel && r.slotBinders == binders
        && r.slotPacked == packed do
      throwError "{thm}: kind {repr r.kind}, head {r.head}, binders {r.slotBinders}, \
        packed {r.slotPacked}"
    unless r.thm == .const thm (r.levelParams.map .param)
        && r.type == (← getConstInfo thm).type do
      throwError "{thm}: thm or type"
    if kind == .fn then
      unless r.numSlots == binders.size && r.pattern.checkTypeMask?.isNone do
        throwError "{thm}: {r.numSlots}"
  -- the registered `fn` rules are found by their head, the `pi` rules as lambda rules
  unless (← getRules ``NumLeanAD.HasRevFDerivUpdate ``Finset.sum).size == 1 do
    throwError "no Finset.sum rule"
  for rel in [``NumLeanAD.HasFwdFDeriv, ``NumLeanAD.HasRevFDeriv, ``NumLeanAD.HasRevFDerivUpdate] do
    let some r ← getLambdaRule? rel .pi | throwError "{rel}: no pi rule"
    unless r.relName == rel do throwError "{rel}: {r.relName}"

-- Local hypotheses: a bare function `f` is `fun x => f x` with the head `f`, a hypothesis under a
-- binder is a `simple` rule with the binder as a variable.
open Elab Term in
#eval show TermElabM Unit from do
  let el (stx : TSyntax `term) : TermElabM Expr := do
    let e ← elabTerm stx none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  withLocalDeclD `f (← el (← `(ℝ → ℝ))) fun f => do
  withLocalDeclD `f' (← el (← `(ℝ → ℝ → ℝ × ℝ))) fun _ => do
  withLocalDeclD `g (← el (← `(ℝ → Fin 3 → ℝ))) fun g => do
  withLocalDeclD `g' (← el (← `(Fin 3 → ℝ → ℝ × (ℝ → ℝ → ℝ)))) fun _ => do
    let hfTy ← el (← `(NumLeanAD.HasFwdFDeriv ℝ $(mkIdent `f) $(mkIdent `f')))
    withLocalDeclD `hf hfTy fun hf => do
      let r ← compileHypothesis (← getFwd) hf hfTy
      unless r.kind == .simple && r.head == f.fvarId!.name && r.thmName == hf.fvarId!.name
          && r.levelParams.isEmpty && r.thm == hf && r.type == hfTy && r.numVars == 0
          && r.numSlots == 0 do
        throwError "hf: {repr r.kind}, {r.head}, {r.numVars}"
    let hgTy ← el (← `(∀ i : Fin 3, NumLeanAD.HasRevFDerivUpdate ℝ (fun x => $(mkIdent `g) x i) ($(mkIdent `g') i)))
    withLocalDeclD `hg hgTy fun hg => do
      let r ← compileHypothesis (← getRev ``NumLeanAD.HasRevFDerivUpdate) hg hgTy
      unless r.kind == .simple && r.head == g.fvarId!.name && r.numVars == 1
          && r.args == #[.var 0] && r.numSlots == 0 do
        throwError "hg: {repr r.kind}, {r.head}, {r.numVars}, {repr r.args}"
      -- a global rule is unaffected by the hypotheses of the context
      let t ← compileRule (← getRev ``NumLeanAD.HasRevFDerivUpdate)
        ``HMul.hMul.arg_a0a1.HasRevFDerivUpdate_rule
      unless t.kind == .fn && t.head == ``HMul.hMul do throwError "global rule"

-- The sample match of the sum rule: the key of `Finset.sum Finset.univ y` with the slot `y`,
-- every variable assigned by the match alone, the slot variable assigned `y`.
#eval show MetaM Unit from do
  let thm := ``Finset.sum.arg_f.HasFwdFDeriv_rule
  let fwd ← getFwd
  let r ← compileRule fwd thm
  let R := mkConst ``Real
  let fin3 ← mkAppM ``Fin #[mkNatLit 3]
  withSlot R R fun (_, _, _, h) => do
  withLocalDeclD `y (← mkArrow fin3 R) fun y => do
    let entry ← mkSlot (← fwd.instArgs) y (← inferType h).appFn!.appFn!
    let body ← mkAppM ``Finset.sum #[← mkAppOptM ``Finset.univ #[fin3, none], y]
    let key := mkKey (← Typed.infer body) #[entry]
    check key
    let res ← Sym.SymM.run do
      let key ← Sym.shareCommon key
      modifyThe Meta.State fun s => { s with cache := { s.cache with synthInstance := {} } }
      let some res ← r.pattern.match? key | throwError "{thm}: no match with{indentExpr key}"
      unless (← getThe Meta.State).cache.synthInstance.isEmpty do
        throwError "{thm}: the match synthesized an instance"
      unless (← getThe Sym.State).defEqI.isEmpty do
        throwError "{thm}: the match compared instances with `isDefEq`"
      return res
    unless res.unresolvedInsts.isEmpty && res.args.size == r.pattern.varTypes.size
        && res.args.all (!·.hasMVar) && res.us.all (!·.hasMVar) do
      throwError "{thm}: the match left something open: {res.args} {res.us}"
    unless res.args[r.numVars]? == some y do throwError "{thm}: slot {res.args[r.numVars]?}"
    unless res.args.contains (mkNatLit 3) do throwError "{thm}: n is not assigned: {res.args}"

-- The sample match of the fold rule: the key of `Fin.foldl 3 g a` with the packed slot
-- `g : ℝ → Fin 3 → ℝ` (its entry's prefix at the domain `ℝ × ℝ`) and the slot `a : ℝ`, every
-- variable assigned by the match alone, no instance synthesized or compared.
#eval show MetaM Unit from do
  let thm := ``Fin.foldl.arg_initf.HasFwdFDeriv_rule
  let fwd ← getFwd
  let r ← compileRule fwd thm
  let R := mkConst ``Real
  let RR ← mkAppM ``Prod #[R, R]
  let fin3 ← mkAppM ``Fin #[mkNatLit 3]
  withSlot RR R fun (_, _, _, hg) => do
  withSlot R R fun (a, _, _, ha) => do
  withLocalDeclD `g (← mkArrow R (← mkArrow fin3 R)) fun g => do
    let instArgs ← fwd.instArgs
    let eg ← mkSlot instArgs g (← inferType hg).appFn!.appFn!
    let ea ← mkSlot instArgs a (← inferType ha).appFn!.appFn!
    let body ← mkAppM ``Fin.foldl #[mkNatLit 3, g, a]
    let key := mkKey (← Typed.infer body) #[eg, ea]
    check key
    let res ← Sym.SymM.run do
      let key ← Sym.shareCommon key
      modifyThe Meta.State fun s => { s with cache := { s.cache with synthInstance := {} } }
      let some res ← r.pattern.match? key | throwError "{thm}: no match with{indentExpr key}"
      unless (← getThe Meta.State).cache.synthInstance.isEmpty do
        throwError "{thm}: the match synthesized an instance"
      unless (← getThe Sym.State).defEqI.isEmpty do
        throwError "{thm}: the match compared instances with `isDefEq`"
      return res
    unless res.unresolvedInsts.isEmpty && res.args.size == r.pattern.varTypes.size
        && res.args.all (!·.hasMVar) && res.us.all (!·.hasMVar) do
      throwError "{thm}: the match left something open: {res.args} {res.us}"
    unless res.args[r.numVars]? == some g && res.args[r.numVars + 1]? == some a do
      throwError "{thm}: slots {res.args.extract r.numVars}"
    unless res.args.contains (mkNatLit 3) do throwError "{thm}: n is not assigned: {res.args}"

open NumLeanAD in
section
variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]

noncomputable example (f : X → Y) : X → X → Y × Y := fwdFDeriv K f
example (f : X → Y) {f'} (hf : HasFwdFDeriv K f f') : fwdFDeriv K f = f' :=
  fwdFDeriv_from_hasFwdFDeriv hf

noncomputable example [AdjointSpace K X] [AdjointSpace K Y] (f : X → Y) : X → Y × (Y → X) :=
  revFDeriv K f
end

/-- error: data_synth: notARule is neither a relation (its type does not end in a sort) nor a theorem whose conclusion is a registered relation -/
#guard_msgs in
@[data_synth] theorem notARule : (1 : Nat) = 1 := rfl

/-- error: data_synth: Bad₁ needs the function argument: `@[data_synth out f' in f]` -/
#guard_msgs in
@[data_synth out y] structure Bad₁ (x y : Nat) : Prop where

/-- error: data_synth: Bad₂ needs exactly one output argument: `@[data_synth out f' in f]` -/
#guard_msgs in
@[data_synth out x y in x] structure Bad₂ (x y : Nat) : Prop where

end
