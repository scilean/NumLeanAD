module

import NumLeanAD
meta import NumLeanAD.Tactic.DataSynth.Rule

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
    ``HDiv.hDiv.arg_a0a1.HasFwdFDeriv_comp_rule]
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
    check (mkAppN (mkConst thm (res.us.take r.levelParams.length)) args)

/-! ## Higher-order premises (Phase 5): shapes the compiler does not know are kind `other` -/

open NumLeanAD in
/-- The pi, sum and fold rules of the three relations, with the relation of the conclusion. -/
def higherOrderRules : List (Name × Name) :=
  [(``HasFwdFDeriv, ``HasFwdFDeriv.pi_rule),
   (``HasFwdFDeriv, ``Finset.sum.arg_f.HasFwdFDeriv_rule),
   (``HasFwdFDeriv, ``Fin.foldl.arg_initf.HasFwdFDeriv_rule),
   (``HasRevFDeriv, ``HasRevFDeriv.pi_rule),
   (``HasRevFDerivUpdate, ``HasRevFDerivUpdate.pi_rule),
   (``HasRevFDeriv, ``Finset.sum.arg_f.HasRevFDeriv_rule),
   (``HasRevFDerivUpdate, ``Finset.sum.arg_f.HasRevFDerivUpdate_rule),
   (``HasRevFDeriv, ``Fin.foldl.arg_initf.HasRevFDeriv_rule),
   (``HasRevFDerivUpdate, ``Fin.foldl.arg_initf.HasRevFDerivUpdate_rule)]

#eval show MetaM Unit from do
  let decls := (dataSynthExt.getState (← getEnv)).decls
  for (rel, thm) in higherOrderRules do
    let r ← compileRule (← getRev rel) thm 1000 decls.find?
    unless r.kind == .other && r.relName == rel do
      throwError "{thm}: kind {repr r.kind}, relation {r.relName}"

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
