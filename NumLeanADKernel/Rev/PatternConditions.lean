/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Rev.PatternDeriv
public meta import NumLeanADKernel.Rev.PatternDeriv

/-!
# The conditions of a local function as premises

A local function with an operation that has no derivative everywhere (a division by a value that is
differentiated, `sqrt`, `log`, `abs`, `min`, `max`, a comparison) does not pass the check of the program
(`PatternKernel.smoothCheck`): its derivative is correct where `PatternKernel.SmoothAt` holds. This file reads
that proposition off the program as a list of **conditions on scalars**, so that the rule of the launch can take
them as premises, as the rule of a division of the engine takes `∀ x, g x ≠ 0`:

```lean
-- log (1 + exp x[i]) / (x[i] * x[i] + eps)
∀ v : R, 1 + ROps.exp v ≠ 0
∀ v : R, v * v + eps ≠ 0
```

`smoothConditions P` takes a proposition `P` of smoothness (`∀ i od V, K.SmoothAt rules acts (K.bctx …) V` for a
closed kernel `K`) and returns the conditions `C₁, …, Cₖ` and a proof of `C₁ → … → Cₖ → P`:

* the proposition is unfolded along the program (`Stmt.Smooth`, `Expr.Smooth` at a program evaluated to its
  constructors, `absNF`); a conjunction is split, a binder is introduced, `True` is proved;
* a hypothesis `b = true` that the program decides (the operand is active, the operation asks) is evaluated: when
  `false` the conjunct holds, when `true` the hypothesis is dropped;
* the arguments of a call and the components of a small tensor are taken one by one (`Fin.cases`), and the
  proposition `ok` of the rule of a primitive holds when the rule is total (`PrimRule.total_ok`: `tanh`, `fma`);
* what is left is the condition of one operation (`RUn.SmoothAt`, `RBin.SmoothAt`, `Cmp.SmoothAt`: `a ≠ 0`,
  `a ≠ b`), with the value of its operand as the evaluation of an expression. The evaluation is unfolded to
  the operations of the scalar, a parameter is looked up, and **every read is generalised**: a slot value or an
  entry of a buffer becomes a variable `v` of the condition. The condition is asked at every value of the reads,
  which is the convention of the engine (the side condition of its division rule is over the whole domain);
  it keeps the parameters of the launch, so a hypothesis on them (`0 < eps`) proves it.

The proof is a term that the kernel checks; a part of the proposition that is not recognised stays as it is, as
one of the conditions. Equal conditions are one premise.
-/

public meta section

namespace NumLeanADKernel.SmoothConditions

open Lean Meta

/-- The inductive types of the kernel language whose constructors `absNF` looks into. -/
def irTypes : List Name :=
  [``NumLean.KernelLang.Expr, ``NumLean.KernelLang.Stmt, ``NumLean.KernelLang.Body, ``NumLean.KernelLang.Var]

/-- **A term of the kernel language evaluated to its constructors**: the head is evaluated, and the arguments
that are again programs or variables are; an integer argument becomes a literal. Other arguments stay (an
operation, a primitive, a function of a staged index). The result is equal to the term by definition. -/
partial def absNF (e : Expr) : MetaM Expr := do
  let e ← whnfD e
  let .const c _ := e.getAppFn | return e
  let some (.ctorInfo ci) := (← getEnv).find? c | return e
  unless irTypes.contains ci.induct do return e
  let args ← e.getAppArgs.mapM fun a => do
    let t ← whnfR (← inferType a)
    if t.isConstOf ``Int then
      match (← whnfD a) with
      | .app (.const ``Int.ofNat _) n =>
        match (← whnfD n).rawNatLit? with
        | some v => return toExpr (v : Int)
        | none => return a
      | _ => return a
    else if let .const n _ := t.getAppFn then
      if irTypes.contains n then absNF a else return a
    else return a
  return mkAppN e.getAppFn args

/-- The propositions of smoothness of a program: unfolded at a program evaluated to its constructors. -/
def progHeads : List Name :=
  [``NumLean.KernelLang.Stmt.Smooth, ``NumLean.KernelLang.Expr.Smooth, ``NumLean.KernelLang.PatternKernel.SmoothAt]

/-- The conditions of one operation. -/
def opHeads : List Name :=
  [``NumLean.KernelLang.RUn.SmoothAt, ``NumLean.KernelLang.RBin.SmoothAt, ``NumLean.KernelLang.Cmp.SmoothAt]

/-- The definitions unfolded in the value of an operand: the evaluation of an expression and of its operations,
of the statements before it (the value of a variable that a fold assigns) and the substitutions that `absNF`
leaves under a staged index. -/
def evalDecls : List Name :=
  [``NumLean.KernelLang.Expr.eval, ``NumLean.KernelLang.RBin.eval, ``NumLean.KernelLang.RUn.eval,
   ``NumLean.KernelLang.Stmt.eval, ``NumLean.KernelLang.Env.set,
   ``NumLean.KernelLang.Expr.subst, ``NumLean.KernelLang.Expr.substWith, ``NumLean.KernelLang.Subst.under,
   ``NumLean.KernelLang.Expr.rename, ``NumLean.KernelLang.Subst.id, ``NumLean.KernelLang.litSciVal,
   ``NumLean.KernelLang.intToReal]

/-- The reads: a component of a small tensor (a slot value), an entry of a buffer. -/
def readHeads : List Name := [``NumLean.KernelLang.vcomp, ``NumLean.KernelLang.BufView.read]

/-- A `match` (or the auxiliary definitions it is compiled to) at the head of `t`, reduced: its discriminants are
evaluated. -/
partial def reduceMatch (t : Expr) (fuel : Nat := 16) : MetaM Expr := do
  let t ← whnfCore t
  match fuel, t.getAppFn with
  | fuel + 1, .const n _ =>
    if (← isMatcher n) || n.isInternal || isCasesOnRecursor (← getEnv) n then
      match ← withDefault (unfoldDefinition? t) with
      | some t' => reduceMatch t' fuel
      | none => return t
    else return t
  | _, _ => return t

/-- The numeral that a term of `Nat` evaluates to. -/
partial def natLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnfD e
  if let some n := e.rawNatLit? then return some n
  if e.isConstOf ``Nat.zero then return some 0
  if e.isAppOfArity ``Nat.succ 1 then return (← natLit? e.appArg!).map (· + 1)
  return none

/-- One conjunct of the proposition that is not decided: its goal, and the hypotheses of its context that the
program decided. -/
structure Atom where
  goal : MVarId
  drop : Array FVarId

/-- **The proposition of the goal split into the conditions of its operations** (the module docstring): the
goal is proved from the goals that are returned. -/
partial def split (g : MVarId) (drop : Array FVarId := #[]) : MetaM (Array Atom) := g.withContext do
  let t ← reduceMatch (← instantiateMVars (← g.getType))
  if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return #[]
  if let some (a, b) := t.and? then
    let ga ← mkFreshExprSyntheticOpaqueMVar a
    let gb ← mkFreshExprSyntheticOpaqueMVar b
    g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
    return (← split ga.mvarId! drop) ++ (← split gb.mvarId! drop)
  if t.isForall then
    let g ← g.replaceTargetDefEq t
    if t.isArrow then
      if let some (ty, lhs, rhs) := t.bindingDomain!.eq? then
        if ty.isConstOf ``Bool && rhs.isConstOf ``Bool.true then
          let v ← whnfD lhs
          if v.isConstOf ``Bool.false then
            -- `false = true → q`
            let pr ← withLocalDeclD `h t.bindingDomain! fun h => do
              mkLambdaFVars #[h] (← mkAppOptM ``absurd
                #[none, t.bindingBody!, h, ← mkDecideProof (mkNot t.bindingDomain!)])
            g.assign pr
            return #[]
          if v.isConstOf ``Bool.true then
            let (h, g') ← g.intro1P
            return ← split g' (drop.push h)
    -- the arguments of a call, the components of a small tensor: one conjunct per index
    let dom ← whnfR t.bindingDomain!
    if dom.isAppOfArity ``Fin 1 then
      if let some k ← natLit? dom.appArg! then
        if k ≤ 16 then
          match k with
          | 0 =>
            let pr ← withLocalDeclD t.bindingName! t.bindingDomain! fun i => do
              mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[t.bindingBody!.instantiate1 i, i])
            g.assign pr
            return #[]
          | m + 1 =>
            -- `Fin.cases`: the index `0`, and the indices `i.succ`
            let fin := mkApp (mkConst ``Fin) (toExpr (m + 1))
            let motive := Expr.lam t.bindingName! fin t.bindingBody! .default
            let zero ← mkAppOptM ``OfNat.ofNat #[fin, mkRawNatLit 0, none]
            let ts ← withLocalDeclD t.bindingName! (mkApp (mkConst ``Fin) (toExpr m)) fun i => do
              mkForallFVars #[i] (t.bindingBody!.instantiate1 (← mkAppM ``Fin.succ #[i]))
            let g0 ← mkFreshExprSyntheticOpaqueMVar (t.bindingBody!.instantiate1 zero)
            let gs ← mkFreshExprSyntheticOpaqueMVar ts
            g.assign (← mkAppOptM ``Fin.cases #[toExpr m, motive, g0, gs])
            return (← split g0.mvarId! drop) ++ (← split gs.mvarId! drop)
    let (_, g') ← g.intro1P
    return ← split g' drop
  if let .const n _ := t.getAppFn then
    if progHeads.contains n || opHeads.contains n then
      -- the program of the proposition as its constructors
      let args ← t.getAppArgs.mapM fun a => do
        let ty ← whnfR (← inferType a)
        if let .const c _ := ty.getAppFn then
          if irTypes.contains c then return ← absNF a
        return a
      if let some t' ← withDefault (unfoldDefinition? (mkAppN t.getAppFn args)) then
        return ← split (← g.replaceTargetDefEq t') drop
    -- the proposition `ok` of the rule of a primitive that has a derivative at all arguments (`PrimRule.total`)
    if t.isAppOfArity ``NumLean.KernelLang.PrimRule.ok 9 then
      let a := t.getAppArgs
      let tot := mkApp4 (mkConst ``NumLean.KernelLang.PrimRule.total) a[0]! a[5]! a[6]! a[7]!
      if (← whnfD tot).isConstOf ``Bool.true then
        let h ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq tot (mkConst ``Bool.true))
        g.assign (← mkAppOptM ``NumLean.KernelLang.PrimRule.total_ok
          #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, h, a[8]!])
        return #[]
    if n == ``NumLean.KernelLang.PrimRule.ok || (← isMatcher n) then
      let t' ← whnfD t
      if t'.isConstOf ``True then
        g.assign (← mkExpectedTypeHint (mkConst ``True.intro) t)
        return #[]
  return #[{ goal := ← g.replaceTargetDefEq t, drop }]

/-- The value of `Env.get v ρ` at a variable that is a numeral and an environment that is a tuple. -/
partial def envGet (e : Expr) : MetaM Expr := do
  unless e.isAppOf ``NumLean.KernelLang.Env.get && e.getAppNumArgs == 7 do return e
  let rec go (v ρ : Expr) : MetaM (Option Expr) := do
    let v ← whnfD v
    let ρ ← whnfR ρ
    let (``Prod.mk, #[_, _, a, b]) := ρ.getAppFnArgs | return none
    if v.isAppOf ``NumLean.KernelLang.Var.here then return some a
    if v.isAppOf ``NumLean.KernelLang.Var.there then return ← go v.appArg! b
    return none
  return (← go e.appFn!.appArg! e.appArg!).getD e

/-- The value of a literal `litNatVal n`: `0`, `1`, or the cast of the numeral. -/
def litNat (e : Expr) : MetaM Expr := do
  unless e.isAppOf ``NumLean.KernelLang.litNatVal && e.getAppNumArgs == 3 do return e
  let some e' ← withDefault (unfoldDefinition? e) | return e
  let e' ← reduceMatch e'
  if e'.isAppOf ``Nat.cast then
    if let some n := (← whnfD e'.appArg!).rawNatLit? then return mkApp e'.appFn! (toExpr n)
  return e'

/-- The reads of a term that are not inside another: the terms to generalise. -/
partial def reads (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.hasLooseBVars then
    match e with
    | .app f a => reads a (reads f acc)
    | .lam _ d b _ | .forallE _ d b _ => reads b (reads d acc)
    | .letE _ t v b _ => reads b (reads v (reads t acc))
    | .mdata _ b | .proj _ _ b => reads b acc
    | _ => acc
  else
    match e.getAppFn with
    | .const n _ =>
      if readHeads.contains n then (if acc.contains e then acc else acc.push e)
      else e.getAppArgs.foldl (fun acc a => reads a acc) acc
    | _ =>
      match e with
      | .app f a => reads a (reads f acc)
      | .lam _ d b _ | .forallE _ d b _ => reads b (reads d acc)
      | .letE _ t v b _ => reads b (reads v (reads t acc))
      | .mdata _ b | .proj _ _ b => reads b acc
      | _ => acc

/-- **The condition of one operation in the operations of the scalar**: the evaluation unfolded, the parameters
looked up, the reads generalised. `none` when it is proved on the way. -/
def clean (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let mut thms : SimpTheorems := {}
  for d in evalDecls do thms ← thms.addDeclToUnfold d
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simpTarget g ctx
  let some g := r | return none
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let t' ← Meta.transform t (post := fun e => return .done (← litNat (← envGet e)))
    let g ← g.replaceTargetDefEq t'
    let rs := reads t'
    if rs.isEmpty then return some g
    let (_, g) ← g.generalize (rs.map fun r => { expr := r, xName? := some `v })
    return some g

/-- **The conditions of a proposition of smoothness and the proof of the proposition from them**: the types
`C₁, …, Cₖ` and a term of the type `C₁ → … → Cₖ → P`. -/
def smoothConditions (P : Expr) : MetaM (Array Expr × Expr) := do
  let outer ← getLCtx
  let root ← mkFreshExprSyntheticOpaqueMVar P
  let atoms ← withDefault (split root.mvarId!)
  -- the condition of every atom over the variables of its context that it mentions, and the hypotheses that
  -- the program did not decide
  let mut conds : Array Expr := #[]
  let mut uses : Array (MVarId × Nat × Array Expr) := #[]
  for a in atoms do
    let some g ← clean a.goal | continue
    let (ty, xs) ← g.withContext do
      let target ← instantiateMVars (← g.getType)
      let mut ty := target
      let mut xs : Array Expr := #[]
      for d in (← getLCtx).decls.toArray.reverse.filterMap id do
        if outer.contains d.fvarId || d.isImplementationDetail || a.drop.contains d.fvarId then continue
        let x := d.toExpr
        if ty.containsFVar d.fvarId || (← isProp d.type) then
          ty ← mkForallFVars #[x] ty
          xs := xs.push x
      -- the type of a scalar as the scalar (`Ty.denote R .real` is `R`)
      let ty' ← Meta.transform ty (post := fun e => do
        if e.isAppOf ``NumLean.KernelLang.Ty.denote && e.getAppNumArgs == 4 then
          if (← whnfD e.appArg!).isConstOf ``NumLean.KernelLang.Ty.real then return .done (e.getArg! 0)
        return .continue)
      return (ty', xs.reverse)
    let k ← match conds.idxOf? ty with
      | some k => pure k
      | none =>
        conds := conds.push ty
        pure (conds.size - 1)
    uses := uses.push (g, k, xs)
  let decls := conds.mapIdx fun k ty => (Name.mkSimple s!"hsmooth{k + 1}", ty)
  let proof ← withLocalDeclsDND decls fun hs => do
    for (g, k, xs) in uses do
      g.assign (mkAppN hs[k]! xs)
    mkLambdaFVars hs (← instantiateMVars root)
  if proof.hasMVar then throwError "the conditions of smoothness: a part of the proposition was not proved"
  return (conds, proof)

end NumLeanADKernel.SmoothConditions
