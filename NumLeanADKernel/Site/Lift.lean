/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanAD
import NumLeanADKernel.Site.Launch
import NumLeanADKernel.Fwd.Command

/-!
# Kernel sites as primitives of the engine

A site `Tensor.ofFnK f c` in a function that the engine differentiates becomes a **primitive** with rules of its
own, as `autodiff foo in x` makes a function of the user one. The derivative of the primitive is a launch of the
derivative of the kernel of the site, `c.kernel`: the body of `f` is not differentiated.

The preprocessor `kernelSites` (`@[data_synth_preprocess]`, so every entry of the engine runs it: the tactic, the
simprocs, `autodiff`, the notation) rewrites each site of the function of a goal:

1. **The launch.** The site is `(L … p₀ … b₀ …).reindex rfl` (`Tensor.Lemmas.ofFnK_eq_launch`), where `L` is a new
   definition, one launch `Kernel.run` of the closed program `c.kernel.toKernel`, with one argument per
   parameter of the kernel (`p₀`, `p₁`, …: the captured scalars and numbers) and per buffer (`b₀`, `b₁`, …: the
   captured tensors). It is named after the compiled launch of the site, `foo.jitOfFn_1.launch`.
2. **The active inputs.** An argument is active when its term at the site depends on the variable of the goal
   (it mentions a variable bound inside the function). The other arguments are constants of the rule.
3. **The rules.** `kernel_rev L in <the active arguments>` (`Fwd/Command.lean`), once per launch and choice of
   active arguments: `L.arg_….fwdDeriv`, one launch of the derivative program that returns the value and the
   tangent, with its `HasFwdFDeriv` rule; and, when the program reads its active tensors at the index of the work
   item only, `L.arg_….revDeriv` with its `HasRevFDeriv` and `HasRevFDerivUpdate` rules. When the reverse rules
   are refused, `kernel_fwd` alone.

A site that this does not cover is rewritten to its specification `Tensor.ofFn f` (`Tensor.Lemmas.ofFnK_eq`),
which the engine differentiates with the rules of `Tensor.ofFn`, a loop on the host: elements that are small
tensors, a kernel that is not a closed term, an active input that is not a real scalar or a tensor of reals, a
goal of a relation other than `HasFwdFDeriv`, `HasRevFDeriv` and `HasRevFDerivUpdate`, a reverse goal on a kernel
that reads an active tensor away from the index of its work item, a program that fails the smoothness check.
`set_option trace.NumLeanAD.kernelSite true` says what was done with each site and why;
`set_option autodiff.kernelSites false` sends every site to its specification.
-/

namespace NumLeanADKernel.Site

open Lean Meta Elab Term
open NumLean NumLean.KernelLang NumLean.KernelLang.FwdCommand

initialize registerTraceClass `NumLeanAD.kernelSite

register_option autodiff.kernelSites : Bool := {
  defValue := true
  descr := "differentiate a `Tensor.ofFnK` site as a launch of the derivative of its kernel; when off, as the \
    `Tensor.ofFn` of its body" }

/-- What a goal asks of a site: the forward rule, the reverse rules, or the specification. -/
inductive Mode where
  | fwd | rev | spec
  deriving BEq, Repr

/-- The mode of the relation of a goal. -/
def modeOf (pre : Expr) : Mode :=
  match pre.getAppFn.constName? with
  | some ``NumLeanAD.HasFwdFDeriv => .fwd
  | some ``NumLeanAD.HasRevFDeriv | some ``NumLeanAD.HasRevFDerivUpdate => .rev
  | _ => .spec

/-- The launches (with their active arguments) whose rules were refused in this module, so that a refusal is
found once: `fwd` no rule at all, `rev` no reverse rule. -/
structure Refused where
  fwd : NameSet := {}
  rev : NameSet := {}
  deriving Inhabited

initialize refusedExt : EnvExtension Refused ← registerEnvExtension (pure {}) (asyncMode := .local)

/-- A site `Tensor.ofFnK f c` of scalars whose certificate is a literal: its kernel, the tuples of its parameters
and buffers with their entries, and the compiled launch. -/
structure KSite where
  e : Expr
  f : Expr
  c : Expr
  K : Expr
  params : Expr
  ins : Expr
  result : Expr
  pEntries : Array Expr
  pTys : Array Expr
  bEntries : Array Expr

/-- The site that `e` is, if it is one this file lifts. -/
def KSite.parse? (e : Expr) : MetaM (Option KSite) := do
  unless e.isAppOfArity ``NumLean.Tensor.ofFnK 24 do return none
  let args := e.getAppArgs
  -- elements that are scalars (`X = R`)
  unless args[14]! == args[0]! do return none
  let f := args[22]!
  let c := args[23]!
  let cw ← whnfR c
  unless cw.isAppOf ``NumLean.KernelLang.OfFnKernel.mk && cw.getAppNumArgs ≥ 6 do return none
  let cargs := cw.getAppArgs
  let n := cargs.size
  let K := cargs[n - 6]!
  let params := cargs[n - 5]!
  let ins := cargs[n - 4]!
  let result := cargs[n - 2]!
  if K.hasFVar || K.hasMVar || K.hasLevelParam then return none
  let sig ← mkAppM ``NumLean.KernelLang.ElemKernel.sig #[K]
  let pEntries ← tupleEntries params
  let pTys ← listEntries (← mkAppM ``NumLean.KernelLang.Sig.params #[sig])
  let bEntries ← tupleEntries ins
  let bTys ← listEntries (← mkAppM ``NumLean.KernelLang.Sig.bufs #[sig])
  unless pEntries.size == pTys.size && bEntries.size == bTys.size do return none
  return some { e, f, c, K, params, ins, result, pEntries, pTys, bEntries }

/-- A right-nested tuple with its entries replaced, by position. -/
partial def rebuildTuple (e : Expr) (new : Array Expr) (i : Nat := 0) : Expr :=
  match e.getAppFnArgs with
  | (``Prod.mk, #[α, β, _, b]) => mkApp4 e.getAppFn α β new[i]! (rebuildTuple b new (i + 1))
  | _ => e

/-- The tensor `t` of a buffer entry `AnyBuf.ofTensor t`. -/
def bufTensor? (e : Expr) : Option Expr :=
  if e.isAppOf ``NumLean.KernelLang.AnyBuf.ofTensor && e.getAppNumArgs ≥ 1 then some e.appArg! else none

/-- The name of the launch of a site: after its compiled launch (`foo.jitOfFn_1.launch`), else a fresh one. -/
def launchName (s : KSite) : MetaM Name := do
  match s.result.getAppFn with
  | .const n _ => return n ++ `launch
  | _ => return (← mkAuxDeclName `_kernelSite) ++ `launch

/-- The rules of the launch `launch` in the arguments `names`, generated if they are not there: whether the goal
of `mode` has its rule. -/
def ensureRules (launch : Name) (names : Array Name) (mode : Mode) : MetaM Bool := do
  let suffix := Name.mkSimple (names.foldl (fun s a => s ++ a.toString) "arg_")
  let key := launch ++ suffix
  let fwdRule := key ++ `HasFwdFDeriv_rule
  let revRule := key ++ `HasRevFDeriv_rule
  let gen (rev : Bool) : MetaM Bool := do
    let s ← saveState
    try
      -- the engine may run inside `simp`, whose configuration is not the one a command is elaborated in
      withLCtx {} {} <| withConfig (fun _ => {}) <| withDefault <|
        (elabKernelFwd launch names (rev := rev) (tag := suffix)).run'
      return true
    catch ex =>
      s.restore
      trace[NumLeanAD.kernelSite] "{launch} in {names}: {if rev then "kernel_rev" else "kernel_fwd"} refused\
        {indentD ex.toMessageData}"
      return false
  -- the reverse rules come with the forward one, so they are tried first; the forward rule alone is what is left
  -- for a site whose reads are not at the work item's own index
  unless (← getEnv).contains fwdRule || (refusedExt.getState (← getEnv)).fwd.contains key do
    unless ← gen true do
      modifyEnv (refusedExt.modifyState · fun r => { r with rev := r.rev.insert key })
      unless ← gen false do
        modifyEnv (refusedExt.modifyState · fun r => { r with fwd := r.fwd.insert key })
  match mode with
  | .fwd => return (← getEnv).contains fwdRule
  | .rev => return (← getEnv).contains revRule
  | .spec => return false

/-- The site as its specification: `Tensor.ofFn f`, by `Tensor.Lemmas.ofFnK_eq`. -/
def specOf (e : Expr) : MetaM (Expr × Expr) := do
  let args := e.getAppArgs
  let h ← mkAppM ``NumLean.Tensor.Lemmas.ofFnK_eq #[args[22]!, args[23]!]
  let some (_, _, rhs) := (← inferType h).eq? | throwError "kernel site: `ofFnK_eq` is not an equation"
  return (rhs, h)

/-- **A site as a launch that has rules**: the new term and the proof that the site is equal to it, or `none`
when the site is not covered (the caller takes its specification). `outer` is the context of the goal: a
variable that is not in it is bound inside the function of the goal. -/
def liftSite? (e : Expr) (outer : LocalContext) (mode : Mode) : MetaM (Option (Expr × Expr)) := do
  let some s ← KSite.parse? e
    | trace[NumLeanAD.kernelSite] "not a site of scalars with a literal certificate and a closed kernel"
      return none
  let dep (t : Expr) : Bool := t.hasAnyFVar fun id => !outer.contains id
  -- the arguments of the launch: a parameter, the tensor of a buffer of reals, or a buffer as it is
  let mut decls : Array (Name × Expr) := #[]
  let mut actuals : Array Expr := #[]
  let mut active : Array Name := #[]
  for h : i in [0:s.pEntries.size] do
    let p := s.pEntries[i]
    let name := Name.mkSimple s!"p{i}"
    decls := decls.push (name, ← inferType p)
    actuals := actuals.push p
    if dep p then
      unless (← whnf s.pTys[i]!).isConstOf ``NumLean.KernelLang.Ty.real do
        trace[NumLeanAD.kernelSite] "the parameter{indentExpr p}\nis not a real and depends on the variable"
        return none
      active := active.push name
  for h : j in [0:s.bEntries.size] do
    let b := s.bEntries[j]
    let name := Name.mkSimple s!"b{j}"
    match bufTensor? b with
    | some t =>
      decls := decls.push (name, ← inferType t)
      -- `flatT u` is `u.reindex rfl`, which has rules; on a `u` that is flat already it is `u`
      let t' ← if t.isAppOf ``NumLean.KernelLang.flatT then
          if (← inferType t.appArg!) == (← inferType t) then pure t.appArg!
          else pure (((← delta? t).getD t).headBeta)
        else pure t
      actuals := actuals.push t'
      if dep b then active := active.push name
    | none =>
      decls := decls.push (name, ← inferType b)
      actuals := actuals.push b
      if dep b then
        trace[NumLeanAD.kernelSite] "the buffer{indentExpr b}\nis not a tensor of reals and depends on the variable"
        return none
  if active.isEmpty then
    trace[NumLeanAD.kernelSite] "no input of the site depends on the variable"
    return none
  -- the site as the launch of its kernel
  let h₀ ← mkAppM ``NumLean.Tensor.Lemmas.ofFnK_eq_launch #[s.f, s.c]
  let some (_, _, rhs) := (← inferType h₀).eq? | return none
  -- `rhs = Tensor.reindex (ElemKernel.launch c.kernel c.params c.ins gdims m) rfl`
  let launch₀ := rhs.appFn!.appArg!
  unless launch₀.isAppOfArity ``NumLean.KernelLang.ElemKernel.launch 13 do return none
  let la := launch₀.getAppArgs
  let (value, type) ← withLocalDeclsDND decls fun xs => do
    let np := s.pEntries.size
    let params' := rebuildTuple s.params (xs.extract 0 np)
    let bs' := (s.bEntries.zip (xs.extract np xs.size)).map fun (b, x) =>
      if (bufTensor? b).isSome then mkApp b.appFn! x else x
    let ins' := rebuildTuple s.ins bs'
    let app := mkAppN launch₀.getAppFn ((la.extract 0 8) ++ #[s.K, params', ins', la[11]!, la[12]!])
    let some body ← delta? app | throwError "kernel site: `ElemKernel.launch` does not unfold"
    let body := body.headBeta
    unless body.isAppOf ``NumLean.KernelLang.Kernel.run do
      throwError "kernel site: the launch is not `Kernel.run`{indentExpr body}"
    let value ← mkLambdaFVars xs body
    return (value, ← inferType value)
  let cl ← Closure.mkValueTypeClosure type value (zetaDelta := false)
  let name ← launchName s
  match (← getEnv).find? name with
  | some info =>
    unless info.value? == some cl.value do
      trace[NumLeanAD.kernelSite] "{name} exists and is another launch"
      return none
  | none =>
    addAndCompile (.defnDecl {
      name, levelParams := cl.levelParams.toList, type := cl.type, value := cl.value
      hints := .regular (getMaxHeight (← getEnv) cl.value + 1), safety := .safe })
    addDocStringCore name s!"The kernel site `{name.getPrefix}` as one launch of its kernel, with the captured \
      parameters `p₀ …` and tensors `b₀ …` as arguments (`NumLeanADKernel/Site/Lift.lean`)."
  unless ← ensureRules name active mode do
    trace[NumLeanAD.kernelSite] "{name} in {active}: no rule for this goal"
    return none
  let L := mkAppN (mkAppN (mkConst name (cl.levelArgs.toList)) cl.exprArgs) actuals
  -- over `Fin n` the launch is the site; over another index type, its reindexing (`x.reindex rfl` is `x` by
  -- the eta rule of `Tensor` when the index type is the same)
  let hT ← inferType h₀
  let flat ← mkEq s.e L
  let (e', goal) ←
    if (← inferType L) == (← inferType s.e) && (← isDefEq hT flat) then pure (L, flat)
    else
      let e' := mkApp2 rhs.appFn!.appFn! L rhs.appArg!
      let goal ← mkEq s.e e'
      unless ← isDefEq hT goal do
        trace[NumLeanAD.kernelSite] "{name}: the launch is not the site by definition{indentExpr goal}"
        return none
      pure (e', goal)
  trace[NumLeanAD.kernelSite] "{name} in {active}"
  return some (e', ← mkExpectedTypeHint h₀ goal)

/-- **The kernel sites of the function of a goal as primitives** (the module docstring). -/
@[data_synth_preprocess]
def kernelSites : NumLeanAD.DataSynth.Preprocessor := fun pre => withDefault do
  let f := pre.appArg!
  unless (f.find? (·.isConstOf ``NumLean.Tensor.ofFnK)).isSome do return none
  let mode := if autodiff.kernelSites.get (← getOptions) then modeOf pre else .spec
  let outer ← getLCtx
  let ctx ← Simp.mkContext (config := { zeta := false, proj := false, iota := false })
    (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let site : Simp.Simproc := fun e => do
    unless e.isAppOfArity ``NumLean.Tensor.ofFnK 24 do return .continue
    let lifted? ← if mode == .spec then pure none else
      withTraceNode `NumLeanAD.kernelSite (fun _ => return m!"site{indentExpr e}") <| withDefault <|
        liftSite? e outer mode
    match lifted? with
    | some (e', h) => return .done { expr := e', proof? := some h }
    | none =>
      let (e', h) ← specOf e
      return .visit { expr := e', proof? := some h }
  let (r, _) ← Simp.main f ctx (methods := { pre := site })
  if r.expr == f then return none
  return some (r.expr, ← r.getProof)

end NumLeanADKernel.Site
