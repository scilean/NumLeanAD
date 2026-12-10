/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD
public meta import NumLeanAD
public import NumLeanADKernel.Site.Launch
public meta import NumLeanADKernel.Site.Launch
public import NumLeanADKernel.Fwd.Command
public meta import NumLeanADKernel.Fwd.Command
public import NumLeanADKernel.Site.Pattern
public meta import NumLeanADKernel.Site.Pattern
public import NumLeanADKernel.Site.Map
public meta import NumLeanADKernel.Site.Map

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
4. **The launch through access patterns.** A goal on a launch whose rule is refused (a reverse goal on a
   program that reads an active tensor away from the index of its work item, or at it in the row-major form of
   a launch with two axes; a goal of either mode on a program with an operation that has no derivative
   everywhere): the site is the launch `foo.jitOfFn_1.reads_p₀…b₀…`, a `PatternKernel.run` of the
   kernel with the reads of its active tensors and its active scalars as the slots of access patterns
   (`patternSite?`, `Site/Pattern.lean`). Its rules are those of `Rev/PatternCommand.lean`: forward, one launch
   of the tangent program; reverse, the sweep of the item into the buffer of the slot cotangents, and the
   transposes of the patterns. For a division by a differentiated value, `sqrt`, `log`, `abs`, `min`, `max`
   they take the conditions of the operations as premises (`∀ v : R, 1 + ROps.exp v ≠ 0`,
   `Rev/PatternConditions.lean`), which the engine leaves to its discharger: `autodiff foo in x (disch := …)`
   as for a division in a function without kernels. The reads are looked at in the kernel with the integer
   parameters that are literals at the site written as literals (`Site/Literals.lean`: the staged indices of
   `⊞ (k : Fin 3) => x[i, k]`), with its loops of literal bounds as their iterations (`Site/Unroll.lean`:
   `Fin.foldl 3 fun s k => s + x[i, k]`) and with its integer operations on literals evaluated
   (`Site/FoldInt.lean`), which is the same launch (`Tensor.Lemmas.ofFnK_eq_launch_folded`). That program is
   written out once, as the definition `foo.jitOfFn_1.folded` (`foldedKernel?`, `Site/Pattern.lean`;
   `Tensor.Lemmas.ofFnK_eq_launch_prepared`).

5. **Maps.** `x.map f` and `x.zipWith f y` are sites of the kernel of their tree (`mapSite?`, `Site/Map.lean`):
   the map becomes the `Tensor.ofFnK` of its entries in storage order with that kernel as the certificate, and
   then a launch by the steps above, named `foo.map_3.launch`. A map that is not covered is left to its
   specification (`mapSpec`, `NumLeanAD/Rules/NumLean/Map.lean`).

The arguments of a launch are visited after the site is lifted: a tensor that a site captures can be a site.

A site that this does not cover is left as it is, and the preprocessor that runs last rewrites it to its
specification `Tensor.ofFn f` (`ofFnKSpec`, `NumLeanAD/Rules/NumLean/OfFnK.lean`), which the engine differentiates
with the rules of `Tensor.ofFn`, a loop on the host: elements that are small
tensors, a kernel that is not a closed term, an active input that is not a real scalar or a tensor of reals, a
goal of a relation other than `HasFwdFDeriv`, `HasRevFDeriv` and `HasRevFDerivUpdate`, a reverse goal on a kernel
whose reads of an active tensor are not of a recognised kind (`ReadKind`: at the index of the work item, in its
row, along an axis, at a fixed distance).
`set_option trace.NumLeanAD.kernelSite true` says what was done with each site and why;
`set_option autodiff.kernelSites false` leaves every site to its specification;
`set_option autodiff.kernelSites.required true` makes it an error that a site with an input that depends on the
variable is left to its specification (for a function whose derivative has to be launches: a test of what is
covered, a benchmark).
-/

public meta section

namespace NumLeanADKernel.Site

open Lean Meta Elab Term
open NumLean NumLean.KernelLang NumLean.KernelLang.FwdCommand

register_option autodiff.kernelSites : Bool := {
  defValue := true
  descr := "differentiate a `Tensor.ofFnK` site as a launch of the derivative of its kernel; when off, as the \
    `Tensor.ofFn` of its body" }

register_option autodiff.kernelSites.required : Bool := {
  defValue := false
  descr := "an error when a `Tensor.ofFnK` site that depends on the variable is not differentiated as a launch of \
    the derivative of its kernel" }

/-- A site is left to its specification: a trace, and an error under `autodiff.kernelSites.required`. -/
def refuse {α : Type} (msg : MessageData) : MetaM (Option α) := do
  if autodiff.kernelSites.required.get (← getOptions) then
    throwError "kernel site: {msg}\nThe site is not differentiated as a launch of its kernel \
      (`autodiff.kernelSites.required`); `set_option trace.NumLeanAD.kernelSite true` says what was tried."
  trace[NumLeanAD.kernelSite] msg
  return none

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
found once: `fwd` no rule at all, `rev` no reverse rule, `pat` no launch through access patterns. -/
structure Refused where
  fwd : NameSet := {}
  rev : NameSet := {}
  pat : NameSet := {}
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

/-- **A site as its launch through access patterns** (`Site/Pattern.lean`), for a reverse goal on a site whose
launch has no reverse rule: the new term and the proof that the site is equal to it. `h₀ : site = rhs` is the
site as the launch of its kernel; `decls` and `actuals` are the arguments of the launch of the site. -/
def patternSite? (s : KSite) (h₀ rhs : Expr) (launch : Name) (decls : Array (Name × Expr)) (actuals : Array Expr)
    (active : Array Name) (activeParams activeBufs : Array Bool) : MetaM (Option (Expr × Expr)) := do
  let key := launch ++ Name.mkSimple (active.foldl (fun s a => s ++ a.toString) "reads_")
  if (refusedExt.getState (← getEnv)).pat.contains key then return none
  let refuse : MetaM (Option (Expr × Expr)) := do
    modifyEnv (refusedExt.modifyState · fun r => { r with pat := r.pat.insert key })
    return none
  -- `ofFnK_eq_launch`: `R Rs _ Rt _ _ _ J nJ _ q sh _ _ f c`
  let ha := h₀.getAppArgs
  let jArgs := ha.extract 7 13
  let st ← saveState
  let r? ← try
      (do
        -- the integers that are literals at the site are literals of the program (`Site/Literals.lean`): the
        -- staged indices of a row gathered into a small tensor, which say where in the row a read is. A loop
        -- of literal bounds is its iterations (`Site/Unroll.lean`): there the index of a read is a literal. And
        -- the integer operations on literals are evaluated, and the guard of a read is written at the read
        -- (`Site/FoldInt.lean`)
        let (K, h₀, rhs, view?, lits) ← do
          let (L, hL, view, lits) ← siteLits s.K s.pEntries s.pTys ha[0]! ha[3]! ha[4]!
          let K₁ ← mkAppM ``NumLean.KernelLang.ElemKernel.lits #[s.K, L]
          match ← (if !lits.isEmpty || hasLiteralLoop view || (← hasGuardedLoad view) then siteUnroll? K₁ view
            else pure none) with
          | some (hok, view') =>
            let K' ← mkAppM ``NumLean.KernelLang.ElemKernel.cfold
              #[← mkAppM ``NumLean.KernelLang.ElemKernel.unroll #[K₁]]
            -- the transformed program is a definition, `foo.jitOfFn_1.folded`: evaluated once
            match ← foldedKernel? launch s.K K' view' with
            | some (Kc, hB) =>
              let h ← mkAppM ``NumLean.Tensor.Lemmas.ofFnK_eq_launch_prepared
                #[s.f, s.c, L, hL, hok, ← mkAppM ``NumLean.KernelLang.ElemKernel.body #[Kc], hB]
              let some (_, lhs, rhs') := (← inferType h).eq? | throwError "kernel site: the literals of the site"
              -- the kernel of the launch, `⟨sig, folded.body⟩`, is `folded`
              let kT := rhs'.appFn!.appArg!.getAppArgs[8]!
              let rhs' := rhs'.replace fun t => if t == kT then some Kc else none
              pure (Kc, ← mkExpectedTypeHint h (← mkEq lhs rhs'), rhs', some view', lits)
            | none =>
              let h ← mkAppM ``NumLean.Tensor.Lemmas.ofFnK_eq_launch_folded #[s.f, s.c, L, hL, hok]
              let some (_, _, rhs') := (← inferType h).eq? | throwError "kernel site: the literals of the site"
              pure (K', h, rhs', some view', lits)
          | none => pure (s.K, h₀, rhs, none, #[])
        let la := rhs.appFn!.appArg!.getAppArgs
        let r? ← patternLaunch? launch {
          K := K, params := s.params, ins := s.ins, bEntries := s.bEntries, prefixArgs := la.extract 0 8
          rhs := rhs, jArgs := jArgs, decls := decls, actuals := actuals, np := s.pEntries.size
          activeParams := activeParams, activeBufs := activeBufs, active := active
          rebuild := rebuildTuple, view? := view?, lits := lits }
        pure (r?.map fun r => (r, h₀, rhs))).run'
    catch ex =>
      st.restore
      trace[NumLeanAD.kernelSite] "{launch} in {active}: no launch through access patterns{indentD ex.toMessageData}"
      pure none
  let some ((name, eqName, bound), h₀, rhs) := r? | refuse
  -- the theorem at the arguments of the site
  let thm ← mkConstWithFreshMVarLevels eqName
  let (ms, _, ty) ← forallMetaTelescope (← inferType thm)
  let some (_, lhs, rhsT) := ty.eq? | return none
  for h : k in [0:bound.size] do
    let actual := actuals[bound[k]]!
    unless ← isDefEq ms[ms.size - bound.size + k]! actual do
      trace[NumLeanAD.kernelSite] "{name}: the argument{indentExpr actual}\ndoes not fit"
      return none
  unless ← isDefEq rhsT rhs do
    trace[NumLeanAD.kernelSite] "{name}: its launch is not the launch of the site{indentExpr rhsT}"
    return none
  let e' ← instantiateMVars lhs
  let proof ← instantiateMVars (← mkEqTrans h₀ (← mkEqSymm (mkAppN thm ms)))
  if e'.hasMVar || proof.hasMVar then
    trace[NumLeanAD.kernelSite] "{name}: its arguments are not determined by the site"
    return none
  trace[NumLeanAD.kernelSite] "{name} in {active}: the launch through access patterns"
  return some (e', proof)

/-- **A site as a launch that has rules**: the new term and the proof that the site is equal to it, or `none`
when the site is not covered (the caller takes its specification). `outer` is the context of the goal: a
variable that is not in it is bound inside the function of the goal. `name?` names the site when its certificate
does not (a map). -/
def liftSite? (e : Expr) (outer : LocalContext) (mode : Mode) (name? : Option Name := none) :
    MetaM (Option (Expr × Expr)) := do
  -- a variable that is bound inside the function of the goal. The variable of a `let` at the head of the function
  -- (`rewriteBelowLets`) is one whatever its value: the rule of the engine for a `let` differentiates the body in
  -- the variable too
  let dep (t : Expr) : Bool := t.hasAnyFVar fun id => !outer.contains id
  let some s ← KSite.parse? e
    | if dep e then return ← refuse m!"not a site of scalars with a literal certificate and a closed kernel"
      trace[NumLeanAD.kernelSite] "not a site of scalars with a literal certificate and a closed kernel"
      return none
  -- the arguments of the launch: a parameter, the tensor of a buffer of reals, or a buffer as it is
  let mut decls : Array (Name × Expr) := #[]
  let mut actuals : Array Expr := #[]
  let mut active : Array Name := #[]
  let mut activeBufs : Array Bool := #[]
  let mut activeParams : Array Bool := #[]
  for h : i in [0:s.pEntries.size] do
    let p := s.pEntries[i]
    let name := Name.mkSimple s!"p{i}"
    decls := decls.push (name, ← inferType p)
    actuals := actuals.push p
    if dep p then
      unless (← whnf s.pTys[i]!).isConstOf ``NumLean.KernelLang.Ty.real do
        return ← refuse m!"the parameter{indentExpr p}\nis not a real and depends on the variable"
      active := active.push name
    activeParams := activeParams.push (dep p)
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
      activeBufs := activeBufs.push (dep b)
    | none =>
      decls := decls.push (name, ← inferType b)
      actuals := actuals.push b
      activeBufs := activeBufs.push false
      if dep b then
        return ← refuse m!"the buffer{indentExpr b}\nis not a tensor of reals and depends on the variable"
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
  let name ← match name? with
    | some n => pure (n ++ `launch)
    | none => launchName s
  match (← getEnv).find? name with
  | some info =>
    unless info.value? == some cl.value do
      return ← refuse m!"{name} exists and is another launch"
  | none =>
    addAndCompile (.defnDecl {
      name, levelParams := cl.levelParams.toList, type := cl.type, value := cl.value
      hints := .regular (getMaxHeight (← getEnv) cl.value + 1), safety := .safe })
    addDocStringCore name s!"The kernel site `{name.getPrefix}` as one launch of its kernel, with the captured \
      parameters `p₀ …` and tensors `b₀ …` as arguments (`NumLeanADKernel/Site/Lift.lean`)."
  unless ← ensureRules name active mode do
    -- a reverse goal on a launch that reads away from the index of its work item, or a goal on a launch with an
    -- operation that has no derivative everywhere: the reads as access patterns, whose rules take the
    -- conditions of the operations as premises
    if mode != .spec then
      if let some r ← patternSite? s h₀ rhs name decls actuals active activeParams activeBufs then return some r
    return ← refuse m!"{name} in {active}: no rule for this goal"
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
        return ← refuse m!"{name}: the launch is not the site by definition{indentExpr goal}"
      pure (e', goal)
  trace[NumLeanAD.kernelSite] "{name} in {active}"
  return some (e', ← mkExpectedTypeHint h₀ goal)

/-- **The kernel sites of the function of a goal as primitives** (the module docstring). -/
@[data_synth_preprocess]
def kernelSites : NumLeanAD.DataSynth.Preprocessor := fun pre => withDefault do
  let f := pre.appArg!
  unless (f.find? fun e => e.isConstOf ``NumLean.Tensor.ofFnK || e.isConstOf ``NumLean.Tensor.map ||
      e.isConstOf ``NumLean.Tensor.zipWith).isSome do return none
  unless autodiff.kernelSites.get (← getOptions) do return none
  let mode := modeOf pre
  if mode == .spec then return none
  let outer ← getLCtx
  let ctx ← Simp.mkContext (config := { zeta := false, proj := false, iota := false })
    (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let site : Simp.Simproc := fun e => do
    if e.isAppOfArity ``NumLean.Tensor.ofFnK 24 then
      let lifted? ← withTraceNode `NumLeanAD.kernelSite (fun _ => return m!"site{indentExpr e}") <| withDefault <|
        liftSite? e outer mode
      match lifted? with
      -- the arguments of the launch are visited: a tensor that the site captures can be a site
      | some (e', h) => return .visit { expr := e', proof? := some h }
      -- left as it is: the preprocessor of the specification takes it (`NumLeanAD/Rules/NumLean/OfFnK.lean`)
      | none => return .done { expr := e }
    else if e.isAppOfArity ``NumLean.Tensor.map 16 || e.isAppOfArity ``NumLean.Tensor.zipWith 17 then
      let lifted? ← withTraceNode `NumLeanAD.kernelSite (fun _ => return m!"map{indentExpr e}") <| withDefault do
        -- the map as the site of its entries (`Site/Map.lean`), then the site as its launch
        let some m ← mapSite? e | return none
        let some (e', h) ← liftSite? m.site outer mode m.name? | return none
        match m.wrap? with
        | none => return some (e', ← mkEqTrans m.proof h)
        | some wrap => return some ((mkApp wrap e').headBeta, ← mkEqTrans m.proof (← mkCongrArg wrap h))
      match lifted? with
      | some (e', h) => return .visit { expr := e', proof? := some h }
      -- left as it is: the preprocessor of the specification takes it (`NumLeanAD/Rules/NumLean/Map.lean`)
      | none => return .continue
    else return .continue
  -- also below a `let` whose value a site captures (`rewriteBelowLets`)
  NumLeanAD.DataSynth.rewriteBelowLets (f := f) fun e => do
    let (r, _) ← Simp.main e ctx (methods := { pre := site })
    if r.expr == e then return none
    return some (r.expr, ← r.getProof)

end NumLeanADKernel.Site
