/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.Launch
public meta import NumLeanADKernel.Fwd.Launch
public import NumLeanADKernel.Fwd.RuleAttr
public meta import NumLeanADKernel.Fwd.RuleAttr
public import NumLeanADKernel.Fwd.Staged
public meta import NumLeanADKernel.Fwd.Staged
public import NumLeanADKernel.Rev.Map
public meta import NumLeanADKernel.Rev.Map
public import NumLeanADKernel.Rev.Parts
public meta import NumLeanADKernel.Rev.Parts
public import NumLeanAD
public meta import NumLeanAD

/-!
# `kernel_fwd foo in x y`: a launch as a primitive of NumLeanAD

For a function that is one launch of a work-group program,

```lean
def foo (a : R) (x y : R^[n]) : R^[n] :=
  k.run (a, (n : Int), ()) (↑x, ↑y, ()) gdims init h
```

the command `kernel_fwd foo in x y` generates, as `autodiff foo in x y` does for a function of tensors:

* `foo.fwdKernel : Kernel`, the derivative program of `k` with respect to the parameters and the buffers that
  are the named arguments, with the registered rules of the primitives (`fwd_rules%`) and the active private
  variables found by the analysis (evaluated once, here);
* `foo.fwdKernel_closed`, `foo.fwdKernel_smooth`: the checks of the program, by evaluation;
* `foo.fwdKernel_independent`: the launch of the derivative program is independent, from the proof `h` of `foo`;
* `foo.fwdDeriv … dx dy : W × W`: **one launch** of the derivative program, the value and the tangent;
* `foo.tanKernel`, `foo.fwdDerivImpl`, `foo.fwdDeriv_eq_impl` (`@[csimp]`): its compiled code, the launch `foo`
  and the launch of the program of the tangent output alone (`foo.tanKernel`, `Kernel.selectOut`), because the
  host compiles a launch of one output and interprets a launch of two;
* `foo.arg_xy.HasFwdFDeriv_rule`, a `@[data_synth]` rule with one premise per named argument: the engine
  differentiates functions that call `foo`.

What `foo` has to be (the command says which condition fails): its body is `Kernel.run` applied to a closed
program; a named argument is an entry of the tuple of parameters (a scalar) or an entry `↑x` of the tuple of
buffers (a tensor of reals of any index type: `R^[n]`, `R^[m, n]`), or the initial output (an update in
place), and occurs nowhere else; the program passes `Kernel.smoothCheck` for these flags, or
is `Kernel.SmoothFree`, or the proof of `Kernel.Smooth` is given: `kernel_fwd foo in x (assuming := (h : 0 < eps))
(smooth := rsqrt_smooth … h …)` for a launch that has its derivative under a condition on the inputs.
-/

public meta section

open Lean Meta Elab Term Command

namespace NumLean.KernelLang.FwdCommand

open NumLeanAD.Autodiff (addTheorem addDefinition addRule nestedTuple nestedProd nestedProjs)

/-- For debugging the command: the proof of the rule is cut after this many steps (and ends in `sorry`). -/
register_option kernel_fwd.heartbeats : Nat := { defValue := 4000000, descr := "the heartbeats of the proof of the rule" }

register_option kernel_fwd.stage : Nat := { defValue := 1000, descr := "cut the proof of the rule after this many steps" }

/-- The entries of a right-nested tuple that ends in `()`. -/
partial def tupleEntries (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  match e.getAppFnArgs with
  | (``Prod.mk, #[_, _, a, b]) => return #[a] ++ (← tupleEntries b)
  | _ => return #[]

/-- The elements of a list, by evaluation. -/
partial def listEntries (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.cons, #[_, a, b]) => return #[a] ++ (← listEntries b)
  | _ => return #[]

/-- A right-nested tuple that ends in `()`. -/
def tupleStx (ts : Array Term) : TermElabM Term := do
  let unit ← `(())
  ts.foldrM (fun x acc => `(($x, $acc))) unit

/-- Runs `k` with instances of the classes `cs` in scope: the ones that the context does not give are new
binders, which `k` gets. -/
def withClasses (cs : List Term) (k : Array Lean.Expr → TermElabM α) (acc : Array Lean.Expr := #[]) : TermElabM α := do
  match cs with
  | [] => k acc
  | c :: cs =>
    let ty ← elabType c
    synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    -- an instance from the context: a local one, or a parent of a local one (`RealModelOps.toTensorRingOps`).
    -- A global default (NumLean's host `TensorRingOps` of any `ArrayType`) is not one: the statement must hold
    -- for the instance of the caller, so it is a binder.
    let fromContext (i : Lean.Expr) : Bool :=
      match i.getAppFn with
      | .fvar _ => true
      | .const n _ => (match n with | .str _ s => s.startsWith "to" | _ => false) && i.hasFVar
      | _ => false
    let found? ← synthInstance? ty
    if found?.any fromContext then withClasses cs k acc
    else
      withLocalDecl `inst .instImplicit ty fun x =>
        withNewLocalInstances #[x] 0 <| withClasses cs k (acc.push x)

unsafe def evalNatListUnsafe (e : Lean.Expr) : MetaM (List Nat) :=
  evalExpr (List Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) e

@[implemented_by evalNatListUnsafe] opaque evalNatList (e : Lean.Expr) : MetaM (List Nat)

unsafe def evalBoolUnsafe (e : Lean.Expr) : MetaM Bool := evalExpr Bool (mkConst ``Bool) e

@[implemented_by evalBoolUnsafe] opaque evalBool (e : Lean.Expr) : MetaM Bool

/-- Adds the theorem `name : ∀ xs, stmt` with the proof `proof`, both elaborated here; the statement is
beta-reduced (the spliced functions of the named arguments are applied). -/
def addThm (name : Name) (xs : Array Lean.Expr) (stmt proof : Term) (doc : String) : TermElabM Unit := do
  let type ← withoutErrToSorry (elabType stmt)
  synthesizeSyntheticMVarsNoPostponing
  let type ← Core.betaReduce (← instantiateMVars type)
  let value ← withoutErrToSorry (elabTermEnsuringType proof type)
  synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars (← mkForallFVars xs type)
  let value ← instantiateMVars (← mkLambdaFVars xs (← instantiateMVars value))
  if type.hasMVar || value.hasMVar then throwError "kernel_fwd: {name} has metavariables{indentExpr type}"
  if type.hasFVar || value.hasFVar then
    throwError "kernel_fwd: {name} mentions a local variable that is not among its binders{indentExpr type}"
  addDecl (.thmDecl { name, levelParams := (collectLevelParams {} type).params.toList, type, value })
  addDocStringCore name doc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- `kernel_fwd foo in x y`, and with `rev` also reverse mode (`kernel_rev`). -/
def elabKernelFwd (foo : Name) (namedNames : Array Name)
    (assumed : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]) (smooth? : Option Term := none)
    (rev : Bool := false) (tag : Name := .anonymous) :
    TermElabM Unit := do
  -- the generated declarations are `gen.fwdKernel`, `gen.fwdDeriv`, …: `foo` itself, or `foo.tag` when one
  -- launch is differentiated in several choices of its arguments (the kernel sites, `Site/Lift.lean`)
  let gen := foo ++ tag
  let info ← getConstInfoDefn foo
  let lvls := info.levelParams.map Level.param
  forallTelescope info.type fun xs _ => do
    let body := (info.value.instantiateLevelParams info.levelParams lvls).beta xs
    if body.isAppOf `NumLean.KernelLang.PatternKernel.run then
      throwError "{if rev then "kernel_rev" else "kernel_fwd"}: {.ofConstName foo} is the launch of a kernel given \
        as access patterns and a local function (`PatternKernel.run`): import `NumLeanADKernel.Rev.PatternCommand`, \
        whose `kernel_fwd foo in x …` and `kernel_rev foo in x … (computes := h, …)` differentiate it"
    unless body.isAppOf ``NumLean.KernelLang.Kernel.run && body.getAppNumArgs ≥ 9 do
      throwError "kernel_fwd: the body of {.ofConstName foo} is not an application of `Kernel.run`:{indentExpr body}"
    let args := body.getAppArgs
    let N := args.size
    let k := args[N - 7]!
    let params := args[N - 6]!
    let ins := args[N - 5]!
    let gdims := args[N - 4]!
    let m := args[N - 3]!
    let init := args[N - 2]!
    let h := args[N - 1]!
    let R := args[0]!
    let Rs := args[1]!
    -- the named arguments
    let userNames ← xs.mapM (·.fvarId!.getUserName)
    for n in namedNames do
      let some j := userNames.idxOf? n | throwError "kernel_fwd: {.ofConstName foo} has no argument `{n}`"
      unless (← xs[j]!.fvarId!.getBinderInfo).isExplicit do
        throwError "kernel_fwd: the argument `{n}` of {.ofConstName foo} is not an explicit binder"
    let isNamed (x : Lean.Expr) : Bool := x.isFVar && namedNames.contains (userNames[xs.idxOf? x |>.getD 0]!) &&
      xs.contains x
    let named := xs.filter isNamed
    let others := xs.filter (!isNamed ·)
    if named.isEmpty then throwError "kernel_fwd: no named argument"
    let dep (e : Lean.Expr) : Bool := e.hasAnyFVar fun f => named.any (·.fvarId! == f)
    if k.hasFVar || k.hasLevelParam then
      throwError "kernel_fwd: the program must be a closed term; it depends on a variable:{indentExpr k}"
    -- the initial output may be a named argument itself (an update in place: its tangent is the initial tangent)
    let initNamed := isNamed init
    if dep init && !initNamed then
      throwError "kernel_fwd: the initial output depends on a named argument and is not one:{indentExpr init}"
    for (e, what) in [(gdims, "the grid"), (m, "the size of the output")] do
      if dep e then throwError "kernel_fwd: {what} depends on a named argument:{indentExpr e}"
    for y in others do
      if dep (← inferType y) then throwError "kernel_fwd: the binder `{y}` depends on a named argument"
    -- the entries and the flags
    let sig ← mkAppM ``NumLean.KernelLang.Kernel.sig #[k]
    let pEntries ← tupleEntries params
    let pTys ← listEntries (← mkAppM ``NumLean.KernelLang.Sig.params #[sig])
    let bEntries ← tupleEntries ins
    let bTys ← listEntries (← mkAppM ``NumLean.KernelLang.Sig.bufs #[sig])
    unless pEntries.size == pTys.size && bEntries.size == bTys.size do
      throwError "kernel_fwd: the tuples of the launch are not literal tuples of the entries:{indentExpr params}{indentExpr ins}"
    let mut pFlags : Array Bool := #[]
    for e in pEntries, τ in pTys do
      if isNamed e then
        unless (← whnf τ).isConstOf ``NumLean.KernelLang.Ty.real do
          throwError "kernel_fwd: the named argument `{e}` is a parameter that is not a real"
        pFlags := pFlags.push true
      else if dep e then
        throwError "kernel_fwd: a parameter of the launch depends on a named argument and is not one:{indentExpr e}"
      else pFlags := pFlags.push false
    -- a buffer of a named argument is `AnyBuf.ofTensor x`
    let bufVar? (e : Lean.Expr) : Option Lean.Expr :=
      if e.isAppOf ``NumLean.KernelLang.AnyBuf.ofTensor && isNamed e.appArg! then some e.appArg! else none
    let mut bFlags : Array Bool := #[]
    for e in bEntries do
      if (bufVar? e).isSome then bFlags := bFlags.push true
      else if dep e then
        throwError "kernel_fwd: a buffer of the launch depends on a named argument and is not `↑x`:{indentExpr e}"
      else bFlags := bFlags.push false
    for x in named do
      unless pEntries.contains x || bEntries.any (bufVar? · == some x) || (initNamed && x == init) do
        throwError "kernel_fwd: the named argument `{x}` is not a parameter, a buffer or the initial output of the launch"
    let scalarArg (x : Lean.Expr) : Bool := pEntries.contains x
    -- the derivative program
    let pa := toExpr pFlags.toList
    let ba := toExpr bFlags.toList
    let rules ← elabTerm (← `(fwd_rules%)) none
    let rules ← instantiateMVars rules
    let actList ← evalNatList (← mkAppM ``NumLean.KernelLang.Kernel.activityFrom
      #[k, pa, ba, rules, mkNatLit 64, toExpr ([] : List Nat)])
    let acts ← elabTerm (← `(fun i : Nat => List.contains $(← exprToSyntax (toExpr actList)) i)) none
    let acts ← instantiateMVars acts
    -- the closed terms of the program as constants: a term spliced as a metavariable is evaluated again at every
    -- use (the elaborator does not cache what has metavariables)
    let addConst (name : Name) (type value : Lean.Expr) (doc : String) : TermElabM Unit := do
      let decl ← mkDefinitionValInferringUnsafe name [] type value (.regular (getMaxHeight (← getEnv) value + 1))
      addAndCompile (.defnDecl decl)
      addDocStringCore name doc
    let kernName := gen ++ `fwdKernel
    let primName := foo ++ `kernel
    let rulesName := gen ++ `fwdKernel_rules
    let actsName := gen ++ `fwdKernel_acts
    unless (← getEnv).contains primName do
      addConst primName (mkConst ``NumLean.KernelLang.Kernel) k s!"The program of the launch `{foo}` (`kernel_fwd`)."
    addConst rulesName (← inferType rules) rules
      s!"The derivative rules of the primitives known at `kernel_fwd {foo}`."
    addConst actsName (← inferType acts) acts
      s!"The active private variables of the program of `{foo}` in `{namedNames.toList}` (`kernel_fwd`)."
    let kernVal := mkAppN (mkConst ``NumLean.KernelLang.Kernel.fwd)
      #[mkConst primName, pa, ba, mkConst rulesName, mkConst actsName]
    addConst kernName (mkConst ``NumLean.KernelLang.Kernel) kernVal
      s!"The derivative program of the launch `{foo}` in `{namedNames.toList}` (`kernel_fwd`): two outputs, the \
        value and the tangent."
    let kS : Term := mkIdent primName
    let paS : Term := quote pFlags.toList
    let baS : Term := quote bFlags.toList
    let rulesS : Term := mkIdent rulesName
    let actsS : Term := mkIdent actsName
    let RS ← exprToSyntax R
    let gdimsS ← exprToSyntax gdims
    let mS ← exprToSyntax m
    let initS ← exprToSyntax init
    let kern := mkIdent kernName
    -- the checks of the program
    let closedName := gen ++ `fwdKernel_closed
    addTheorem closedName #[] (← `(Kernel.Closed $kS $paS $baS $rulesS $actsS = true)) (← `(by kernel_rfl))
      s!"The choice of the active private variables of `{kernName}` is closed (`kernel_fwd`)."
    let smoothName := gen ++ `fwdKernel_smooth
    let check ← if smooth?.isSome then pure false else
      evalBool (mkAppN (mkConst ``NumLean.KernelLang.Kernel.smoothCheck) #[k, pa, ba, rules, acts])
    unless smooth?.isSome do
      if check then
        addTheorem smoothName #[] (← `(Kernel.smoothCheck $kS $paS $baS $rulesS $actsS = true)) (← `(by kernel_rfl))
          s!"The launch of `{foo}` meets no point without a derivative, by the check of the program (`kernel_fwd`)."
      else
        let saved ← saveState
        try
          addTheorem smoothName #[] (← `(Kernel.SmoothFree $kS $rulesS)) (← `(by kernel_smooth_free))
            s!"The program of `{foo}` has no operation without a derivative (`kernel_fwd`)."
        catch _ =>
          saved.restore
          throwError "kernel_fwd: the program of {.ofConstName foo} does not pass `Kernel.smoothCheck` for the named \
            arguments and is not `Kernel.SmoothFree`: an operation at an active operand may have no derivative \
            (a division, a square root, a comparison). When it has one under a condition on the inputs, state the \
          condition with `(assuming := (h : …))` and give the proof of `Kernel.Smooth` with `(smooth := …)`"
    let smoothAt (ps bs : Term) : TermElabM Term :=
      if check then
        `(Kernel.Lemmas.smooth_of_smoothCheck (R := $RS) $kS $paS $baS $rulesS $actsS $(mkIdent smoothName) $ps $bs $gdimsS)
      else
        `(Kernel.Lemmas.smooth_of_smoothFree (R := $RS) $kS $rulesS $(mkIdent smoothName) $ps $bs $gdimsS $paS $baS $actsS)
    let pTyS ← pTys.mapM exprToSyntax
    -- the tangent of the initial output: zero, elaborated once (the same instance in the program and the rule)
    let zeroE ← elabTerm (← `((0 : $(← exprToSyntax (← inferType init))))) none
    synthesizeSyntheticMVarsNoPostponing
    let zeroS ← exprToSyntax (← instantiateMVars zeroE)
    -- the tangents of the named arguments
    let dDecls ← named.mapM fun x => do
      return ((← x.fvarId!.getUserName).appendBefore "d", (← inferType x))
    withLocalDeclsDND dDecls fun dxs => do
      let tanOf (x : Lean.Expr) : Lean.Expr := dxs[named.idxOf? x |>.getD 0]!
      -- the inputs of the derivative program
      let mut ps' : Array Term := #[]
      let mut hp : Term ← `(VMap.PrimEq.id (R := $RS) (Γ := []) ())
      for e in pEntries do
        ps' := ps'.push (← exprToSyntax e)
        if isNamed e then ps' := ps'.push (← exprToSyntax (tanOf e))
      for j in (List.range pEntries.size).reverse do
        let e := pEntries[j]!
        if isNamed e then
          hp ← `(VMap.PrimEq.dual $hp (τ := $(pTyS[j]!)) $(← exprToSyntax e) $(← exprToSyntax (tanOf e)))
        else hp ← `(VMap.PrimEq.keep $hp (τ := $(pTyS[j]!)) $(← exprToSyntax e))
      let mut bs' : Array Term := #[]
      let mut vs : Array Term := #[]
      let mut vs' : Array Term := #[]
      let mut hb : Term ← `(VMap.BufsSh.nil)
      for e in bEntries do
        let eS ← exprToSyntax e
        bs' := bs'.push eS
        vs := vs.push (← `(AnyBuf.view $eS))
        vs' := vs'.push (← `(AnyBuf.view $eS))
        if let some x := bufVar? e then
          let dS ← exprToSyntax (e.replaceFVar x (tanOf x))
          bs' := bs'.push dS
          vs' := vs'.push (← `(AnyBuf.view $dS))
      for e in bEntries.reverse do
        let eS ← exprToSyntax e
        if let some x := bufVar? e then
          let dS ← exprToSyntax (e.replaceFVar x (tanOf x))
          hb ← `(VMap.BufsSh.dual $hb (AnyBuf.view $eS) (AnyBuf.view $dS) rfl)
        else hb ← `(VMap.BufsSh.keep $hb (AnyBuf.view $eS))
      let params'S ← tupleStx ps'
      let ins'S ← tupleStx bs'
      let indepName := gen ++ `fwdKernel_independent
      addTheorem indepName (xs ++ dxs)
        (← `(Kernel.IndependentAll (R := $RS) $kern
          ($params'S : Env $RS (Kernel.sig $kern).params)
          (Ins.views _ ($ins'S : Ins $RS (Kernel.sig $kern).bufs)) $gdimsS [$mS, $mS]))
        (← `(by
          have hp : (VMap.ofMask (maskOf $paS) (Kernel.sig $kS).params).PrimEq (R := $RS)
              ($(← exprToSyntax params) : Env $RS (Kernel.sig $kS).params) ($params'S : Env $RS (Kernel.sig $kern).params) := $hp
          have hb : (VMap.ofMask (maskOf $baS) (Kernel.sig $kS).bufs).BufsSh (R := $RS)
              ($(← tupleStx vs) : Bufs $RS (Kernel.sig $kS).bufs) ($(← tupleStx vs') : Bufs $RS (Kernel.sig $kern).bufs) := $hb
          exact Kernel.Lemmas.fwd_independentAll $kS $paS $baS $rulesS $actsS hp hb $gdimsS .here rfl
            (.there .here) rfl $mS $(← exprToSyntax h)))
        s!"The launch of `{kernName}` is independent, for every input and in every model (`kernel_fwd`)."
      -- the program: one launch
      let fwdName := gen ++ `fwdDeriv
      let indep ← exprToSyntax (mkAppN (mkConst indepName lvls) (xs ++ dxs))
      let value ← elabTerm (← `(
        let r := Kernel.runAll $kern ($params'S : Env $RS (Kernel.sig $kern).params)
          ($ins'S : Ins $RS (Kernel.sig $kern).bufs) $gdimsS (ms := [$mS, $mS])
          ($initS, $(← if initNamed then exprToSyntax (tanOf init) else pure zeroS), ()) $indep
        (r.1, r.2.1))) none
      synthesizeSyntheticMVarsNoPostponing
      addDefinition fwdName (xs ++ dxs) (← instantiateMVars value)
        s!"The forward derivative of the launch `{foo}` in `{namedNames.toList}` (`kernel_fwd`): one launch of \
          `{kernName}`, the value and the tangent." (inline := false)
      -- its compiled code: the launch `foo` and the launch of the program of the tangent output, two launches of
      -- one output (the host compiles a launch of one output and interprets a launch of two)
      let implName := gen ++ `fwdDerivImpl
      let tanName := gen ++ `tanKernel
      addConst tanName (mkConst ``NumLean.KernelLang.Kernel)
        (← instantiateMVars (← elabTerm (← `(Kernel.selectOut $kern (Var.there Var.here)))
          (some (mkConst ``NumLean.KernelLang.Kernel))))
        s!"The program of the tangent output of `{kernName}` (`Kernel.selectOut`, `kernel_fwd`): one output."
      let tanKern := mkIdent tanName
      let dinitS ← if initNamed then exprToSyntax (tanOf init) else pure zeroS
      let fooS ← exprToSyntax (mkAppN (mkConst foo lvls) xs)
      let implValue ← elabTerm (← `(
        ($fooS, Kernel.run $tanKern
          ($params'S : Env $RS (Kernel.sig $kern).params) ($ins'S : Ins $RS (Kernel.sig $kern).bufs) $gdimsS $dinitS
          (Kernel.Lemmas.independent_selectOut_snd $kern $indep (Var.there Var.here) rfl)))) none
      synthesizeSyntheticMVarsNoPostponing
      addDefinition implName (xs ++ dxs) (← instantiateMVars implValue)
        s!"The compiled code of `{fwdName}` (`@[csimp]`, `{fwdName}_eq_impl`): the launch `{foo}` and the launch \
          of the program of the tangent output of `{kernName}`."
      let implEq := fwdName.appendAfter "_eq_impl"
      let eqProof ← elabTerm (← `(by
        have hp : (VMap.ofMask (maskOf $paS) (Kernel.sig $kS).params).PrimEq (R := $RS)
            ($(← exprToSyntax params) : Env $RS (Kernel.sig $kS).params) ($params'S : Env $RS (Kernel.sig $kern).params) := $hp
        have hb : (VMap.ofMask (maskOf $baS) (Kernel.sig $kS).bufs).BufsSh (R := $RS)
            ($(← tupleStx vs) : Bufs $RS (Kernel.sig $kS).bufs) ($(← tupleStx vs') : Bufs $RS (Kernel.sig $kern).bufs) := $hb
        exact Prod.ext
          (Kernel.Lemmas.fwd_runAll_fst $kS $paS $baS $rulesS $actsS
            (ins := ($(← exprToSyntax ins) : Ins $RS (Kernel.sig $kS).bufs))
            (ins' := ($ins'S : Ins $RS (Kernel.sig $kern).bufs)) hp hb $gdimsS .here rfl $initS $dinitS
            $(← exprToSyntax h) $indep)
          (Kernel.Lemmas.runAll_two_snd $kern _ _ $gdimsS $initS $dinitS $indep (Var.there Var.here) rfl)))
        (← mkEq (mkAppN (mkConst fwdName lvls) (xs ++ dxs)) (mkAppN (mkConst implName lvls) (xs ++ dxs)))
      synthesizeSyntheticMVarsNoPostponing
      -- `@fwdDeriv = @fwdDerivImpl`, the form of a `@[csimp]` theorem
      let eqAll ← (xs ++ dxs).foldrM (fun x p => do mkFunExt (← mkLambdaFVars #[x] p)) (← instantiateMVars eqProof)
      let eqType ← mkEq (mkConst fwdName lvls) (mkConst implName lvls)
      addDecl (.thmDecl { name := implEq, levelParams := info.levelParams, type := eqType, value := eqAll })
      addDocStringCore implEq s!"The compiled code of `{fwdName}` is `{implName}` (`kernel_fwd`)."
      Compiler.CSimp.add implEq .global
    -- the rule
    let RsS ← exprToSyntax Rs
    let classes ← [← `(NumLean.ToReal $RS), ← `(NumLean.LawfulROps $RS), ← `(NumLean.TensorRingOps $RsS $RS),
      ← `(NumLean.LawfulTensorRingOps $RsS $RS)].mapM pure
    withClasses classes fun zs => do
      elabBinders (assumed.map (·.raw)) fun hyps => do
        let n := named.size
        let V := mkIdent `V
        let v := mkIdent `v
        let dv := mkIdent `dv
        let w := mkIdent `w
        let dw := mkIdent `dw
        let q := mkIdent `q
        let argNames ← named.mapM (·.fvarId!.getUserName)
        let fs := argNames.map fun a => mkIdent (a.appendAfter "f")
        let fs' := argNames.map fun a => mkIdent (a.appendAfter "f'")
        let hfs := argNames.map fun a => mkIdent (a.appendAfter "h")
        let as := argNames.map fun a => mkIdent (a.appendAfter "v")
        let das := argNames.map fun a => mkIdent (a.appendBefore "d")
        let idx (x : Lean.Expr) : Nat := named.idxOf? x |>.getD 0
        let fwdName := gen ++ `fwdDeriv
        let indepName := gen ++ `fwdKernel_independent
        -- the functions of the named arguments
        let F ← exprToSyntax (← mkLambdaFVars named (mkAppN (mkConst foo lvls) xs))
        let H ← exprToSyntax (← mkLambdaFVars named h)
        let dDecls ← named.mapM fun x => do return ((← x.fvarId!.getUserName).appendBefore "d", (← inferType x))
        let (FD, I) ← withLocalDeclsDND dDecls fun dxs => do
          return (← exprToSyntax (← mkLambdaFVars (named ++ dxs) (mkAppN (mkConst fwdName lvls) (xs ++ dxs))),
            ← exprToSyntax (← mkLambdaFVars (named ++ dxs) (mkAppN (mkConst indepName lvls) (xs ++ dxs))))
        -- the statement
        let types ← named.mapM fun x => do exprToSyntax (← inferType x)
        let mut bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
        bs := bs.push (← `(bracketedBinder| {$V : Type}))
        bs := bs.push (← `(bracketedBinder| [NormedAddCommGroup $V]))
        bs := bs.push (← `(bracketedBinder| [NormedSpace $RS $V]))
        for j in [0:n] do
          bs := bs.push (← `(bracketedBinder| ($(fs[j]!) : $V → $(types[j]!))))
        bs := bs.push (← `(bracketedBinder| {$fs'*}))
        for j in [0:n] do
          bs := bs.push (← `(bracketedBinder| ($(hfs[j]!) : NumLeanAD.HasFwdFDeriv $RS $(fs[j]!) $(fs'[j]!))))
        let apps ← fs.mapM fun f => `($f $v)
        let mut outp ← `($FD $as* $das*)
        for j in (List.range n).reverse do
          outp ← `(let' ($(as[j]!), $(das[j]!)) := $(fs'[j]!) $v $dv; $outp)
        let stmt ← `(letI := NumLeanAD.rclikeOfOps $RS
          ∀ $bs*, NumLeanAD.HasFwdFDeriv $RS (fun $v => $F $apps*) (fun $v $dv => $outp))
        -- the proof: the inputs along the point `q`, and at `w` in the direction `dw`
        let at_ (p : Ident) (e : Lean.Expr) : TermElabM Term := do
          -- the entry `e` with the named arguments at the point `p`
          let used := named.filter fun x => e.containsFVar x.fvarId!
          let fn ← exprToSyntax (← mkLambdaFVars used e)
          let argsS ← used.mapM fun x => `($(fs[idx x]!) $p)
          if used.isEmpty then return fn else `($fn $argsS*)
        let tanAt (x : Lean.Expr) : TermElabM Term := `(($(fs'[idx x]!) $w $dw).2)
        let mut psQ : Array Term := #[]
        let mut psW : Array Term := #[]
        let mut hp : Term ← `(VMap.Rel.id_const (R := $RS) (Γ := []) ())
        for e in pEntries do
          psQ := psQ.push (← at_ q e)
          psW := psW.push (← at_ w e)
          if isNamed e then psW := psW.push (← tanAt e)
        for j in (List.range pEntries.size).reverse do
          let e := pEntries[j]!
          if isNamed e then
            hp ← `(VMap.Rel.dual $hp (τ := $(pTyS[j]!)) (HasTan.of_hasFwdFDeriv $(hfs[idx e]!) $w $dw).2)
          else hp ← `(VMap.Rel.keep_const $hp (τ := $(pTyS[j]!)) $(← at_ w e))
        let mut bsQ : Array Term := #[]
        let mut bsW : Array Term := #[]
        let mut vsQ : Array Term := #[]
        let mut vsW : Array Term := #[]
        let mut hb : Term ← `(VMap.BufsRel.nil)
        for e in bEntries do
          let eQ ← at_ q e
          let eW ← at_ w e
          bsQ := bsQ.push eQ
          bsW := bsW.push eW
          vsQ := vsQ.push (← `(AnyBuf.view $eQ))
          vsW := vsW.push (← `(AnyBuf.view $eW))
          if let some x := bufVar? e then
            let fn ← exprToSyntax (← mkLambdaFVars #[x] e)
            let dW ← `($fn $(← tanAt x))
            bsW := bsW.push dW
            vsW := vsW.push (← `(AnyBuf.view $dW))
        for e in bEntries.reverse do
          if let some x := bufVar? e then
            hb ← `(VMap.BufsRel.tensor $hb (x := $(fs[idx x]!))
              (HasTan.of_hasFwdFDeriv_tensor $(hfs[idx x]!) $w $dw).2)
          else hb ← `(VMap.BufsRel.keep_const $hb (AnyBuf.view $(← at_ w e)))
        let paramsQ ← tupleStx psQ
        let paramsW ← tupleStx psW
        let insQ ← tupleStx bsQ
        let insW ← tupleStx bsW
        let fW ← fs.mapM fun f => `($f $w)
        let f'W1 ← fs'.mapM fun f => `(($f $w $dw).1)
        let f'W2 ← fs'.mapM fun f => `(($f $w $dw).2)
        let eqs ← named.mapM fun x => do
          if scalarArg x then `(Lean.Parser.Tactic.rwRule| (HasTan.of_hasFwdFDeriv $(hfs[idx x]!) $w $dw).1)
          else `(Lean.Parser.Tactic.rwRule| (HasTan.of_hasFwdFDeriv_tensor $(hfs[idx x]!) $w $dw).1)
        let holes : Array Term := #[← `(_), ← `(_)]
        let fsT : Array Term := fs.map fun x => (x : Term)
        let fs'T : Array Term := fs'.map fun x => (x : Term)
        let hfsT : Array Term := hfs.map fun x => (x : Term)
        let kfwd ← `(Kernel.fwd $kS $paS $baS $rulesS $actsS)
        let paramsAtW ← tupleStx (← pEntries.mapM fun e => at_ w e)
        let viewsAtW ← tupleStx (← bEntries.mapM fun e => do `(AnyBuf.view $(← at_ w e)))
        let psW0 ← `(($paramsAtW : Env $RS (Kernel.sig $kS).params))
        let vsW0 ← `(($viewsAtW : Bufs $RS (Kernel.sig $kS).bufs))
        let hsW ← match smooth? with
          | none => smoothAt psW0 vsW0
          | some sm => do
            -- the user's proof, at the arguments of `foo`; then as a function of the named arguments
            let ps0 ← tupleStx (← pEntries.mapM fun e => exprToSyntax e)
            let vs0 ← tupleStx (← bEntries.mapM fun e => do `(AnyBuf.view $(← exprToSyntax e)))
            let ty ← elabType (← `(Kernel.Smooth (R := $RS) $kS ($ps0 : Env $RS (Kernel.sig $kS).params)
              ($vs0 : Bufs $RS (Kernel.sig $kS).bufs) $gdimsS $paS $baS $rulesS $actsS))
            let e ← withoutErrToSorry (elabTermEnsuringType sm ty)
            synthesizeSyntheticMVarsNoPostponing
            let SM ← exprToSyntax (← mkLambdaFVars named (← instantiateMVars e))
            `($SM $fW*)
        let mut tacs : Array (TSyntax `tactic) := #[]
        tacs := tacs.push (← `(tactic| let := NumLeanAD.rclikeOfOps $RS))
        tacs := tacs.push (← `(tactic| intro $V:ident $holes* $fsT* $fs'T* $hfsT*))
        tacs := tacs.push (← `(tactic|
          have hp : ∀ $w $dw : $V, (VMap.ofMask (maskOf $paS) (Kernel.sig $kS).params).Rel $w $dw
              (fun $q : $V => ($paramsQ : Env $RS (Kernel.sig $kS).params)) ($paramsW : Env $RS (Kernel.sig $kern).params) := fun $w $dw => $hp))
        tacs := tacs.push (← `(tactic|
          have hb : ∀ $w $dw : $V, (VMap.ofMask (maskOf $baS) (Kernel.sig $kS).bufs).BufsRel $w $dw
              (fun $q : $V => ($(← tupleStx vsQ) : Bufs $RS (Kernel.sig $kS).bufs)) ($(← tupleStx vsW) : Bufs $RS (Kernel.sig $kern).bufs) :=
            fun $w $dw => $hb))
        tacs := tacs.push (← `(tactic| have hs := fun $w : $V => $hsW))
        if initNamed then
          tacs := tacs.push (← `(tactic| have h0 := $(hfs[idx init]!)))
        else
          tacs := tacs.push (← `(tactic|
            have h0 : NumLeanAD.HasFwdFDeriv $RS (fun _ : $V => $initS) (fun _ _ => ($initS, $zeroS)) :=
              NumLeanAD.hasFwdFDeriv_from_hasFDerivAt (df := fun _ => 0) (fun $w => hasFDerivAt_const _ $w)
                (fun _ _ => rfl)))
        tacs := tacs.push (← `(tactic|
          have h := Kernel.Lemmas.hasFwdFDeriv_run $kS $paS $baS $rulesS $actsS
            (fwd_rules_correct% : ∀ r ∈ $rulesS, PrimRule.Correct r)
            $(mkIdent (gen ++ `fwdKernel_closed))
            (params := fun $q : $V => ($paramsQ : Env $RS (Kernel.sig $kS).params))
            (ins := fun $q : $V => ($insQ : Ins $RS (Kernel.sig $kS).bufs))
            (params' := fun $w $dw : $V => ($paramsW : Env $RS (Kernel.sig $kern).params))
            (ins' := fun $w $dw : $V => ($insW : Ins $RS (Kernel.sig $kern).bufs))
            hp hb $gdimsS hs .here rfl (.there .here) rfl h0
            (fun $w => $H $fW*) (fun $w $dw => $I $fW* $f'W2*)))
        tacs := tacs.push (← `(tactic| refine NumLeanAD.hasFwdFDeriv_from_hasFwdFDeriv h ?_))
        tacs := tacs.push (← `(tactic| funext $w $dw))
        tacs := tacs.push (← `(tactic| show $FD $f'W1* $f'W2* = _))
        tacs := tacs.push (← `(tactic| rw [$eqs,*]))
        tacs := tacs.push (← `(tactic| rfl))
        let stage := kernel_fwd.stage.get (← getOptions)
        if stage < tacs.size then
          tacs := (tacs.extract 0 stage).push (← `(tactic| sorry))
        let proof ← `(by $[$tacs]*)
        let suffix := Name.mkSimple (argNames.foldl (fun s a => s ++ a.toString) "arg_")
        let ruleName := foo ++ suffix ++ `HasFwdFDeriv_rule
        withTheReader Core.Context (fun c => { c with maxHeartbeats := kernel_fwd.heartbeats.get c.options * 1000 }) <| withCurrHeartbeats do
          addThm ruleName (others ++ zs ++ hyps) stmt proof
            s!"The `HasFwdFDeriv` rule of the launch `{foo}` in `{namedNames.toList}` (`kernel_fwd`): the \
              derivative is one launch, `{fwdName}`."
        addRule ruleName ``NumLeanAD.HasFwdFDeriv foo
        -- reverse mode, for one tensor argument that the program reads at the work item's own index
        if rev then
          let n := named.size
          unless n ≤ 4 do throwError "kernel_rev: {n} named arguments; one to four are supported"
          if initNamed then
            throwError "kernel_rev: a named argument that is the initial output of the launch is not supported yet"
          let isTensor (x : Lean.Expr) : Bool := !scalarArg x
          let Ts ← named.mapM fun x => inferType x
          for x in named, T in Ts do
            if isTensor x then
              unless ← isDefEq T (← inferType init) do
                throwError "kernel_rev: the named tensor `{x}` and the output of the launch must be tensors of \
                  the same size:{indentExpr T}{indentExpr (← inferType init)}"
          let TSs ← Ts.mapM exprToSyntax
          let outTS ← exprToSyntax (← inferType init)
          -- the tangent buffers of the derivative program, by position
          let tanMask : List Bool :=
            bEntries.toList.flatMap fun e => if (bufVar? e).isSome then [false, true] else [false]
          let actS : Term ← `(maskOf $(quote tanMask))
          let localName := gen ++ `fwdKernel_local
          if named.any isTensor then
            let actE ← instantiateMVars (← elabTerm actS none)
            unless ← evalBool (mkAppN (mkConst ``NumLean.KernelLang.Kernel.localAt) #[mkConst kernName, actE]) do
              throwError "kernel_rev: the program of {.ofConstName foo} does not read its named tensors at the index \
                of the work item only (`gid * l + lid`; `gid` when a group has one work item), or it does not \
                store at it, or it has shared arrays (`Kernel.localAt` of its derivative program). Reverse mode of \
                a work-group program covers the own-index access pattern; a kernel that reads other entries (a \
                stencil, a gather through a table) is written as an access pattern and a local function \
                (`PatternKernel`), and differentiated by `kernel_rev foo in x (computes := h)`"
            addTheorem localName #[] (← `(Kernel.localAt $kern $actS = true)) (← `(by kernel_rfl))
              s!"The derivative program of `{foo}` reads its tangent buffers at the work item's own index only \
                (`kernel_rev`)."
          let iI := mkIdent `i
          let hiI := mkIdent `hi
          let dDecls ← named.mapM fun x => do
            return ((← x.fvarId!.getUserName).appendBefore "d", (← inferType x))
          let locNameOf (j : Nat) : Name := gen ++ Name.mkSimple s!"fwdDeriv_local_{argNames[j]!}"
          -- for every named tensor: the tangent of an entry depends on its direction at that entry only
          for j in [0:n] do
            let x := named[j]!
            if isTensor x then
              withLocalDeclsDND dDecls fun ds => withLocalDeclD `d' Ts[j]! fun d' => do
                let ds' := ds.set! j d'
                let tan (dv : Array Lean.Expr) (y : Lean.Expr) : Lean.Expr := dv[idx y]!
                let FDat (dv : Array Lean.Expr) : TermElabM Term :=
                  exprToSyntax (mkAppN (mkConst fwdName lvls) (xs ++ dv))
                let indepAt (dv : Array Lean.Expr) : TermElabM Term :=
                  exprToSyntax (mkAppN (mkConst indepName lvls) (xs ++ dv))
                let insAt (dv : Array Lean.Expr) : TermElabM Term := do
                  let mut bs : Array Term := #[]
                  for e in bEntries do
                    bs := bs.push (← exprToSyntax e)
                    if let some y := bufVar? e then bs := bs.push (← exprToSyntax (e.replaceFVar y (tan dv y)))
                  tupleStx bs
                let paramsAt (dv : Array Lean.Expr) : TermElabM Term := do
                  let mut ps : Array Term := #[]
                  for e in pEntries do
                    ps := ps.push (← exprToSyntax e)
                    if isNamed e then ps := ps.push (← exprToSyntax (tan dv e))
                  tupleStx ps
                let mut agree : Term ← `(Bufs.AgreeAt.nilL (R := $RS) ($iI).val)
                for e in bEntries.reverse do
                  if let some y := bufVar? e then
                    if y == x then
                      agree ← `(Bufs.AgreeAt.cons_atL $agree
                        (AnyBuf.view $(← exprToSyntax (e.replaceFVar y ds[j]!)))
                        (AnyBuf.view $(← exprToSyntax (e.replaceFVar y d'))) rfl rfl
                        ((AnyBuf.Lemmas.read_ofTensor _ $iI).trans
                          (($hiI).trans (AnyBuf.Lemmas.read_ofTensor _ $iI).symm)))
                    else
                      agree ← `(Bufs.AgreeAt.cons_sameL $agree true
                        (AnyBuf.view $(← exprToSyntax (e.replaceFVar y (tan ds y)))))
                  agree ← `(Bufs.AgreeAt.cons_sameL $agree false (AnyBuf.view $(← exprToSyntax e)))
                let dS ← exprToSyntax ds[j]!
                let d'S ← exprToSyntax d'
                addThm (locNameOf j) (xs ++ ds ++ #[d'])
                  (← `(∀ ($iI : Fin $mS), $dS[$iI] = $d'S[$iI] → ($(← FDat ds)).2[$iI] = ($(← FDat ds')).2[$iI]))
                  (← `(by
                    intro $iI:ident $hiI:ident
                    have hag := $agree
                    exact Kernel.Lemmas.runAll_snd_local $kern $actS $(mkIdent localName) (by kernel_rfl)
                      ($(← paramsAt ds) : Env $RS (Kernel.sig $kern).params)
                      ($(← insAt ds) : Ins $RS (Kernel.sig $kern).bufs)
                      ($(← insAt ds') : Ins $RS (Kernel.sig $kern).bufs) $gdimsS $initS $initS $zeroS $zeroS
                      $(← indepAt ds) $(← indepAt ds') $iI hag.size hag.dims hag.inact hag.own rfl))
                  s!"The entry `i` of the tangent of `{foo}` depends on the direction of `{argNames[j]!}` at \
                    the entry `i` only (`kernel_rev`)."
          -- the program: the value, and for every argument its pullback: for a tensor, one launch of the
          -- derivative program with the cotangent in the place of its tangent; for a scalar, the tangent in the
          -- direction `1` and a dot product
          let revName := gen ++ `revDeriv
          let wI := mkIdent `w
          let fooApp ← exprToSyntax (mkAppN (mkConst foo lvls) xs)
          let fooFD ← exprToSyntax (mkAppN (mkConst fwdName lvls) xs)
          let mut gs : Array Term := #[]
          for j in [0:n] do
            let mut ts : Array Term := #[]
            for k in [0:n] do
              if k == j then
                ts := ts.push (← if isTensor named[j]! then pure (wI : Term) else `((1 : $(TSs[k]!))))
              else ts := ts.push (← `((0 : $(TSs[k]!))))
            let fd ← `(($fooFD $ts*).2)
            gs := gs.push (← if isTensor named[j]! then pure fd else `(NumLean.Tensor.dot $fd $wI))
          let revVal ← elabTerm (← `(($fooApp, fun ($wI : $outTS) => $(← nestedTuple gs)))) none
          synthesizeSyntheticMVarsNoPostponing
          addDefinition revName xs (← instantiateMVars revVal)
            s!"The reverse derivative of the launch `{foo}` in `{namedNames.toList}` (`kernel_rev`): the value, and \
              the pullback. For a tensor argument it is one launch of the derivative program with the cotangent in \
              the place of its tangent (the derivative is diagonal in it); for a scalar argument, the tangent in \
              the direction `1` and a dot product." (inline := false)
          -- the uncurried theorem
          let pI := mkIdent `p
          let dpI := mkIdent `dp
          let D ← nestedProd TSs
          let projs ← nestedProjs pI n
          let dprojs ← nestedProjs dpI n
          let RDc ← exprToSyntax (← mkLambdaFVars named (mkAppN (mkConst revName lvls) xs))
          let FDc ← withLocalDeclsDND dDecls fun ds => do
            exprToSyntax (← mkLambdaFVars (named ++ ds) (mkAppN (mkConst fwdName lvls) (xs ++ ds)))
          let Fu ← `(fun ($pI : $D) => $F $projs*)
          let RDu ← `(fun ($pI : $D) => $RDc $projs*)
          let FDu ← `(fun ($pI : $D) ($dpI : $D) => $FDc $projs* $dprojs*)
          let fwdRule ← exprToSyntax (mkAppN (mkConst ruleName lvls) (others ++ zs ++ hyps))
          -- the projections as continuous linear maps
          -- (with their types written out: the unifier does not find a map from the function it is)
          let restProd (k : Nat) : TermElabM Term := nestedProd (TSs.extract k n)
          let sndC (k : Nat) : TermElabM Term := do
            `(ContinuousLinearMap.snd $RS $(TSs[k]!) $(← restProd (k + 1)))
          let fstC (k : Nat) : TermElabM Term := do
            `(ContinuousLinearMap.fst $RS $(TSs[k]!) $(← restProd (k + 1)))
          let clm (j : Nat) : TermElabM Term := do
            if n == 1 then `(ContinuousLinearMap.id $RS $(TSs[0]!))
            else
              let cnt := if j + 1 == n then n - 1 else j
              let mut chain : Option Term := none
              for k in [0:cnt] do
                let sk ← sndC k
                chain := some (← match chain with
                  | none => pure sk
                  | some c => `(($sk).comp $c))
              if j + 1 == n then pure chain.get!
              else
                let fj ← fstC j
                match chain with
                | none => pure fj
                | some c => `(($fj).comp $c)
          let hids := (List.range n).toArray.map fun j => mkIdent (Name.mkSimple s!"hid{j}")
          let mut utacs : Array (TSyntax `tactic) := #[]
          utacs := utacs.push (← `(tactic| let := NumLeanAD.rclikeOfOps $RS))
          for j in [0:n] do
            let c ← clm j
            utacs := utacs.push (← `(tactic|
              have $(hids[j]!) : NumLeanAD.HasFwdFDeriv $RS (fun ($pI : $D) => $(projs[j]!))
                  (fun ($pI : $D) ($dpI : $D) => ($(projs[j]!), $(dprojs[j]!))) :=
                NumLeanAD.hasFwdFDeriv_from_hasFDerivAt (df := fun _ => $c) (fun _ => ($c).hasFDerivAt)
                  (fun _ _ => rfl)))
          let unders ← (Array.replicate n ()).mapM fun _ => `(_)
          let hidsT : Array Term := hids.map fun h => (h : Term)
          -- without a stated type: against one, the functions of the rule are still unknown when its conclusion
          -- is unified, and the unifier unfolds the launches down to the semantics of the program
          utacs := utacs.push (← `(tactic| have hf := $fwdRule $unders* $hidsT*))
          -- the adjoint, argument by argument
          let hΛ := mkIdent `hΛ
          let mut lins : Array Term := #[(hΛ : Term)]
          for j in [0:n - 1] do
            lins := lins.push (← `(NumLeanAD.IsLinearMap.restrict_snd $(lins[j]!)))
          let base (j : Nat) (hl : Term) : TermElabM Term := do
            if isTensor named[j]! then
              let LOC ← withLocalDeclsDND dDecls fun ds => withLocalDeclD `d' Ts[j]! fun d' => do
                exprToSyntax (← mkLambdaFVars (named ++ ds ++ #[d'])
                  (mkAppN (mkConst (locNameOf j) lvls) (xs ++ ds ++ #[d'])))
              let vI := mkIdent `v
              let v'I := mkIdent `v'
              let mut emb : Array Term := #[]
              for k in [0:n] do
                emb := emb.push (← if k == j then pure (vI : Term) else `((0 : $(TSs[k]!))))
              `(NumLeanAD.hasAdjoint_of_local $hl (fun $vI $v'I $iI $hiI => $LOC $projs* $emb* $v'I $iI $hiI))
            else `(NumLeanAD.hasAdjoint_scalar_dot $hl)
          let mut adj ← base (n - 1) lins[n - 1]!
          for j in (List.range (n - 1)).reverse do
            adj ← `(NumLeanAD.HasAdjoint.prod_parts $(lins[j]!)
              $(← base j (← `(NumLeanAD.IsLinearMap.restrict_fst $(lins[j]!)))) $adj)
          utacs := utacs.push (← `(tactic|
            refine NumLeanAD.hasRevFDeriv_from_hasRevFDeriv
              (NumLeanAD.hasRevFDeriv_of_hasAdjoint hf (G := fun ($pI : $D) => ($RDu $pI).2)
                (fun $pI $hΛ => $adj)) ?_))
          utacs := utacs.push (← `(tactic| funext $pI))
          utacs := utacs.push (← `(tactic| rfl))
          let uncName := foo ++ suffix ++ `HasRevFDeriv_uncurried
          withTheReader Core.Context (fun c => { c with maxHeartbeats := kernel_fwd.heartbeats.get c.options * 1000 }) <|
              withCurrHeartbeats do
            addThm uncName (others ++ zs ++ hyps)
              (← `(letI := NumLeanAD.rclikeOfOps $RS
                NumLeanAD.HasRevFDeriv $RS $Fu $RDu))
              (← `(by $[$utacs]*))
              s!"`{revName}` is the reverse derivative of `{foo}` uncurried over `{namedNames.toList}` \
                (`kernel_rev`)."
          let unc ← exprToSyntax (mkAppN (mkConst uncName lvls) (others ++ zs ++ hyps))
          -- the rules, in the shape of `autodiff`'s: the argument derivatives, the call of `foo.revDeriv`, the
          -- pullback that peels the cotangent and accumulates
          let wv := mkIdent `w
          let dF := mkIdent `dF
          let dw := mkIdent `dw
          let dvI := mkIdent `dv
          let dfs := argNames.map fun a => mkIdent (a.appendAfter "pb")
          let packed (j : Nat) : Ident := if j + 1 == n then das[j]! else mkIdent (Name.mkSimple s!"drest{j}")
          let subscripts : Array String := #["₁", "₂", "₃", "₄"]
          for update in [false, true] do
            let rel : Name := if update then ``NumLeanAD.HasRevFDerivUpdate else ``NumLeanAD.HasRevFDeriv
            let relS := mkIdent rel
            let mut pb : Term := dvI
            for j in (List.range n).reverse do
              pb ← if j == 0 && !update then `(let $dvI := $(dfs[j]!) $(das[j]!); $pb)
                else `(let $dvI := $(dfs[j]!) $(das[j]!) $dvI; $pb)
            if n == 1 then
              pb ← `(let $(das[0]!) := $dF $dw; $pb)
            else
              for j in (List.range (n - 1)).reverse do
                let src ← if j == 0 then `($dF $dw) else pure (packed j : Term)
                pb ← `(let' ($(das[j]!), $(packed (j + 1))) := $src; $pb)
            let mut body ← if update then `(($wv, fun $dw $dvI => $pb)) else `(($wv, fun $dw => $pb))
            body ← `(let' ($wv, $dF) := $RDc $as*; $body)
            for j in (List.range n).reverse do
              body ← `(let' ($(as[j]!), $(dfs[j]!)) := $(fs'[j]!) $v; $body)
            let mut rbs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
            rbs := rbs.push (← `(bracketedBinder| {$V : Type}))
            rbs := rbs.push (← `(bracketedBinder| [NormedAddCommGroup $V]))
            rbs := rbs.push (← `(bracketedBinder| [NormedSpace $RS $V]))
            rbs := rbs.push (← `(bracketedBinder| [Inner $RS $V]))
            rbs := rbs.push (← `(bracketedBinder| [NumLean.AdjointSpace $RS $V]))
            for j in [0:n] do
              rbs := rbs.push (← `(bracketedBinder| ($(fs[j]!) : $V → $(TSs[j]!))))
            rbs := rbs.push (← `(bracketedBinder| {$fs'*}))
            for j in [0:n] do
              let premRel := if update || j > 0 then mkIdent ``NumLeanAD.HasRevFDerivUpdate
                else mkIdent ``NumLeanAD.HasRevFDeriv
              rbs := rbs.push (← `(bracketedBinder| ($(hfs[j]!) : $premRel $RS $(fs[j]!) $(fs'[j]!))))
            let lem := mkIdent (((`NumLeanAD.Autodiff).str rel.getString!).str
              s!"fn_rule_of_uncurried{subscripts[n - 1]!}")
            let rname := foo ++ suffix ++ (if update then `HasRevFDerivUpdate_rule else `HasRevFDeriv_rule)
            let hfsT' : Array Term := hfs.map fun x => (x : Term)
            addThm rname (others ++ zs ++ hyps)
              (← `(letI := NumLeanAD.rclikeOfOps $RS
                ∀ $rbs*, $relS $RS (fun $v => $F $apps*) (fun $v => $body)))
              (← `(by
                let := NumLeanAD.rclikeOfOps $RS
                intro $V:ident _ _ _ _ $fsT* $fs'T* $hfsT*
                exact $lem (F := $F) $unc $hfsT'*))
              s!"The `{rel.getString!}` rule of the launch `{foo}` in `{namedNames.toList}` (`kernel_rev`): the \
                pullback is `{revName}`."
            addRule rname rel foo

/-- `(assuming := (h : P) …)`: hypotheses on the arguments that are not differentiated, under which the launch has
its derivative. They are binders of the rule (the engine finds them in the context of the caller), never of the
programs. -/
syntax kernelFwdAssuming := atomic(" (" &"assuming" " := ") (ppSpace bracketedBinder)* ")"

/-- `(smooth := proof)`: the proof of `Kernel.Smooth` of the launch at the arguments of the function, for every
value of the named arguments; it may use the hypotheses of `(assuming := …)`. For a program that the checks do
not pass: a division or a square root at a differentiated operand. -/
syntax kernelFwdSmooth := atomic(" (" &"smooth" " := ") term ")"

/-- `kernel_fwd foo in x y`: the launch `foo` as a primitive of NumLeanAD in the arguments `x`, `y`
(`Fwd/Command.lean`). -/
syntax (name := kernelFwdCmd) "kernel_fwd " ident " in " ident+ (kernelFwdAssuming)? (kernelFwdSmooth)? : command

@[command_elab kernelFwdCmd] def elabKernelFwdCmd : CommandElab := fun stx => do
  match stx with
  | `(kernel_fwd $foo:ident in $args:ident* $[$a?:kernelFwdAssuming]? $[$s?:kernelFwdSmooth]?) =>
    let assumed ← match a? with
      | some a => match a with
        | `(kernelFwdAssuming| (assuming := $bs*)) => pure bs
        | _ => throwUnsupportedSyntax
      | none => pure #[]
    let smooth? ← match s? with
      | some s => match s with
        | `(kernelFwdSmooth| (smooth := $t)) => pure (some t)
        | _ => throwUnsupportedSyntax
      | none => pure none
    liftTermElabM do
      let foo ← realizeGlobalConstNoOverloadWithInfo foo
      -- a failure leaves nothing declared (its messages stay)
      let env ← getEnv
      try elabKernelFwd foo (args.map (·.getId)) assumed smooth?
      catch e =>
        setEnv env
        throw e
  | _ => throwUnsupportedSyntax

/-- `kernel_rev foo in x`: as `kernel_fwd foo in x`, and also reverse mode: `foo.revDeriv` (the value and the
pullback) with its `HasRevFDeriv` and `HasRevFDerivUpdate` rules. A named argument is a tensor that the program
reads at the work item's own index (the own-index access pattern, checked on the derivative program by
`Kernel.localAt`), or a scalar parameter. The derivative is diagonal in such a tensor, so the pullback is one
launch of the derivative program with the cotangent in the place of its tangent; for a scalar it is the tangent
in the direction `1` and a dot product. -/
syntax (name := kernelRevCmd) "kernel_rev " ident " in " ident+ (kernelFwdAssuming)? (kernelFwdSmooth)? : command

@[command_elab kernelRevCmd] def elabKernelRevCmd : CommandElab := fun stx => do
  match stx with
  | `(kernel_rev $foo:ident in $args:ident* $[$a?:kernelFwdAssuming]? $[$s?:kernelFwdSmooth]?) =>
    let assumed ← match a? with
      | some a => match a with
        | `(kernelFwdAssuming| (assuming := $bs*)) => pure bs
        | _ => throwUnsupportedSyntax
      | none => pure #[]
    let smooth? ← match s? with
      | some s => match s with
        | `(kernelFwdSmooth| (smooth := $t)) => pure (some t)
        | _ => throwUnsupportedSyntax
      | none => pure none
    liftTermElabM do
      let foo ← realizeGlobalConstNoOverloadWithInfo foo
      -- a failure leaves nothing declared (its messages stay)
      let env ← getEnv
      try elabKernelFwd foo (args.map (·.getId)) assumed smooth? (rev := true)
      catch e =>
        setEnv env
        throw e
  | _ => throwUnsupportedSyntax

end NumLean.KernelLang.FwdCommand
