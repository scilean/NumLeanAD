/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.Command
public meta import NumLeanADKernel.Fwd.Command
public import NumLeanADKernel.Rev.PatternRev
public meta import NumLeanADKernel.Rev.PatternRev
public import NumLeanADKernel.Rev.PatternTape
public meta import NumLeanADKernel.Rev.PatternTape
public import NumLeanADKernel.Rev.PatternOne
public meta import NumLeanADKernel.Rev.PatternOne
public import NumLeanADKernel.Rev.PatternDirect
public meta import NumLeanADKernel.Rev.PatternDirect
public import NumLeanADKernel.Rev.PatternConditions
public meta import NumLeanADKernel.Rev.PatternConditions

/-!
# `kernel_fwd` and `kernel_rev` for a launch through access patterns

For a function that is the forward launch of a pattern kernel (`Rev/Pattern.lean`),

```lean
def foo (t : Table) (colB … : AnyBuf R .int) (x : R^[t.n]) (val : R^[t.m * 3]) : R^[t.m] :=
  K.run ((t.m : Int), …) (colB, …) (↑x, ↑val, ()) (Fin t.m) (Fin t.m)
```

the inputs of the launch are tensors over any index types, `(↑x, ↑val, ())`, one per pattern of `K`.

**`kernel_fwd foo in x val`** generates, for the named inputs (the others are constants):

* `foo.fwdRules`, `foo.fwdKernel_closed`, `foo.fwdKernel_smooth`: the rules of the primitives and the checks of
  the local function, by evaluation;
* `foo.fwdDeriv … dx dval : W × W`: the value, and the tangent: **one launch of the tangent program**
  (`PatternKernel.tanRun`);
* `foo.arg_xval.HasFwdFDeriv_rule`: the `@[data_synth]` rule.

**`kernel_rev foo in x val (computes := hx, hval)`** does the same and then, with one proof per named input that
its pattern computes a relation with its transpose at the arguments of `foo`
(`h : ∀ i od, (K.patAt a).Computes r (fun i => (toFin i).val) (fun j => (toFin j).val) (K.bctx params … i od)`,
in the order of the named arguments):

* `foo.revDeriv … : W × (W → X × Val)`: the value, and the pullback: **launch A once** (the slot buffer), then
  **launch B once per named input**, from zero (`PatternKernel.slotBuf`, `PatternKernel.gather`). For a named
  input whose slots are its entries in order and which has all the slots of the kernel (the own index, a row of
  the item: `AccessPattern.Direct`, checked by evaluation), there is no launch B: the slot buffer is the
  cotangent (`PatternKernel.ofSlots`, `Rev/PatternDirect.lean`);
* `foo.pullbackInto … w dx dval`: the same launches with launch B storing into the buffers of `dx`, `dval`;
* `foo.arg_xval.HasRevFDeriv_uncurried`, `foo.arg_xval.HasRevFDerivUpdate_inPlace`: the theorems, on the product
  of the named inputs;
* `foo.arg_xval.HasRevFDeriv_rule`, `foo.arg_xval.HasRevFDerivUpdate_rule`: the `@[data_synth]` rules.

**A local function that does not pass `PatternKernel.smoothCheck`** (a division by a slot value, `sqrt`, `log`,
…): the rules take the conditions of its operations as premises, `(hsmooth₁ : ∀ v : R, v ≠ 0) …`, which the
engine leaves to its discharger. They are read off the program (`smoothConditions`,
`Rev/PatternConditions.lean`), at every value of the reads, and `foo.fwdKernel_smooth` is then the proof of
smoothness from them. `(assuming := (h : P) …)` adds hypotheses on the other arguments, and
`(smooth := proof)` gives the proof of `K.SmoothRun rules allActive params bufs xs I` at the arguments of `foo`
instead, for a local function that is smooth under a condition that is not a condition on its operations at
every value of the reads.

These are second elaborators of the syntax of `kernel_fwd` and `kernel_rev` (`Fwd/Command.lean`), which they
leave to the first ones when `foo` is not a `PatternKernel.run`.
-/

public meta section

open Lean Meta Elab Term Command

namespace NumLean.KernelLang.FwdCommand

open NumLeanAD.Autodiff (addTheorem addDefinition addRule nestedTuple nestedProd nestedProjs)

/-- `(computes := h₁, h₂, …)`: for every named argument, in their order, the proof that its pattern computes a
relation with its transpose (`AccessPattern.Computes`), at the arguments of the function, for every item and
every extents of a launch. -/
syntax kernelRevComputes := atomic(" (" &"computes" " := ") term,+ ")"

/-- `(adjoint := auto | tape | slots | one)`: how the pullback is computed (the module docstring). -/
syntax kernelRevAdjoint := atomic(" (" &"adjoint" " := ") ident ")"

/-- `kernel_rev foo in x y (computes := hx, hy)`: reverse mode of the launch `foo` of a pattern kernel
(`PatternKernel.run`) in the tensors `x`, `y` that it reads through its access patterns: `foo.revDeriv` (the
value, and the pullback: launch A and one launch B per named input), `foo.pullbackInto` (launch B in place),
their theorems and the rules (`Rev/PatternCommand.lean`). -/
syntax (name := kernelRevPatCmd) "kernel_rev " ident " in " ident+ kernelRevComputes (kernelFwdAssuming)?
  (kernelFwdSmooth)? (kernelRevAdjoint)? : command

/-- Whether the body of the definition `foo` is a launch of a pattern kernel. -/
def isPatternLaunch (foo : Name) : MetaM Bool := do
  let some (.defnInfo info) := (← getEnv).find? foo | return false
  forallTelescope info.type fun xs _ => do
    return (info.value.beta xs).isAppOf ``NumLean.KernelLang.PatternKernel.run

set_option maxRecDepth 8000 in
/-- `kernel_fwd foo in x y` for a launch of a pattern kernel, and with `rev` also reverse mode. -/
def elabKernelPattern (foo : Name) (namedNames : Array Name) (computes : Array Term)
    (assumed : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]) (smooth? : Option Term := none)
    (rev : Bool := false) (adjoint? : Option Name := none) : TermElabM Unit := do
  let cmd := if rev then "kernel_rev" else "kernel_fwd"
  let info ← getConstInfoDefn foo
  let lvls := info.levelParams.map Level.param
  forallTelescope info.type fun xs _ => do
    let body := (info.value.instantiateLevelParams info.levelParams lvls).beta xs
    unless body.isAppOf ``NumLean.KernelLang.PatternKernel.run && body.getAppNumArgs == 24 do
      throwError "{cmd}: the body of {.ofConstName foo} is not an application of `PatternKernel.run` (the \
        forward launch of a kernel given as access patterns and a local function):{indentExpr body}"
    let args := body.getAppArgs
    let R := args[0]!
    let Rs := args[1]!
    let K := args[8]!
    let params := args[9]!
    let bufs := args[10]!
    let xsT := args[11]!
    let I := args[12]!
    let O := args[18]!
    let hout := args[21]!
    -- the named arguments
    let userNames ← xs.mapM (·.fvarId!.getUserName)
    for n in namedNames do
      unless userNames.contains n do throwError "{cmd}: {.ofConstName foo} has no argument `{n}`"
    let isNamed (x : Lean.Expr) : Bool := x.isFVar && xs.contains x &&
      namedNames.contains (userNames[xs.idxOf? x |>.getD 0]!)
    let named := xs.filter isNamed
    let others := xs.filter (!isNamed ·)
    if named.isEmpty then throwError "{cmd}: no named argument"
    let dep (e : Lean.Expr) : Bool := e.hasAnyFVar fun f => named.any (·.fvarId! == f)
    for (e, what) in [(K, "the kernel"), (params, "the parameters"), (bufs, "the buffers"),
        (I, "the index type of the items"), (O, "the index type of the outputs")] do
      if dep e then
        throwError "{cmd}: {what} of the launch depends on a named argument:{indentExpr e}\n\
          a pattern kernel is differentiated in the tensors that it reads through its patterns only"
    for y in others do
      if dep (← inferType y) then throwError "{cmd}: the binder `{y}` depends on a named argument"
    -- the inputs of the launch: `↑t` each
    let entries ← tupleEntries xsT
    let nPats := (← listEntries (← mkAppM ``NumLean.KernelLang.PatternKernel.xTys #[K])).size
    unless entries.size == nPats do
      throwError "{cmd}: the inputs of the launch are not a literal tuple with one entry per pattern of the \
        kernel ({nPats}):{indentExpr xsT}"
    let mut tens : Array Lean.Expr := #[]
    for e in entries do
      unless e.isAppOf ``NumLean.KernelLang.AnyBuf.ofTensor do
        throwError "{cmd}: an input of the launch is not `↑t` for a tensor `t`:{indentExpr e}"
      let t := e.appArg!
      if dep t && !isNamed t then
        throwError "{cmd}: an input of the launch depends on a named argument and is not one:{indentExpr t}"
      tens := tens.push t
    for x in named do
      unless tens.contains x do
        throwError "{cmd}: the named argument `{x}` is not an input of the launch (a tensor that it reads \
          through a pattern)"
      unless (tens.filter (· == x)).size == 1 do
        throwError "{cmd}: the named argument `{x}` is several inputs of the launch"
    let posOf (x : Lean.Expr) : Nat := tens.idxOf? x |>.getD 0
    let idx (x : Lean.Expr) : Nat := named.idxOf? x |>.getD 0
    let n := named.size
    if rev then
      unless n ≤ 4 do throwError "kernel_rev: {n} named arguments; one to four are supported"
      unless computes.size == n do
        throwError "kernel_rev: {computes.size} proofs with `(computes := …)` for {n} named arguments; one per \
          named argument, in the order of the named arguments {(← named.mapM (·.fvarId!.getUserName)).toList}"
    if (← getEnv).contains (foo ++ `fwdRules) then
      throwError "{cmd}: {.ofConstName foo} is differentiated already (`{foo ++ `fwdRules}` exists); \
        `kernel_rev` does what `kernel_fwd` does, and one launch is differentiated in one choice of its inputs \
        (define the launch again for another choice)"
    let RS ← exprToSyntax R
    let RsS ← exprToSyntax Rs
    let KS ← exprToSyntax K
    let paramsS ← exprToSyntax params
    let bufsS ← exprToSyntax bufs
    let xsS ← exprToSyntax xsT
    let IS ← exprToSyntax I
    let OS ← exprToSyntax O
    let houtS ← exprToSyntax hout
    let tenTyS ← tens.mapM fun t => do exprToSyntax (← inferType t)
    let argNames ← named.mapM (·.fvarId!.getUserName)
    -- the rules of the primitives, as a constant
    let rules ← instantiateMVars (← elabTerm (← `(fwd_rules%)) none)
    let rulesName := foo ++ `fwdRules
    let decl ← mkDefinitionValInferringUnsafe rulesName [] (← inferType rules) rules
      (.regular (getMaxHeight (← getEnv) rules + 1))
    addAndCompile (.defnDecl decl)
    addDocStringCore rulesName s!"The derivative rules of the primitives known at `{cmd} {foo}`."
    let rulesS : Term := mkIdent rulesName
    -- the checks of the local function
    let closedName := foo ++ `fwdKernel_closed
    try
      addTheorem closedName others (← `(PatternKernel.closed $KS $rulesS allActive = true)) (← `(by rfl))
        s!"The choice of the active locals of the local function of `{foo}` is closed (`{cmd}`)."
    catch _ =>
      throwError "{cmd}: the local function of the kernel of {.ofConstName foo} does not pass \
        `PatternKernel.closed` (with every local active): it assigns a value that is differentiated to a local \
        of a type without a tangent"
    let closedS ← exprToSyntax (mkAppN (mkConst closedName lvls) others)
    let smoothName := foo ++ `fwdKernel_smooth
    -- the conditions of the operations of the local function, when it does not pass the check: premises of the
    -- rules (`Rev/PatternConditions.lean`)
    let mut conds : Array Lean.Expr := #[]
    let mut byConds := false
    if smooth?.isNone then
      let saved ← saveState
      try
        addTheorem smoothName others (← `(PatternKernel.smoothCheck $KS $rulesS allActive = true)) (← `(by rfl))
          s!"The local function of `{foo}` meets no point without a derivative, by the check of the program \
            (`{cmd}`)."
      catch _ =>
        saved.restore
        let thm ← elabTerm (← `(PatternKernel.Lemmas.smoothRun_of_smoothAt (R := $RS) $KS $rulesS allActive
          $paramsS $bufsS)) none
        synthesizeSyntheticMVarsNoPostponing
        let P := (← whnf (← instantiateMVars (← inferType thm))).bindingDomain!
        let (cs, proof) ←
          try NumLeanADKernel.SmoothConditions.smoothConditions P
          catch ex =>
            throwError "{cmd}: the local function of the kernel of {.ofConstName foo} does not pass \
              `PatternKernel.smoothCheck` (an operation at a differentiated operand may have no derivative: a \
              division, a square root, a comparison), and its conditions could not be read off the program:\
              {indentD ex.toMessageData}\nState the condition with `(assuming := (h : …))` and give the proof of \
              `PatternKernel.SmoothRun …` with `(smooth := …)`"
        conds := cs
        byConds := true
        let type ← instantiateMVars (← mkForallFVars others (← inferType proof))
        let value ← instantiateMVars (← mkLambdaFVars others proof)
        if type.hasFVar || value.hasFVar || type.hasMVar || value.hasMVar then
          throwError "{cmd}: the conditions of the local function of {.ofConstName foo} depend on a named \
            argument:{indentExpr type}"
        addDecl (.thmDecl { name := smoothName, levelParams := info.levelParams, type, value })
        addDocStringCore smoothName s!"The local function of `{foo}` meets no point without a derivative at any \
          slot values, under the conditions of its operations (`{cmd}`, `smoothConditions`): the premises of \
          the rules of `{foo}`."
    -- the forward derivative: the value and one launch of the tangent program
    let fwdName := foo ++ `fwdDeriv
    let fooApp ← exprToSyntax (mkAppN (mkConst foo lvls) xs)
    let dDecls ← named.mapM fun x => do return ((← x.fvarId!.getUserName).appendBefore "d", (← inferType x))
    withLocalDeclsDND dDecls fun dxs => do
      let mut ds : Array Term := #[]
      for t in tens, T in tenTyS do
        if isNamed t then ds := ds.push (← `(AnyBuf.ofTensor $(← exprToSyntax dxs[idx t]!)))
        else ds := ds.push (← `(AnyBuf.ofTensor (0 : $T)))
      let value ← elabTerm (← `(($fooApp,
        PatternKernel.tanRun $KS $rulesS allActive $paramsS $bufsS $xsS
          ($(← tupleStx ds) : Ins $RS (PatternKernel.xTys $KS)) $IS $OS $houtS))) none
      synthesizeSyntheticMVarsNoPostponing
      addDefinition fwdName (xs ++ dxs) (← instantiateMVars value)
        s!"The forward derivative of the launch `{foo}` in `{namedNames.toList}` (`{cmd}`): the value, and one \
          launch of the tangent program." (inline := false)
    -- the theorems
    let classes ← [← `(NumLean.ToReal $RS), ← `(NumLean.LawfulROps $RS), ← `(NumLean.TensorRingOps $RsS $RS),
      ← `(NumLean.LawfulTensorRingOps $RsS $RS)].mapM pure
    withClasses classes fun zs => do
      elabBinders (assumed.map (·.raw)) fun hyps₀ =>
      withLocalDeclsDND (conds.mapIdx fun k ty => (Name.mkSimple s!"hsmooth{k + 1}", ty)) fun hsm => do
        let hyps := hyps₀ ++ hsm
        let V := mkIdent `V
        let v := mkIdent `v
        let dv := mkIdent `dv
        let w := mkIdent `w
        let dw := mkIdent `dw
        let q := mkIdent `q
        let fs := argNames.map fun a => mkIdent (a.appendAfter "f")
        let fs' := argNames.map fun a => mkIdent (a.appendAfter "f'")
        let hfs := argNames.map fun a => mkIdent (a.appendAfter "h")
        let as := argNames.map fun a => mkIdent (a.appendAfter "v")
        let das := argNames.map fun a => mkIdent (a.appendBefore "d")
        let F ← exprToSyntax (← mkLambdaFVars named (mkAppN (mkConst foo lvls) xs))
        let FD ← withLocalDeclsDND dDecls fun dxs => do
          exprToSyntax (← mkLambdaFVars (named ++ dxs) (mkAppN (mkConst fwdName lvls) (xs ++ dxs)))
        let TSs ← named.mapM fun x => do exprToSyntax (← inferType x)
        -- smoothness, as a function of the named arguments
        let SM : Term ← match smooth? with
          | none =>
            let unders ← named.mapM fun _ => `(_)
            if !byConds then
              let sm ← exprToSyntax (mkAppN (mkConst smoothName lvls) others)
              `(fun $unders* => PatternKernel.Lemmas.smoothRun_of_check $KS $rulesS allActive $sm $paramsS $bufsS
                (_ : Ins $RS (PatternKernel.xTys $KS)) $IS)
            else
              let sm ← exprToSyntax (mkAppN (mkConst smoothName lvls) (others ++ hsm))
              `(fun $unders* => PatternKernel.Lemmas.smoothRun_of_smoothAt $KS $rulesS allActive $paramsS $bufsS
                $sm (_ : Ins $RS (PatternKernel.xTys $KS)) $IS)
          | some sm => do
            let ty ← elabType (← `(PatternKernel.SmoothRun (R := $RS) $KS $rulesS allActive $paramsS $bufsS $xsS $IS))
            let e ← withoutErrToSorry (elabTermEnsuringType sm ty)
            synthesizeSyntheticMVarsNoPostponing
            exprToSyntax (← mkLambdaFVars named (← instantiateMVars e))
        -- the statement of the forward rule
        let mut bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
        bs := bs.push (← `(bracketedBinder| {$V : Type}))
        bs := bs.push (← `(bracketedBinder| [NormedAddCommGroup $V]))
        bs := bs.push (← `(bracketedBinder| [NormedSpace $RS $V]))
        for j in [0:n] do
          bs := bs.push (← `(bracketedBinder| ($(fs[j]!) : $V → $(TSs[j]!))))
        bs := bs.push (← `(bracketedBinder| {$fs'*}))
        for j in [0:n] do
          bs := bs.push (← `(bracketedBinder| ($(hfs[j]!) : NumLeanAD.HasFwdFDeriv $RS $(fs[j]!) $(fs'[j]!))))
        let apps ← fs.mapM fun f => `($f $v)
        let mut outp ← `($FD $as* $das*)
        for j in (List.range n).reverse do
          outp ← `(let' ($(as[j]!), $(das[j]!)) := $(fs'[j]!) $v $dv; $outp)
        let stmt ← `(letI := NumLeanAD.rclikeOfOps $RS
          ∀ $bs*, NumLeanAD.HasFwdFDeriv $RS (fun $v => $F $apps*) (fun $v $dv => $outp))
        -- the inputs along the point `q`, and their tangents at `w` in the direction `dw`
        let mut xsQ : Array Term := #[]
        let mut dxsW : Array Term := #[]
        for t in tens, T in tenTyS do
          if isNamed t then
            xsQ := xsQ.push (← `(AnyBuf.ofTensor ($(fs[idx t]!) $q)))
            dxsW := dxsW.push (← `(AnyBuf.ofTensor ($(fs'[idx t]!) $w $dw).2))
          else
            xsQ := xsQ.push (← `(AnyBuf.ofTensor $(← exprToSyntax t)))
            dxsW := dxsW.push (← `(AnyBuf.ofTensor (0 : $T)))
        let mut hx : Term ← `(InsTan.nil (R := $RS) $w $dw)
        for t in tens.reverse do
          if isNamed t then
            hx ← `(InsTan.cons_tensor $hx (x := $(fs[idx t]!))
              (HasTan.of_hasFwdFDeriv_tensor $(hfs[idx t]!) $w $dw).2)
          else hx ← `(InsTan.cons_const $hx $(← exprToSyntax t))
        let fW ← fs.mapM fun f => `($f $w)
        let f'W1 ← fs'.mapM fun f => `(($f $w $dw).1)
        let f'W2 ← fs'.mapM fun f => `(($f $w $dw).2)
        let eqs ← named.mapM fun x =>
          `(Lean.Parser.Tactic.rwRule| (HasTan.of_hasFwdFDeriv_tensor $(hfs[idx x]!) $w $dw).1)
        let holes : Array Term := #[← `(_), ← `(_)]
        let fsT : Array Term := fs.map fun x => (x : Term)
        let fs'T : Array Term := fs'.map fun x => (x : Term)
        let hfsT : Array Term := hfs.map fun x => (x : Term)
        let mut tacs : Array (TSyntax `tactic) := #[]
        tacs := tacs.push (← `(tactic| let := NumLeanAD.rclikeOfOps $RS))
        tacs := tacs.push (← `(tactic| intro $V:ident $holes* $fsT* $fs'T* $hfsT*))
        tacs := tacs.push (← `(tactic|
          have hx : ∀ $w $dw : $V, InsTan (R := $RS) (Γ := PatternKernel.xTys $KS) $w $dw
              (fun $q : $V => ($(← tupleStx xsQ) : Ins $RS (PatternKernel.xTys $KS)))
              ($(← tupleStx dxsW) : Ins $RS (PatternKernel.xTys $KS)) := fun $w $dw => $hx))
        tacs := tacs.push (← `(tactic|
          have h := PatternKernel.Lemmas.hasFwdFDeriv_run $KS $rulesS allActive
            (fwd_rules_correct% : ∀ r ∈ $rulesS, PrimRule.Correct r) $closedS $paramsS $bufsS
            (xs := fun $q : $V => ($(← tupleStx xsQ) : Ins $RS (PatternKernel.xTys $KS)))
            (dxs := fun $w $dw : $V => ($(← tupleStx dxsW) : Ins $RS (PatternKernel.xTys $KS)))
            hx $IS $OS $houtS (fun $w : $V => $SM $fW*)))
        tacs := tacs.push (← `(tactic| refine NumLeanAD.hasFwdFDeriv_from_hasFwdFDeriv h ?_))
        tacs := tacs.push (← `(tactic| funext $w $dw))
        tacs := tacs.push (← `(tactic| show $FD $f'W1* $f'W2* = _))
        tacs := tacs.push (← `(tactic| rw [$eqs,*]))
        tacs := tacs.push (← `(tactic| rfl))
        let suffix := Name.mkSimple (argNames.foldl (fun s a => s ++ a.toString) "arg_")
        let ruleName := foo ++ suffix ++ `HasFwdFDeriv_rule
        addThm ruleName (others ++ zs ++ hyps) stmt (← `(by $[$tacs]*))
          s!"The `HasFwdFDeriv` rule of the launch `{foo}` in `{namedNames.toList}` (`{cmd}`): the derivative \
            is one launch of the tangent program, `{fwdName}`."
        addRule ruleName ``NumLeanAD.HasFwdFDeriv foo
        -- reverse mode
        if rev then
          let outTS ← exprToSyntax (← inferType body)
          -- the proofs that the patterns compute relations
          let iI := mkIdent `i
          let odI := mkIdent `od
          let mut hCs : Array Term := #[]
          for j in [0:n] do
            let x := named[j]!
            let a := posOf x
            let Jx ← exprToSyntax ((← whnfR (← inferType x)).getAppArgs[1]!)
            let hCty ← elabType (← `(∀ ($iI : Nat) ($odI : List Nat),
              AccessPattern.Computes (R := $RS) (PatternKernel.patAt $KS $(quote a))
                (_ : KernelLang.Rel $IS $Jx)
                (fun i : $IS => (NumLean.IndexType.toFin i).val) (fun j : $Jx => (NumLean.IndexType.toFin j).val)
                (PatternKernel.bctx $KS $paramsS (Ins.views (PatternKernel.bufs $KS) $bufsS) $iI $odI)))
            let hC ← withoutErrToSorry (elabTermEnsuringType computes[j]! hCty)
            synthesizeSyntheticMVarsNoPostponing
            let hC ← instantiateMVars hC
            if hC.hasMVar then
              throwError "kernel_rev: the proof given with `(computes := …)` for `{argNames[j]!}` does not \
                determine the relation:{indentExpr (← instantiateMVars hCty)}"
            if dep hC then
              throwError "kernel_rev: the proof given with `(computes := …)` for `{argNames[j]!}` depends on a \
                named argument"
            hCs := hCs.push (← exprToSyntax hC)
          -- the choice of the adjoint: the tape, when the local function is in the grammar of the transpose
          let tapeOkName := foo ++ `revTape_isSome
          -- the arguments that the kernel depends on
          let kArgs := others.filter fun y => K.containsFVar y.fvarId!
          let tapeOk ← do
            let saved ← saveState
            try
              addTheorem tapeOkName kArgs
                (← `((PatternKernel.tapeStmt $KS $rulesS allActive).isSome = true)) (← `(by rfl))
                s!"The local function of `{foo}` has a transpose (`PatternKernel.tapeStmt`, `kernel_rev`)."
              pure true
            catch _ =>
              saved.restore
              pure false
          -- the one launch, when the first extents of the outputs are those of the items
          let oneOk ← do
            let saved ← saveState
            try
              let e ← withoutErrToSorry (elabTerm (← `(PatternKernel.oneShapeOk $IS $OS (fun _ _ => rfl))) none)
              synthesizeSyntheticMVarsNoPostponing
              let e ← instantiateMVars e
              saved.restore
              pure !e.hasSyntheticSorry
            catch _ =>
              saved.restore
              pure false
          -- the costs, when the kernel is closed (`PatternKernel.adjointCosts`)
          let saS ← named.mapM fun x => `(AccessPattern.slots (PatternKernel.patAt $KS $(quote (posOf x))))
          let costs? : Option (List Nat) ← do
            try
              let e ← elabTerm (← `(PatternKernel.adjointCosts $KS $rulesS [$saS,*])) none
              synthesizeSyntheticMVarsNoPostponing
              let e ← instantiateMVars e
              if e.hasFVar || e.hasMVar then pure none else some <$> evalNatList e
            catch _ => pure none
          let mode : Name ← match adjoint? with
            | some `slots => pure `slots
            | some `tape =>
              if tapeOk then pure `tape
              else throwError "kernel_rev: `(adjoint := tape)`: the local function of the kernel of \
                {.ofConstName foo} has no transpose (`PatternKernel.tapeStmt` is `none`: a statement in its body, a \
                returned value that is not `vec(…)`, a call of a primitive in a `let`, or a vector operation or \
                `dot` at a differentiated operand)"
            | some `one =>
              if oneOk then pure `one
              else throwError "kernel_rev: `(adjoint := one)`: the first extents of the outputs of \
                {.ofConstName foo} are not those of its items (by `rfl`)"
            | some `auto | none =>
              let cands : List (Name × Nat) :=
                (if tapeOk then [(`tape, (costs?.getD []).getD 1 0)] else []) ++ [(`slots, (costs?.getD []).getD 0 0)]
                  ++ (if oneOk then [(`one, (costs?.getD []).getD 2 0)] else [])
              match costs? with
              | none => pure (if tapeOk then `tape else `slots)
              | some _ =>
                pure (cands.foldl (fun (best : Name × Nat) c => if c.2 < best.2 then c else best)
                  cands.head!).1
            | some n => throwError "kernel_rev: `(adjoint := {n})`: one of `auto`, `tape`, `slots`, `one`"
          let tapeName := foo ++ `revTape
          if mode == `tape then
            let st ← elabTerm (← `(Option.get (PatternKernel.tapeStmt $KS $rulesS allActive)
              $(← exprToSyntax (mkAppN (mkConst tapeOkName lvls) kArgs)))) none
            synthesizeSyntheticMVarsNoPostponing
            addDefinition tapeName kArgs (← instantiateMVars st)
              s!"The transpose of the local function of `{foo}` (`PatternKernel.tapeStmt`, `kernel_rev`): the program \
                of launch A by one reverse sweep with a tape." (inline := false)
          let tapeS : Term ← if mode == `tape then exprToSyntax (mkAppN (mkConst tapeName lvls) kArgs) else `(_)
          let hstS : Term ← if mode == `tape then
              `((Option.some_get $(← exprToSyntax (mkAppN (mkConst tapeOkName lvls) kArgs))).symm)
            else `(_)
          -- the programs: launch A once and launch B per named argument, or one launch per named argument
          let revName := foo ++ `revDeriv
          let intoName := foo ++ `pullbackInto
          let wI := mkIdent `w
          let AI := mkIdent `A
          -- a named argument whose slots are its entries in order, and which has all the slots: the slot buffer
          -- is its cotangent, and launch B is not run (`Rev/PatternDirect.lean`). Decided by evaluation.
          let hdS : Term ← `(⟨fun _ => rfl, fun _ _ => rfl⟩)
          let slotsAt (j : Nat) : TermElabM Term :=
            `((PatternKernel.ofSlots $KS $IS $AI _ : $(TSs[j]!)))
          let mut direct : Array Bool := #[]
          for j in [0:n] do
            let a := posOf named[j]!
            let ok ← if mode == `one then pure false else do
              let saved ← saveState
              try
                let hyp ← elabTerm (← `(
                  show AccessPattern.Direct (PatternKernel.patAt $KS $(quote a)) ∧
                      PatternKernel.slots $KS = AccessPattern.slots (PatternKernel.patAt $KS $(quote a)) ∧
                      PatternKernel.off $KS $(quote a) = 0 from ⟨$hdS, rfl, rfl⟩)) none
                let view ← elabTerm (← `(fun $AI => $(← slotsAt j))) none
                synthesizeSyntheticMVarsNoPostponing
                pure !((← instantiateMVars hyp).hasMVar || (← instantiateMVars view).hasMVar)
              catch _ => pure false
              finally saved.restore
            direct := direct.push ok
          let gatherAt (j : Nat) (d : Option Term) : TermElabM Term := do
            let a := posOf named[j]!
            if direct[j]! then
              match d with
              | none => slotsAt j
              | some d => `($d + $(← slotsAt j))
            else
            let d ← match d with
              | some d => pure d
              | none => `((0 : $(TSs[j]!)))
            if mode == `one then
              `(PatternKernel.pullOne $KS (PatternKernel.patAt $KS $(quote a)) (PatternKernel.off $KS $(quote a))
                $rulesS allActive $paramsS $bufsS $xsS $wI $d $IS)
            else
              `(PatternKernel.gather $KS (PatternKernel.patAt $KS $(quote a)) (PatternKernel.off $KS $(quote a))
                $paramsS $bufsS $AI $d)
          let launchA (w : Term) : TermElabM Term :=
            if mode == `tape then `(PatternKernel.slotBufTape $KS $tapeS $paramsS $bufsS $xsS $w $IS)
            else `(PatternKernel.slotBuf $KS $rulesS allActive $paramsS $bufsS $xsS $w $IS)
          let withA (body : Term) (w : Term) : TermElabM Term := do
            if mode == `one then pure body else `(let $AI := $(← launchA w); $body)
          let how : String := match mode with
            | `tape => "launch A by one reverse sweep of the local function with a tape (the cotangents of the \
                slots), then launch B (the transposed gather) of every named argument" ++
                (if direct.any id then "; no launch B for an argument whose slots are its entries in order \
                  (`PatternKernel.ofSlots`)" else "")
            | `one => "one launch per named argument, in which a source recomputes the cotangents of the slots \
                that read it"
            | _ => "launch A by one run of the forward derivative of the local function per slot (the cotangents \
                of the slots), then launch B (the transposed gather) of every named argument"
          let mut gs : Array Term := #[]
          for j in [0:n] do
            gs := gs.push (← gatherAt j none)
          let pbS ← withA (← nestedTuple gs) wI
          let revVal ← elabTerm (← `(($fooApp, fun ($wI : $outTS) => $pbS))) none
          synthesizeSyntheticMVarsNoPostponing
          addDefinition revName xs (← instantiateMVars revVal)
            s!"The reverse derivative of the launch `{foo}` in `{namedNames.toList}` (`kernel_rev`): the value, \
              and the pullback from zero: {how}." (inline := false)
          let intoVal ← withLocalDeclD `w (← inferType body) fun wE => withLocalDeclsDND dDecls fun dxs => do
            let mut gs : Array Term := #[]
            for j in [0:n] do
              gs := gs.push (← gatherAt j (some (← exprToSyntax dxs[j]!)))
            let e ← elabTerm (← `(let $wI := $(← exprToSyntax wE); $(← withA (← nestedTuple gs) wI))) none
            synthesizeSyntheticMVarsNoPostponing
            mkLambdaFVars (#[wE] ++ dxs) (← instantiateMVars e)
          addDefinition intoName xs intoVal
            s!"The pullback of the launch `{foo}` in `{namedNames.toList}`, accumulated into the cotangents \
              (`kernel_rev`): {how}, storing into the buffer of every cotangent." (inline := false)
          -- the uncurried theorem
          let pI := mkIdent `p
          let dpI := mkIdent `dp
          let D ← nestedProd TSs
          let projs ← nestedProjs pI n
          let dprojs ← nestedProjs dpI n
          let RDc ← exprToSyntax (← mkLambdaFVars named (mkAppN (mkConst revName lvls) xs))
          let INc ← exprToSyntax (← mkLambdaFVars named (mkAppN (mkConst intoName lvls) xs))
          let XSc ← exprToSyntax (← mkLambdaFVars named xsT)
          let Fu ← `(fun ($pI : $D) => $F $projs*)
          let RDu ← `(fun ($pI : $D) => $RDc $projs*)
          let FDu ← `(fun ($pI : $D) ($dpI : $D) => $FD $projs* $dprojs*)
          let fwdRule ← exprToSyntax (mkAppN (mkConst ruleName lvls) (others ++ zs ++ hyps))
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
          utacs := utacs.push (← `(tactic|
            have hf : NumLeanAD.HasFwdFDeriv $RS $Fu $FDu := $fwdRule $unders* $hidsT*))
          -- the adjoint, argument by argument
          let hΛ := mkIdent `hΛ
          let dI := mkIdent `d
          let mut lins : Array Term := #[(hΛ : Term)]
          for j in [0:n - 1] do
            lins := lins.push (← `(NumLeanAD.IsLinearMap.restrict_snd $(lins[j]!)))
          let base (j : Nat) : TermElabM Term := do
            let a := posOf named[j]!
            -- the tangents of the inputs in the argument `j` alone, and the proof that they are
            let mut dt : Array Term := #[]
            for t in tens, T in tenTyS do
              if t == named[j]! then dt := dt.push (← `(AnyBuf.ofTensor $dI))
              else dt := dt.push (← `(AnyBuf.ofTensor (0 : $T)))
            let mut zero : Term ← `(InsZero.nil (R := $RS))
            for _ in [a + 1:tens.size] do
              zero ← `(InsZero.cons $zero _)
            let mut only : Term ← `(InsOnly.here $zero $dI)
            for _ in [0:a] do
              only ← `(InsOnly.there $only _)
            let Dt ← `(fun $dI : $(TSs[j]!) => ($(← tupleStx dt) : Ins $RS (PatternKernel.xTys $KS)))
            match mode, direct[j]! with
            | `tape, true =>
              `(PatternKernel.Lemmas.hasAdjoint_tanRun_tape_direct $KS $rulesS allActive
                (fwd_rules_correct% : ∀ r ∈ $rulesS, PrimRule.Correct r) $closedS (st := $tapeS) $hstS $paramsS
                $bufsS ($XSc $projs*) $IS $OS $houtS ($SM $projs*) (a := $(quote a))
                (p := PatternKernel.patAt $KS $(quote a)) (ha := rfl) _ $(hCs[j]!) (D := $Dt) (hD := fun $dI => $only)
                (hd := $hdS) (hs := rfl) (ho := rfl) (hn := by pattern_slots))
            | `slots, true =>
              `(PatternKernel.Lemmas.hasAdjoint_tanRun_slots_direct $KS $rulesS allActive
                (fwd_rules_correct% : ∀ r ∈ $rulesS, PrimRule.Correct r) $closedS $paramsS $bufsS
                ($XSc $projs*) $IS $OS $houtS ($SM $projs*) (a := $(quote a))
                (p := PatternKernel.patAt $KS $(quote a)) (ha := rfl) _ $(hCs[j]!) (D := $Dt) (hD := fun $dI => $only)
                (hd := $hdS) (hs := rfl) (ho := rfl) (hn := by pattern_slots))
            | `tape, _ =>
              `(PatternKernel.Lemmas.hasAdjoint_tanRun_tape $KS $rulesS allActive
                (fwd_rules_correct% : ∀ r ∈ $rulesS, PrimRule.Correct r) $closedS (st := $tapeS) $hstS $paramsS
                $bufsS ($XSc $projs*) $IS $OS $houtS ($SM $projs*) (a := $(quote a))
                (p := PatternKernel.patAt $KS $(quote a)) (ha := rfl) _ $(hCs[j]!) (D := $Dt) (hD := fun $dI => $only))
            | `one, _ =>
              `(PatternKernel.Lemmas.hasAdjoint_tanRun_one $KS $rulesS allActive
                (fwd_rules_correct% : ∀ r ∈ $rulesS, PrimRule.Correct r) $closedS $paramsS $bufsS
                ($XSc $projs*) $IS $OS $houtS (fun _ _ => rfl) ($SM $projs*) (a := $(quote a))
                (p := PatternKernel.patAt $KS $(quote a)) (ha := rfl) _ $(hCs[j]!) (D := $Dt) (hD := fun $dI => $only))
            | _, _ =>
              `(PatternKernel.Lemmas.hasAdjoint_tanRun $KS $rulesS allActive
                (fwd_rules_correct% : ∀ r ∈ $rulesS, PrimRule.Correct r) $closedS $paramsS $bufsS
                ($XSc $projs*) $IS $OS $houtS ($SM $projs*) (a := $(quote a))
                (p := PatternKernel.patAt $KS $(quote a)) (ha := rfl) _ $(hCs[j]!) (D := $Dt) (hD := fun $dI => $only))
          let mut adj ← base (n - 1)
          for j in (List.range (n - 1)).reverse do
            adj ← `(NumLeanAD.HasAdjoint.prod_parts $(lins[j]!) $(← base j) $adj)
          utacs := utacs.push (← `(tactic|
            refine NumLeanAD.hasRevFDeriv_from_hasRevFDeriv
              (NumLeanAD.hasRevFDeriv_of_hasAdjoint hf (G := fun ($pI : $D) => ($RDu $pI).2)
                (fun $pI $hΛ => $adj)) ?_))
          utacs := utacs.push (← `(tactic| funext $pI))
          utacs := utacs.push (← `(tactic| rfl))
          let uncName := foo ++ suffix ++ `HasRevFDeriv_uncurried
          addThm uncName (others ++ zs ++ hyps)
            (← `(letI := NumLeanAD.rclikeOfOps $RS
              NumLeanAD.HasRevFDeriv $RS $Fu $RDu))
            (← `(by $[$utacs]*))
            s!"`{revName}` is the reverse derivative of `{foo}` uncurried over `{namedNames.toList}` \
              (`kernel_rev`): {how}."
          let unc ← exprToSyntax (mkAppN (mkConst uncName lvls) (others ++ zs ++ hyps))
          -- the pullback accumulated in place
          let mut adds : Array Term := #[]
          for j in [0:n] do
            let a := posOf named[j]!
            if direct[j]! then
              adds := adds.push (← `(rfl))
            else if mode == `one then
              adds := adds.push (← `(PatternKernel.Lemmas.pullOne_add $KS (PatternKernel.patAt $KS $(quote a))
                (PatternKernel.off $KS $(quote a)) $rulesS allActive
                (fwd_rules_correct% : ∀ r ∈ $rulesS, PrimRule.Correct r) $closedS $paramsS $bufsS _ _ _ $IS
                (fun _ _ => rfl) ($SM $projs*) _ $(hCs[j]!)))
            else
              adds := adds.push (← `(PatternKernel.Lemmas.gather_add $KS (PatternKernel.patAt $KS $(quote a))
                (PatternKernel.off $KS $(quote a)) $paramsS $bufsS _ _ _ _ $(hCs[j]!)))
          let mut addsT : Term := adds[n - 1]!
          for j in (List.range (n - 1)).reverse do
            addsT ← `(Prod.ext $(adds[j]!) $addsT)
          addThm (foo ++ suffix ++ `HasRevFDerivUpdate_inPlace) (others ++ zs ++ hyps)
            (← `(letI := NumLeanAD.rclikeOfOps $RS
              NumLeanAD.HasRevFDerivUpdate $RS $Fu
                (fun ($pI : $D) => ($Fu $pI, fun ($wI : $outTS) ($dpI : $D) => $INc $projs* $wI $dprojs*))))
            (← `(by
              let := NumLeanAD.rclikeOfOps $RS
              refine NumLeanAD.hasRevFDerivUpdate_from_hasRevFDerivUpdate
                (NumLeanAD.HasRevFDeriv.toHasRevFDerivUpdate $unc) ?_
              funext $pI
              refine Prod.ext rfl (funext fun $wI => funext fun $dpI => ?_)
              exact $addsT))
            s!"The reverse derivative of `{foo}` in `{namedNames.toList}` with the pullback accumulated in \
              place, `{intoName}` (`kernel_rev`): the last launch stores into the buffers of the cotangents."
          -- the rules, in the shape of `autodiff`'s
          let wv := mkIdent `w
          let dF := mkIdent `dF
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
            let mut rbody ← if update then `(($wv, fun $dw $dvI => $pb)) else `(($wv, fun $dw => $pb))
            rbody ← `(let' ($wv, $dF) := $RDc $as*; $rbody)
            for j in (List.range n).reverse do
              rbody ← `(let' ($(as[j]!), $(dfs[j]!)) := $(fs'[j]!) $v; $rbody)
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
                ∀ $rbs*, $relS $RS (fun $v => $F $apps*) (fun $v => $rbody)))
              (← `(by
                let := NumLeanAD.rclikeOfOps $RS
                intro $V:ident _ _ _ _ $fsT* $fs'T* $hfsT*
                exact $lem (F := $F) $unc $hfsT'*))
              s!"The `{rel.getString!}` rule of the launch `{foo}` in `{namedNames.toList}` (`kernel_rev`): the \
                pullback is `{revName}`."
            addRule rname rel foo

/-- The clauses `(assuming := …)` and `(smooth := …)`. -/
def patternClauses (a? : Option (TSyntax ``kernelFwdAssuming)) (s? : Option (TSyntax ``kernelFwdSmooth)) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder) × Option Term) := do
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
  return (assumed, smooth?)

@[command_elab kernelRevPatCmd] def elabKernelRevPatCmd : CommandElab := fun stx => do
  match stx with
  | `(kernel_rev $foo:ident in $args:ident* $c:kernelRevComputes $[$a?:kernelFwdAssuming]?
      $[$s?:kernelFwdSmooth]? $[$adj?:kernelRevAdjoint]?) =>
    let computes ← match c with
      | `(kernelRevComputes| (computes := $ts,*)) => pure ts.getElems
      | _ => throwUnsupportedSyntax
    let adjoint? ← match adj? with
      | some adj => match adj with
        | `(kernelRevAdjoint| (adjoint := $i)) => pure (some i.getId)
        | _ => throwUnsupportedSyntax
      | none => pure none
    let (assumed, smooth?) ← patternClauses a? s?
    liftTermElabM do
      let foo ← realizeGlobalConstNoOverloadWithInfo foo
      -- a failure leaves nothing declared (its messages stay)
      let env ← getEnv
      try elabKernelPattern foo (args.map (·.getId)) computes assumed smooth? (rev := true) (adjoint? := adjoint?)
      catch e =>
        setEnv env
        throw e
  | _ => throwUnsupportedSyntax

/-- `kernel_fwd foo in x y` for a launch of a pattern kernel (`PatternKernel.run`): the launch as a primitive of
NumLeanAD in forward mode, its derivative one launch of the tangent program. -/
@[command_elab kernelFwdCmd] def elabKernelFwdPatCmd : CommandElab := fun stx => do
  match stx with
  | `(kernel_fwd $foo:ident in $args:ident* $[$a?:kernelFwdAssuming]? $[$s?:kernelFwdSmooth]?) =>
    let (assumed, smooth?) ← patternClauses a? s?
    let fooN ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo foo
    unless ← liftTermElabM <| isPatternLaunch fooN do throwUnsupportedSyntax
    liftTermElabM do
      let env ← getEnv
      try elabKernelPattern fooN (args.map (·.getId)) #[] assumed smooth?
      catch e =>
        setEnv env
        throw e
  | _ => throwUnsupportedSyntax

/-- `kernel_rev foo in x` for a launch of a pattern kernel without `(computes := …)`: what to give. -/
@[command_elab kernelRevCmd] def elabKernelRevPatMissingCmd : CommandElab := fun stx => do
  match stx with
  | `(kernel_rev $foo:ident in $args:ident* $[$_a?:kernelFwdAssuming]? $[$_s?:kernelFwdSmooth]?) =>
    let fooN ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo foo
    unless ← liftTermElabM <| isPatternLaunch fooN do throwUnsupportedSyntax
    throwError "kernel_rev: {.ofConstName fooN} is the launch of a kernel given as access patterns and a local \
      function (`PatternKernel.run`). Its reverse mode needs, for every named argument, the proof that its \
      pattern computes a relation with its transpose: `kernel_rev {fooN} in {args.map (·.getId) |>.toList} \
      (computes := h, …)` (`Rev/PatternCommand.lean`)"
  | _ => throwUnsupportedSyntax

end NumLean.KernelLang.FwdCommand
