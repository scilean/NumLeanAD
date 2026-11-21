import NumLeanADKernel.Fwd.Command
import NumLeanADKernel.Rev.PatternInstances

/-!
# `kernel_rev foo in x (computes := h)`: a launch through an access pattern as a primitive of NumLeanAD

For a function that is the forward launch of a pattern kernel (`Rev/Pattern.lean`),

```lean
def foo (n : Nat) (x : R^[n]) : R^[n] := K.run ((n : Int), ()) () x n
```

the command `kernel_rev foo in x (computes := h)`, where `h` proves that the pattern of `K` computes a relation
with its transpose at the arguments of `foo`
(`h : ∀ i od, K.pat.Computes r Fin.val Fin.val (K.bctx params (Ins.views K.bufs bufs) i od)`), generates

* `foo.revRules`, `foo.revKernel_closed`, `foo.revKernel_smooth`: the rules of the primitives and the checks of
  the local function, by evaluation;
* `foo.revDeriv … x : W × (W → X)`: the value, and the pullback: **launch A, then launch B** from zero
  (`PatternKernel.pullback`);
* `foo.pullbackInto … x w dx : X`: the same two launches with launch B storing into the buffer of `dx`;
* `foo.arg_x.HasRevFDeriv_uncurried`, `foo.arg_x.HasRevFDerivUpdate_inPlace`: the theorems of
  `Rev/PatternRev.lean` at the arguments of `foo`;
* `foo.arg_x.HasRevFDeriv_rule`, `foo.arg_x.HasRevFDerivUpdate_rule`: the `@[data_synth]` rules, so that the
  engine and `autodiff` differentiate functions that call `foo`.

`(assuming := (h : P) …)` adds hypotheses on the other arguments, and `(smooth := proof)` gives the proof of
`∀ i, K.SmoothAt …` at the argument `x` of `foo` when the local function does not pass
`PatternKernel.smoothCheck`.

It is the second elaborator of `kernel_rev`: a launch of a work-group program (`Kernel.run`) is the first one's
(`Fwd/Command.lean`), which covers the own-index access pattern and scalar parameters.
-/

open Lean Meta Elab Term Command

namespace NumLean.KernelLang.FwdCommand

open NumLeanAD.Autodiff (addTheorem addDefinition addRule)

/-- `(computes := h)`: the proof that the pattern of the kernel computes a relation with its transpose
(`AccessPattern.Computes`), at the arguments of the function, for every item and every extents of a launch. -/
syntax kernelRevComputes := atomic(" (" &"computes" " := ") term ")"

/-- `kernel_rev foo in x (computes := h)`: reverse mode of the launch `foo` of a pattern kernel
(`PatternKernel.run`) in the tensor `x` that it reads through its access pattern: `foo.revDeriv` (the value, and
the pullback: launch A and launch B), `foo.pullbackInto` (launch B in place), their theorems and the rules
(`Rev/PatternCommand.lean`). -/
syntax (name := kernelRevPatCmd) "kernel_rev " ident " in " ident kernelRevComputes (kernelFwdAssuming)?
  (kernelFwdSmooth)? : command

set_option maxRecDepth 8000 in
/-- `kernel_rev foo in x (computes := h)`. -/
def elabKernelRevPattern (foo : Name) (xName : Name) (computes : Term)
    (assumed : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]) (smooth? : Option Term := none) :
    TermElabM Unit := do
  let info ← getConstInfoDefn foo
  let lvls := info.levelParams.map Level.param
  forallTelescope info.type fun xs _ => do
    let body := (info.value.instantiateLevelParams info.levelParams lvls).beta xs
    unless body.isAppOf ``NumLean.KernelLang.PatternKernel.run && body.getAppNumArgs == 14 do
      throwError "kernel_rev: the body of {.ofConstName foo} is not an application of `PatternKernel.run` (the \
        forward launch of a kernel given as an access pattern and a local function):{indentExpr body}"
    let args := body.getAppArgs
    let R := args[0]!
    let Rs := args[1]!
    let K := args[8]!
    let params := args[9]!
    let bufs := args[10]!
    let n := args[11]!
    let x := args[12]!
    let m := args[13]!
    let userNames ← xs.mapM (·.fvarId!.getUserName)
    let some j := userNames.idxOf? xName | throwError "kernel_rev: {.ofConstName foo} has no argument `{xName}`"
    unless x == xs[j]! do
      throwError "kernel_rev: the named argument `{xName}` is not the tensor that the launch reads through its \
        pattern, which is{indentExpr x}"
    let others := xs.filter (· != x)
    let dep (e : Lean.Expr) : Bool := e.containsFVar x.fvarId!
    for (e, what) in [(K, "the kernel"), (params, "the parameters"), (bufs, "the buffers"),
        (m, "the number of items"), (n, "the size of the input")] do
      if dep e then
        throwError "kernel_rev: {what} of the launch depends on the named argument `{xName}`:{indentExpr e}\n\
          a pattern kernel is differentiated in the tensor that it reads through its pattern only"
    for y in others do
      if dep (← inferType y) then throwError "kernel_rev: the binder `{y}` depends on the named argument"
    let RS ← exprToSyntax R
    let RsS ← exprToSyntax Rs
    let KS ← exprToSyntax K
    let paramsS ← exprToSyntax params
    let bufsS ← exprToSyntax bufs
    let nS ← exprToSyntax n
    let mS ← exprToSyntax m
    let xS ← exprToSyntax x
    let XS ← exprToSyntax (← inferType x)
    -- the rules of the primitives, as a constant
    let rules ← instantiateMVars (← elabTerm (← `(fwd_rules%)) none)
    let rulesName := foo ++ `revRules
    let decl ← mkDefinitionValInferringUnsafe rulesName [] (← inferType rules) rules
      (.regular (getMaxHeight (← getEnv) rules + 1))
    addAndCompile (.defnDecl decl)
    addDocStringCore rulesName s!"The derivative rules of the primitives known at `kernel_rev {foo}`."
    let rulesS : Term := mkIdent rulesName
    -- the checks of the local function
    let closedName := foo ++ `revKernel_closed
    try
      addTheorem closedName others (← `(PatternKernel.closed $KS $rulesS allActive = true)) (← `(by rfl))
        s!"The choice of the active locals of the local function of `{foo}` is closed (`kernel_rev`)."
    catch _ =>
      throwError "kernel_rev: the local function of the kernel of {.ofConstName foo} does not pass \
        `PatternKernel.closed` (with every local active): it assigns a value that is differentiated to a local \
        of a type without a tangent"
    let closedS ← exprToSyntax (mkAppN (mkConst closedName lvls) others)
    let smoothName := foo ++ `revKernel_smooth
    if smooth?.isNone then
      let saved ← saveState
      try
        addTheorem smoothName others (← `(PatternKernel.smoothCheck $KS $rulesS allActive = true)) (← `(by rfl))
          s!"The local function of `{foo}` meets no point without a derivative, by the check of the program \
            (`kernel_rev`)."
      catch _ =>
        saved.restore
        throwError "kernel_rev: the local function of the kernel of {.ofConstName foo} does not pass \
          `PatternKernel.smoothCheck`: an operation at a differentiated operand may have no derivative (a \
          division, a square root, a comparison). When it has one under a condition on the inputs, state the \
          condition with `(assuming := (h : …))` and give the proof of `∀ i, PatternKernel.SmoothAt …` with \
          `(smooth := …)`"
    -- the programs
    let revName := foo ++ `revDeriv
    let intoName := foo ++ `pullbackInto
    let wI := mkIdent `w
    let dxI := mkIdent `dx
    let WS ← exprToSyntax (← inferType body)
    let fooApp ← exprToSyntax (mkAppN (mkConst foo lvls) xs)
    let revVal ← elabTerm (← `(($fooApp, fun ($wI : $WS) =>
      PatternKernel.pullback $KS $rulesS allActive $paramsS $bufsS $xS $wI (0 : $XS)))) none
    synthesizeSyntheticMVarsNoPostponing
    addDefinition revName xs (← instantiateMVars revVal)
      s!"The reverse derivative of the launch `{foo}` in `{xName}` (`kernel_rev`): the value, and the pullback: \
        launch A (the cotangents of the slots) and launch B (the transposed gather), from zero." (inline := false)
    let xTy ← inferType x
    let intoVal ← withLocalDeclD `w (← inferType body) fun w => withLocalDeclD `dx xTy fun dx => do
      let v ← elabTerm (← `(PatternKernel.pullback $KS $rulesS allActive $paramsS $bufsS $xS
        $(← exprToSyntax w) $(← exprToSyntax dx))) none
      synthesizeSyntheticMVarsNoPostponing
      mkLambdaFVars #[w, dx] (← instantiateMVars v)
    addDefinition intoName xs intoVal
      s!"The pullback of the launch `{foo}` in `{xName}`, accumulated into the cotangent `dx` (`kernel_rev`): \
        launch A, then launch B, which stores into the buffer of `dx`." (inline := false)
    -- the theorems
    let classes ← [← `(NumLean.ToReal $RS), ← `(NumLean.LawfulROps $RS), ← `(NumLean.TensorRingOps $RsS $RS),
      ← `(NumLean.LawfulTensorRingOps $RsS $RS)].mapM pure
    withClasses classes fun zs => do
      elabBinders (assumed.map (·.raw)) fun hyps => do
        let iI := mkIdent `i
        let odI := mkIdent `od
        -- the proof that the pattern computes a relation
        let hCty ← elabType (← `(∀ ($iI : Nat) ($odI : List Nat),
          AccessPattern.Computes (R := $RS) (PatternKernel.pat $KS) (_ : KernelLang.Rel (Fin $mS) (Fin $nS))
            Fin.val Fin.val
            (PatternKernel.bctx $KS $paramsS (Ins.views (PatternKernel.bufs $KS) $bufsS) $iI $odI)))
        let hC ← withoutErrToSorry (elabTermEnsuringType computes hCty)
        synthesizeSyntheticMVarsNoPostponing
        let hC ← instantiateMVars hC
        if hC.hasMVar then
          throwError "kernel_rev: the proof given with `(computes := …)` does not determine the relation:\
            {indentExpr (← instantiateMVars hCty)}"
        let hCS ← exprToSyntax hC
        -- smoothness of the local function at the slot values of every item
        let hSS : Term ← match smooth? with
          | none =>
            let sm ← exprToSyntax (mkAppN (mkConst smoothName lvls) others)
            `(fun _ _ => PatternKernel.Lemmas.smoothAt_of_check $KS $rulesS allActive $sm _ _)
          | some sm => do
            let ty ← elabType (← `(∀ ($iI : Fin $mS), PatternKernel.SmoothAt (R := $RS) $KS $rulesS allActive
              (PatternKernel.bctx $KS $paramsS (Ins.views (PatternKernel.bufs $KS) $bufsS) ($iI).val [$mS])
              (PatternKernel.slotVals $KS
                (PatternKernel.bctx $KS $paramsS (Ins.views (PatternKernel.bufs $KS) $bufsS) ($iI).val [$mS])
                (AnyBuf.view (AnyBuf.ofTensor $xS)))))
            let e ← withoutErrToSorry (elabTermEnsuringType sm ty)
            synthesizeSyntheticMVarsNoPostponing
            exprToSyntax (← mkLambdaFVars #[x] (← instantiateMVars e))
        let F ← exprToSyntax (← mkLambdaFVars #[x] (mkAppN (mkConst foo lvls) xs))
        let RDc ← exprToSyntax (← mkLambdaFVars #[x] (mkAppN (mkConst revName lvls) xs))
        let INc ← exprToSyntax (← mkLambdaFVars #[x] (mkAppN (mkConst intoName lvls) xs))
        let suffix := Name.mkSimple s!"arg_{xName}"
        let uncName := foo ++ suffix ++ `HasRevFDeriv_uncurried
        addThm uncName (others ++ zs ++ hyps)
          (← `(letI := NumLeanAD.rclikeOfOps $RS
            NumLeanAD.HasRevFDeriv $RS $F $RDc))
          (← `(by
            let := NumLeanAD.rclikeOfOps $RS
            exact PatternKernel.Lemmas.hasRevFDeriv_run $KS $rulesS allActive
              (fwd_rules_correct% : ∀ r ∈ $rulesS, PrimRule.Correct r) $closedS $paramsS $bufsS _ $hCS $hSS))
          s!"`{revName}` is the reverse derivative of `{foo}` in `{xName}` (`kernel_rev`): launch A and launch B."
        let xI := mkIdent xName
        addThm (foo ++ suffix ++ `HasRevFDerivUpdate_inPlace) (others ++ zs ++ hyps)
          (← `(letI := NumLeanAD.rclikeOfOps $RS
            NumLeanAD.HasRevFDerivUpdate $RS $F (fun ($xI : $XS) => ($F $xI, fun $wI $dxI => $INc $xI $wI $dxI))))
          (← `(by
            let := NumLeanAD.rclikeOfOps $RS
            exact PatternKernel.Lemmas.hasRevFDerivUpdate_run $KS $rulesS allActive
              (fwd_rules_correct% : ∀ r ∈ $rulesS, PrimRule.Correct r) $closedS $paramsS $bufsS _ $hCS $hSS))
          s!"The reverse derivative of `{foo}` in `{xName}` with the pullback accumulated in place, \
            `{intoName}` (`kernel_rev`): launch B stores into the buffer of the cotangent."
        let unc ← exprToSyntax (mkAppN (mkConst uncName lvls) (others ++ zs ++ hyps))
        -- the rules, in the shape of `autodiff`'s
        let V := mkIdent `V
        let v := mkIdent `v
        let dvI := mkIdent `dv
        let dF := mkIdent `dF
        let dw := mkIdent `dw
        let f := mkIdent (xName.appendAfter "f")
        let f' := mkIdent (xName.appendAfter "f'")
        let hf := mkIdent (xName.appendAfter "h")
        let a := mkIdent (xName.appendAfter "v")
        let da := mkIdent (xName.appendBefore "d")
        let pb := mkIdent (xName.appendAfter "pb")
        for update in [false, true] do
          let rel : Name := if update then ``NumLeanAD.HasRevFDerivUpdate else ``NumLeanAD.HasRevFDeriv
          let relS := mkIdent rel
          let inner ← if update then
              `(($wI, fun $dw $dvI =>
                let $da := $dF $dw
                let $dvI := $pb $da $dvI
                $dvI))
            else
              `(($wI, fun $dw =>
                let $da := $dF $dw
                let $dvI := $pb $da
                $dvI))
          let lem := mkIdent (((`NumLeanAD.Autodiff).str rel.getString!).str "fn_rule_of_uncurried₁")
          let rname := foo ++ suffix ++ (if update then `HasRevFDerivUpdate_rule else `HasRevFDeriv_rule)
          addThm rname (others ++ zs ++ hyps)
            (← `(letI := NumLeanAD.rclikeOfOps $RS
              ∀ {$V : Type} [NormedAddCommGroup $V] [NormedSpace $RS $V] [_root_.AdjointSpace $RS $V]
                ($f : $V → $XS) {$f'} ($hf : $relS $RS $f $f'),
                $relS $RS (fun $v => $F ($f $v))
                  (fun $v =>
                    let' ($a, $pb) := $f' $v
                    let' ($wI, $dF) := $RDc $a
                    $inner)))
            (← `(by
              let := NumLeanAD.rclikeOfOps $RS
              intro $V:ident _ _ _ $f:ident $f':ident $hf:ident
              exact $lem (F := $F) $unc $hf))
            s!"The `{rel.getString!}` rule of the launch `{foo}` in `{xName}` (`kernel_rev`): the pullback is \
              `{revName}`."
          addRule rname rel foo

@[command_elab kernelRevPatCmd] def elabKernelRevPatCmd : CommandElab := fun stx => do
  match stx with
  | `(kernel_rev $foo:ident in $arg:ident $c:kernelRevComputes $[$a?:kernelFwdAssuming]?
      $[$s?:kernelFwdSmooth]?) =>
    let computes ← match c with
      | `(kernelRevComputes| (computes := $t)) => pure t
      | _ => throwUnsupportedSyntax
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
      try elabKernelRevPattern foo arg.getId computes assumed smooth?
      catch e =>
        setEnv env
        throw e
  | _ => throwUnsupportedSyntax

end NumLean.KernelLang.FwdCommand
