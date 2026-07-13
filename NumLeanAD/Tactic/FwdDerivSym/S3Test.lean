import NumLeanAD.Tactic.FwdDerivSym.Pattern

namespace NumLean.Tactic.FwdDerivSym.S3Test

open Lean Meta NumLean.Tactic.FwdDerivSym

private def production : Array Name := #[
  ``NumLean.hasFwdDeriv_prod, ``NumLean.hasFwdDeriv_fst, ``NumLean.hasFwdDeriv_snd,
  ``NumLean.hasFwdDeriv_add, ``NumLean.hasFwdDeriv_sub, ``NumLean.hasFwdDeriv_neg,
  ``NumLean.hasFwdDeriv_smul, ``NumLean.hasFwdDeriv_sum, ``NumLean.hasFwdDeriv_mul,
  ``NumLean.hasFwdDeriv_norm, ``NumLean.hasFwdDeriv_inner, ``NumLean.hasFwdDeriv_norm_sq,
  ``NumLean.hasFwdDeriv_const_smul, ``NumLean.hasFwdDeriv_smul_const,
  ``NumLean.hasFwdDeriv_smul_prod_search, ``NumLean.hasFwdDeriv_smul_search,
  ``NumLean.hasFwdDeriv_sum_search, ``NumLean.hasFwdDeriv_apply,
  ``NumLean.hasFwdDeriv_comp]

opaque keyedFunction : ℝ → ℝ

@[fwd_deriv 1150] axiom keyedLow (x dx : ℝ) :
  NumLean.HasFwdDeriv ℝ keyedFunction x x (x, dx) (x, dx)

@[fwd_deriv 1250] axiom headlessHigh (f : ℝ → ℝ) (x y dx dy : ℝ) :
  NumLean.HasFwdDeriv ℝ f x y (x, dx) (y, dy)

@[fwd_deriv 1050] axiom headlessLow (f : ℝ → ℝ) (x y dx dy : ℝ) :
  NumLean.HasFwdDeriv ℝ f x y (x, dx) (y, dy)

opaque proofFunction {P : Prop} (h : P) : ℝ → ℝ

@[fwd_deriv 800] axiom conclusionProposition {P : Prop} (h : P) (x dx : ℝ) :
  NumLean.HasFwdDeriv ℝ (proofFunction h) x x (x, dx) (x, dx)

universe u v w

@[fwd_deriv 900] axiom universeFixture {𝕜 : Type u} {TX : Type v}
    {TY : Type (max u v w)} {X : Type w}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup TX] [NormedSpace 𝕜 TX]
    [NormedAddCommGroup TY] [NormedSpace 𝕜 TY] [TopologicalSpace X]
    [FiberedAddTorsor.TopologicalFiberedAddTorsor TX X]
    {f : X → TY} {x : X} {e : TY} {xdx : X × TX} {ydy : TY × TY}
    (h : NumLean.HasFwdDeriv 𝕜 f x e xdx ydy) :
    NumLean.HasFwdDeriv 𝕜 f x e xdx ydy

axiom constSmulEtaTarget (x dx c : ℝ) (out : ℝ × ℝ) :
  NumLean.HasFwdDeriv ℝ (c • ·) x (c • x) (x, dx) out

private def rule! (db : CompiledRules) (name : Name) : MetaM BackwardRule :=
  match db.rules.find? (·.name == name) with
  | some rule => pure rule
  | none => throwError "missing compiled rule {name}"

private def isFwdDeriv (type : Expr) : MetaM Bool := do
  let type ← whnf type
  pure (type.getAppFn.constName? == some ``NumLean.HasFwdDeriv && type.getAppArgs.size == 19)

private def expectedKind (type : Expr) (bi : BinderInfo) : MetaM PremiseKind := do
  if ← isFwdDeriv type then return .recursive
  if type.isForall then
    let recursive ← forallTelescope type fun _ body => isFwdDeriv body
    if recursive then return .forallRecursive
  if bi.isInstImplicit then return .instance
  if type.getAutoParamTactic?.isSome then return .autoParam
  if ← isProp type then return .proposition
  pure .data

private def targetFor (name : Name) : MetaM Expr := do
  let (_, _, conclusion) ← forallMetaTelescopeReducing (← getConstInfo name).type
  let conclusion ← whnf conclusion
  let args := conclusion.getAppArgs
  let output ← mkFreshExprMVar (some (← inferType args[18]!))
  pure (mkAppN conclusion.getAppFn (args.set! 18 output))

private def isSubsequence (small large : Array Name) : Bool := Id.run do
  let mut next := 0
  for name in large do
    if next < small.size && small[next]! == name then next := next + 1
  return next == small.size

run_meta do
  let sentinel ← mkFreshExprMVar (mkConst ``Nat)
  let db ← getCompiledRules
  let legacy := NumLean.Tactic.FwdDeriv.registeredTheorems (← getEnv)
  unless db.rules.size == legacy.size do
    throwError "coverage mismatch: compiled {db.rules.size}, registered {legacy.size}"
  for name in production do
    let _ ← rule! db name

  for h : i in [:legacy.size] do
    let source := legacy[i]
    let rule := db.rules[i]!
    unless rule.name == source.name && rule.priority == source.priority && rule.order == source.order do
      throwError "priority/order parity failed at {i}"
    if rule.theoremTemplate.hasExprMVar || rule.theoremTemplate.hasLevelMVar ||
        rule.outputErasedConclusion.hasExprMVar || rule.outputErasedConclusion.hasLevelMVar ||
        rule.binders.any fun b => b.type.hasExprMVar || b.type.hasLevelMVar then
      throwError "compiled rule {rule.name} contains an unresolved metavariable"
    unless rule.generatedOutputBinder == rule.binders.size do
      throwError "generated output position is stale for {rule.name}"

    let ci ← getConstInfo rule.name
    forallTelescope ci.type fun locals conclusion => do
      let conclusion ← whnf conclusion
      let args := conclusion.getAppArgs
      let outputType ← inferType args[18]!
      withLocalDeclD `generatedOutput outputType fun output => do
        let expected ← mkForallFVars (locals.push output)
          (mkAppN conclusion.getAppFn (args.set! 18 output))
        unless expected == rule.outputErasedConclusion do
          throwError "output erasure differs from legacy registration semantics for {rule.name}"
        for h : j in [:locals.size] do
          let type ← inferType locals[j]
          let decl ← locals[j].fvarId!.getDecl
          let expectedDependencies := (Array.range j).filter fun k =>
            type.containsFVar locals[k]!.fvarId!
          let expectedDetermined :=
            (mkAppN conclusion.getAppFn (args.set! 18 output)).containsFVar locals[j].fvarId!
          unless rule.binders[j]!.name == decl.userName &&
              rule.binders[j]!.binderInfo == decl.binderInfo &&
              rule.binders[j]!.dependencies == expectedDependencies do
            throwError "binder metadata mismatch for {rule.name} binder {j}"
          unless rule.binders[j]!.determinedByConclusion == expectedDetermined do
            throwError "determination flag mismatch for {rule.name} binder {j}"
          unless rule.binders[j]!.kind == (← expectedKind type decl.binderInfo) do
            throwError "semantic binder kind mismatch for {rule.name} binder {j}"
    forallTelescope rule.outputErasedConclusion fun locals body => do
      unless locals.size == rule.binders.size + 1 do
        throwError "erased conclusion telescope size mismatch for {rule.name}"
      let body ← whnf body
      unless body.getAppArgs[18]! == locals.back! do
        throwError "generated output does not occupy HasFwdDeriv argument 18 for {rule.name}"

    let legacyNames := (← NumLean.Tactic.FwdDeriv.lookup (← targetFor rule.name)).map (·.name)
    let candidates := coarseCandidates db (match rule.patternDisposition with
      | .keyed head => some head | .fallback _ => none)
    let candidateNames := candidates.map (·.name)
    unless legacyNames.all candidateNames.contains && isSubsequence legacyNames candidateNames do
      throwError "coarse candidate parity failed for {rule.name}: legacy={legacyNames}, coarse={candidateNames}"

  unless !(← sentinel.mvarId!.isAssigned) do
    throwError "rule compilation changed the caller's metavariable state"

  let keyed ← rule! db ``keyedLow
  let keyedHead := match keyed.patternDisposition with
    | .keyed head => head | .fallback reason => panic! reason
  let merged := coarseCandidates db (some keyedHead)
  let fixtureNames := merged.map (·.name) |>.filter fun n =>
    n == ``keyedLow || n == ``headlessHigh || n == ``headlessLow
  unless fixtureNames == #[``headlessHigh, ``keyedLow, ``headlessLow] do
    throwError "keyed/fallback global ordering or deduplication failed: {fixtureNames}"
  let fallbackNames := db.fallback.map fun i => db.rules[i]!.name
  unless fallbackNames.all (merged.map (·.name)).contains do
    throwError "keyed lookup omitted a fallback rule"

  let etaLegacy := (← NumLean.Tactic.FwdDeriv.lookup (← targetFor ``constSmulEtaTarget)).map (·.name)
  let constSmul ← rule! db ``NumLean.hasFwdDeriv_const_smul
  let constSmulHead := match constSmul.patternDisposition with
    | .keyed head => some head | .fallback _ => none
  let etaTarget ← targetFor ``constSmulEtaTarget
  let etaHead := coarseHead? etaTarget.getAppArgs[14]!
  unless etaHead == constSmulHead do
    throwError "const-smul eta alternative produced a different coarse key"
  let etaCoarse := coarseCandidates db etaHead |>.map (·.name)
  unless etaLegacy.contains ``NumLean.hasFwdDeriv_const_smul &&
      etaLegacy.all etaCoarse.contains && isSubsequence etaLegacy etaCoarse do
    throwError "const-smul eta candidate parity failed: legacy={etaLegacy}, coarse={etaCoarse}"
  for broad in #[``NumLean.hasFwdDeriv_apply, ``NumLean.hasFwdDeriv_comp] do
    unless etaLegacy.contains broad → etaCoarse.contains broad do
      throwError "broad fallback {broad} was lost"

  let universeRule ← rule! db ``universeFixture
  unless universeRule.pattern.levelParams.length == 3 do
    throwError "multi/max-universe fixture lost universe parameters"
  let diagnostic := universeRule.diagnostic
  unless diagnostic.universeParams.length == 3 && diagnostic.binders.size == universeRule.binders.size do
    throwError "pointer-free diagnostics omitted universe or binder metadata"
  let propositionRule ← rule! db ``conclusionProposition
  unless propositionRule.binders.any fun b => b.kind == .proposition && b.determinedByConclusion do
    throwError "conclusion-visible proposition lost independent semantic classification"
  unless db.rules.any fun rule => rule.binders.any fun b =>
    b.kind == .instance && b.determinedByConclusion do
    throwError "conclusion-visible instances lost independent semantic classification"
  let guarded := db.rules.filterMap fun rule =>
    if rule.productionShapeGuard?.isSome then some rule.name else none
  let expectedGuarded := #[``NumLean.hasFwdDeriv_const_smul,
    ``NumLean.hasFwdDeriv_smul_const, ``NumLean.hasFwdDeriv_norm_sq]
  unless guarded == expectedGuarded do
    throwError "guarded production-rule set changed: expected={expectedGuarded}, actual={guarded}"
  forallTelescope universeRule.outputErasedConclusion fun locals _ => do
    let outputType ← inferType locals.back!
    unless locals[:locals.size - 1].any fun binder => outputType.containsFVar binder.fvarId! do
      throwError "dependent generated-output type was not preserved"
  match (← rule! db ``headlessHigh).diagnostic.patternDisposition with
  | .fallback reason => if reason.isEmpty then throwError "empty fallback reason"
  | .keyed _ => throwError "headless fallback diagnostic omitted its reason"

end NumLean.Tactic.FwdDerivSym.S3Test
