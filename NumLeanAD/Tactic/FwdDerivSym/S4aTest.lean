import NumLeanAD.Tactic.FwdDerivSym.RuleCompiler

namespace NumLean.Tactic.FwdDerivSym.S4aTest

open Lean Meta NumLean.Tactic.FwdDerivSym.S4a

opaque fixtureFn (c x dx : ℝ) : ℝ → ℝ
opaque c0 : ℝ
opaque x0 : ℝ
opaque dx0 : ℝ

@[fwd_deriv 2000] axiom fixtureRule (c x dx : ℝ) :
  NumLean.HasFwdDeriv ℝ (fixtureFn c x dx) x (c + x) (x, dx)
    (let y := c + x; (y, dx))

axiom undeterminedRule (c x dx hidden : ℝ) :
  NumLean.HasFwdDeriv ℝ (fixtureFn c x dx) x hidden (x, dx) (hidden, dx)

axiom propositionRule (P : Prop) (h : P) (c x dx : ℝ) :
  NumLean.HasFwdDeriv ℝ (fixtureFn c x dx) x x (x, dx) (x, dx)

opaque higherOrderFn (f : ℝ → ℝ) : ℝ → ℝ

axiom higherOrderRule (f : ℝ → ℝ) (x dx : ℝ) :
  NumLean.HasFwdDeriv ℝ (higherOrderFn f) x x (x, dx) (x, dx)

private def nat (n : Nat) : ClosedExpr := .lit (.natVal n)

private def testContext : ContextKey := { id := { index := 7 }, fingerprint := hash ([] : List FVarId) }

private def expectReject (name : Name) : MetaM Unit := do
  let rejected ← try discard <| compileClosedRule testContext name; pure false catch _ => pure true
  unless rejected do throwError "S4a accepted unsupported rule {name}"

private def mctxSignature : MetaM (Nat × Nat × Nat × Nat × Nat) := do
  let m ← getMCtx
  pure (m.mvarCounter, m.decls.toList.length, m.eAssignment.toList.length,
    m.lAssignment.toList.length, m.dAssignment.toList.length)

private def failed : Except α β → Bool
  | .error _ => true
  | .ok _ => false

run_meta do
  let sentinel ← mkFreshExprMVar (mkConst ``Nat)
  let before ← mctxSignature
  let rule ← compileClosedRule testContext ``fixtureRule
  unless (← mctxSignature) == before do throwError "successful compilation changed the full meta-state signature"
  unless rule.termVarCount == 3 do throwError "fixture binder count changed"
  unless rule.typeCheckMask.size == rule.termVarCount && rule.typeCheckMask.all (!·) do
    throwError "accepted fixture lost or requires deferred type-check metadata"

  let target ← mkAppM ``fixtureFn #[mkConst ``c0, mkConst ``x0, mkConst ``dx0]
  let target ← whnf target
  let (targetContext, closedTarget) ← match closeTarget testContext.id #[] [] target with
    | .ok value => pure value
    | .error reason => throwError reason
  let some assignment := matchClosed rule.context targetContext rule.pattern closedTarget
      rule.termVarCount rule.universeVarCount
    | throwError "closed fixture pattern did not match"
  unless assignment.terms.all (·.isSome) do throwError "fixture left a term binder unassigned"
  unless assignment.universes.all (·.isSome) do throwError "fixture left a universe unassigned"
  let actual ← match executeOutput rule.context rule.outputProgram assignment with
    | .ok value => pure value
    | .error reason => throwError reason

  -- Reopen Sym.Pattern only in this test oracle and require conversion/match assignment parity.
  let (oracle, _) ← Lean.Meta.Sym.mkPatternFromDeclWithKey ``fixtureRule fun conclusion => do
    let conclusion ← whnf conclusion
    pure (conclusion.getAppArgs[14]!, conclusion.getAppArgs[18]!)
  let some oracleResult ← Lean.Meta.Sym.SymM.run (oracle.match? target)
    | throwError "Sym.Pattern oracle rejected the fixture"
  unless oracleResult.args.size == assignment.terms.size && oracleResult.us.length == assignment.universes.size do
    throwError "custom/Sym assignment dimensions differ"
  for h : i in [:oracleResult.args.size] do
    let (_, oracleArg) ← match closeTarget testContext.id #[] [] oracleResult.args[i] with
      | .ok value => pure value
      | .error reason => throwError reason
    let some customArg := assignment.terms[i]!
      | throwError "custom assignment {i} is missing"
    let customArg ← match translateScope customArg.sourceDepth 0 customArg.expr with
      | .ok value => pure value
      | .error reason => throwError reason
    unless customArg == oracleArg do throwError "term assignment {i} differs from Sym oracle"

  let proof ← mkAppM ``fixtureRule #[mkConst ``c0, mkConst ``x0, mkConst ``dx0]
  let expectedExpr := (← whnf (← inferType proof)).getAppArgs[18]!
  let (_, expected) ← match closeTarget testContext.id #[] [] expectedExpr with
    | .ok value => pure value
    | .error reason => throwError reason
  unless actual == expected do
    throwError "closed output differs from the reopened fixture ydy oracle"

  -- Exact elaborated constants are intentionally not asserted; the output must retain the let.
  match actual with
  | .letE _ _ _ _ false => pure ()
  | _ => throwError "output execution did not preserve the expected ydy let: {repr actual}"
  unless !(← sentinel.mvarId!.isAssigned) do
    throwError "S4a compilation/matching mutated caller metavariable state"

run_meta do
  let repeated : ClosedExpr := .app (.ruleVar { index := 0 }) (.ruleVar { index := 0 })
  unless (matchClosed testContext testContext repeated (.app (nat 1) (nat 1)) 1 0).isSome do
    throwError "equal repeated variable was rejected"
  unless (matchClosed testContext testContext repeated (.app (nat 1) (nat 2)) 1 0).isNone do
    throwError "unequal repeated variable was accepted"

  let binderPattern : ClosedExpr := .lam `x (.sort .zero) (.bvar 0) .default
  let alphaTarget : ClosedExpr := .lam `renamed (.sort .zero) (.bvar 0) .default
  unless (matchClosed testContext testContext binderPattern alphaTarget 0 0).isSome do
    throwError "alpha-equivalent binders did not match"
  let implicitTarget : ClosedExpr := .lam `renamed (.sort .zero) (.bvar 0) .implicit
  unless (matchClosed testContext testContext binderPattern implicitTarget 0 0).isNone do
    throwError "binderInfo mismatch was accepted"

  unless (matchClosed testContext testContext (.contextSlot 1) (.contextSlot 1) 0 0).isSome &&
      (matchClosed testContext testContext (.contextSlot 1) (.contextSlot 0) 0 0).isNone do
    throwError "context slots were not matched by index"

  let levels : ClosedExpr := .sort (.max (.ruleVar { index := 0 })
    (.imax (.ruleVar { index := 1 }) (.succ .zero)))
  let target : ClosedExpr := .sort (.max (.succ .zero) (.imax .zero (.succ .zero)))
  let some a := matchClosed testContext testContext levels target 0 2 | throwError "max/imax universe match failed"
  unless a.universes.all (·.isSome) do throwError "universe assignment was incomplete"

  let missing := executeOutput testContext (.ruleVar { index := 0 }) (Assignment.empty testContext 1 0)
  match missing with
  | .error _ => pure ()
  | .ok _ => throwError "missing output assignment did not fail"

  let otherContext : ContextKey := { id := { index := 8 }, fingerprint := testContext.fingerprint }
  unless (matchClosed testContext otherContext (nat 1) (nat 1) 0 0).isNone do
    throwError "matcher reused a rule across context identities"
  unless failed (executeOutput otherContext (nat 1) (Assignment.empty testContext 0 0)) do
    throwError "output execution reused an assignment across contexts"

run_meta do
  -- The same outer binder appears at depth one and depth two; translation must shift 0 to 1.
  let p : ClosedExpr := .lam `x (.sort .zero)
    (.app (.ruleVar { index := 0 }) (.lam `y (.sort .zero) (.ruleVar { index := 0 }) .default)) .default
  let good : ClosedExpr := .lam `x (.sort .zero)
    (.app (.bvar 0) (.lam `y (.sort .zero) (.bvar 1) .default)) .default
  let capture : ClosedExpr := .lam `x (.sort .zero)
    (.app (.bvar 0) (.lam `y (.sort .zero) (.bvar 0) .default)) .default
  unless (matchClosed testContext testContext p good 1 0).isSome do
    throwError "binder-depth-aware repeated match rejected a valid inward shift"
  unless (matchClosed testContext testContext p capture 1 0).isNone do
    throwError "binder-depth-aware repeated match allowed capture"

  let forallP : ClosedExpr := .forallE `x (.sort .zero) (.ruleVar { index := 0 }) .default
  let some forallA := matchClosed testContext testContext forallP
      (.forallE `x (.sort .zero) (.bvar 0) .default) 1 0
    | throwError "forall capture fixture did not match"
  unless failed (executeOutput testContext (.ruleVar { index := 0 }) forallA) do
    throwError "moving a forall-bound assignment outward did not reject dangling reference"

  let letP : ClosedExpr := .letE `x (.sort .zero) (nat 1) (.ruleVar { index := 0 }) false
  let some letA := matchClosed testContext testContext letP
      (.letE `x (.sort .zero) (nat 1) (.bvar 0) false) 1 0
    | throwError "let capture fixture did not match"
  let inward : ClosedExpr := .lam `z (.sort .zero)
    (.lam `w (.sort .zero) (.ruleVar { index := 0 }) .default) .default
  let shifted ← match executeOutput testContext inward letA with
    | .ok value => pure value
    | .error reason => throwError reason
  unless shifted == (.lam `z (.sort .zero)
      (.lam `w (.sort .zero) (.bvar 1) .default) .default : ClosedExpr) do
    throwError "moving a let-bound assignment inward shifted incorrectly"

  unless failed (translateScope 0 0 (.bvar 0)) do
    throwError "dangling assignment passed scope translation"
  let malformed := { Assignment.empty testContext 1 0 with
    terms := #[some { expr := .bvar 0, sourceDepth := 0 }] }
  unless failed (executeOutput testContext (.ruleVar { index := 0 }) malformed) do
    throwError "malformed assignment vector produced output"

run_meta do
  withLocalDeclD `slot (mkConst ``Nat) fun slot => do
    unless failed (contextKey { index := 0 } #[slot.fvarId!, slot.fvarId!]) do
      throwError "duplicate context slots were accepted"
  let rawParam := Expr.sort (.param `unlisted)
  unless failed (closeTarget { index := 0 } #[] [] rawParam) do
    throwError "unlisted target universe parameter was accepted"
  unless (closeTarget { index := 0 } #[] [`unlisted] rawParam).isOk do
    throwError "indexed target universe parameter policy was rejected"

run_meta do
  let before ← mctxSignature
  expectReject ``undeterminedRule
  unless (← mctxSignature) == before do throwError "failed compilation changed the full meta-state signature"
  expectReject ``propositionRule
  expectReject ``higherOrderRule

run_meta do
  let registered := NumLean.Tactic.FwdDeriv.registeredTheorems (← getEnv)
  let production := registered.filter fun info => info.name != ``fixtureRule
  let mut rejected : Nat := 0
  for info in production do
    try
      discard <| compileClosedRule testContext info.name
    catch _ =>
      rejected := rejected + 1
  logInfo m!"S4a strict production audit: rejected={rejected}, total={production.size}"

end NumLean.Tactic.FwdDerivSym.S4aTest
