import NumLeanAD.Tactic.FwdDeriv.Dependency

namespace NumLean.Tactic.FwdDeriv.Test

open Lean Meta

private def expectAnalysis
    (label : String) (actual : DependencyAnalysis)
    (dependencies : Dependencies) (kind : DependencyKind) : MetaM Unit := do
  unless actual.dependencies == dependencies do
    throwError "{label}: expected dependency bits {repr dependencies}, got {repr actual.dependencies}"
  unless actual.kind == kind do
    throwError "{label}: expected dependency kind {repr kind}, got {repr actual.kind}"

private def runAnalysis (context : ContextDescriptor) (y : Expr) (state : State := {}) : MetaM (DependencyAnalysis × State) :=
  ((analyzeDependencies context y).run {}).run state

axiom dependencyFixture (a b c d p : Nat) : True

run_meta do
  let fixtureInfo ← getConstInfo ``dependencyFixture
  forallTelescope fixtureInfo.type fun variables _ => do
    let a := variables[0]!
    let b := variables[1]!
    let c := variables[2]!
    let d := variables[3]!
    let p := variables[4]!

    let singleton ← flattenContext a
    unless singleton.leaves == #[a] do
      throwError "singleton context did not preserve its only leaf"
    let (single, _) ← runAnalysis singleton a
    expectAnalysis "singleton/all" single #[true] .all

    let cd ← mkAppM ``Prod.mk #[c, d]
    let bcd ← mkAppM ``Prod.mk #[b, cd]
    let x ← mkAppM ``Prod.mk #[a, bcd]
    let context ← flattenContext x
    unless context.leaves == #[a, b, c, d] do
      throwError "right-associated context order was not preserved"

    let (noneResult, _) ← runAnalysis context p
    expectAnalysis "none/unrelated parameter" noneResult #[false, false, false, false] .none

    let ab ← mkAppM ``Nat.add #[a, b]
    let cdSum ← mkAppM ``Nat.add #[c, d]
    let allExpr ← mkAppM ``Nat.add #[ab, cdSum]
    let (all, _) ← runAnalysis context allExpr
    expectAnalysis "all" all #[true, true, true, true] .all

    let contiguousExpr ← mkAppM ``Nat.add #[b, c]
    let (contiguous, _) ← runAnalysis context contiguousExpr
    expectAnalysis "contiguous subset" contiguous #[false, true, true, false] .proper

    let sparseExpr ← mkAppM ``Nat.add #[a, d]
    let (sparse, _) ← runAnalysis context sparseExpr
    expectAnalysis "sparse subset" sparse #[true, false, false, true] .proper

    let sharedValue ← mkAppM ``Nat.add #[a, c]
    let leadingLet := Expr.letE `shared (mkConst ``Nat) sharedValue
      (mkApp (.const ``Nat.succ []) (.bvar 0)) false
    let (letResult, letState) ← runAnalysis context leadingLet
    expectAnalysis "leading let" letResult #[true, false, true, false] .proper
    unless leadingLet.isLet do
      throwError "dependency analysis unexpectedly eliminated a leading let"
    let (cached, cachedState) ← runAnalysis context leadingLet letState
    expectAnalysis "cached leading let" cached #[true, false, true, false] .proper
    unless cachedState.statistics.dependencyCacheHits == 1 do
      throwError "expected one dependency-cache hit, got {cachedState.statistics.dependencyCacheHits}"

    let leftPair ← mkAppM ``Prod.mk #[a, b]
    let leftAssociated ← mkAppM ``Prod.mk #[leftPair, c]
    let malformedRejected ← try
      discard <| flattenContext leftAssociated
      pure false
    catch _ => pure true
    unless malformedRejected do
      throwError "accepted a left-associated context"

    let duplicateTail ← mkAppM ``Prod.mk #[a, a]
    let duplicateRejected ← try
      discard <| flattenContext duplicateTail
      pure false
    catch _ => pure true
    unless duplicateRejected do
      throwError "accepted a context with duplicate leaves"

end NumLean.Tactic.FwdDeriv.Test
