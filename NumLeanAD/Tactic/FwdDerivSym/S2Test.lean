import NumLeanAD.Tactic.FwdDerivSym
import NumLeanAD.Tactic.FwdDeriv.Dependency

namespace NumLean.Tactic.FwdDerivSym.S2Test

open Lean Meta

private def mkRight (xs : Array Expr) : MetaM Expr := do
  let mut result := xs.back!
  for i in [0:xs.size - 1] do
    result ← mkAppM ``Prod.mk #[xs[xs.size - 2 - i]!, result]
  pure result

private def checkCase (label : String) (leaves : Array Expr) (y : Expr)
    (expected : Array Bool) : MetaM Unit := do
  let x ← mkRight leaves
  let legacyContext ← NumLean.Tactic.FwdDeriv.flattenContext x
  let legacy ← ((NumLean.Tactic.FwdDeriv.analyzeDependencies legacyContext y).run {}).run' {}
  unless legacy.dependencies == expected do
    throwError "{label}: legacy fixture mismatch: {legacy.dependencies}"
  Lean.Meta.Sym.SymM.run do
    let x ← Lean.Meta.Sym.shareCommon x
    let y ← Lean.Meta.Sym.shareCommon y
    let context ← reflectProductContext x
    let contextId ← registerContext (← getLCtx)
    let result ← analyzeDependencyDAG contextId context y
    unless result.bits.toBools == expected do
      throwError "{label}: symbolic mask {result.bits.toBools} differs from legacy {expected}"

axiom fixture (a b c d : Nat) (pair : Nat × Nat) (p : Nat) : True
axiom heterogeneousFixture.{u, v} (α : Type u) (β : Type v) (a : α) (b : β) : True
axiom parallelFixture.{u, v, w, z} (α : Type u) (β : Type v) (Tα : Type w) (Tβ : Type z)
    (a : α) (b : β) (da : Tα) (db : Tβ) : True

run_meta do
  for (size, index) in #[(63, 62), (64, 63), (65, 64)] do
    let .ok bits := Internal.singletonBitsForTest size index
      | throwError "valid dependency bit {index}/{size} was rejected"
    unless bits.count == 1 && bits.contains index do
      throwError "dependency bit {index}/{size} crossed a word boundary incorrectly"
  for index in #[62, 63, 64] do
    let .ok bits := Internal.singletonBitsForTest 65 index
      | throwError "valid bit {index} was rejected"
    unless bits.contains index do throwError "bit {index} was not set"
  match Internal.singletonBitsForTest 64 64 with
  | .error _ => pure ()
  | .ok _ => throwError "out-of-bounds dependency bit constructor succeeded"

run_meta do
  let info ← getConstInfo ``fixture
  forallTelescope info.type fun vars _ => do
    let a := vars[0]!; let b := vars[1]!; let c := vars[2]!; let d := vars[3]!
    let pair := vars[4]!; let p := vars[5]!
    let leaves := #[a, b, c, d]
    checkCase "none" leaves p #[false, false, false, false]
    checkCase "first" leaves a #[true, false, false, false]
    checkCase "middle" leaves b #[false, true, false, false]
    checkCase "last" leaves d #[false, false, false, true]
    checkCase "all" leaves (← mkAppM ``Prod.mk #[a, ← mkAppM ``Prod.mk #[b,
      ← mkAppM ``Prod.mk #[c, d]]]) #[true, true, true, true]
    let sparse ← mkAppM ``Nat.add #[a, d]
    checkCase "sparse" leaves sparse #[true, false, false, true]
    let shared ← mkAppM ``Nat.add #[a, c]
    let repeated ← Lean.Meta.Sym.SymM.run do
      let shared ← Lean.Meta.Sym.shareCommon shared
      Lean.Meta.Sym.shareCommon (mkApp2 (mkConst ``Nat.add) shared shared)
    checkCase "repeated DAG" leaves repeated #[true, false, true, false]
    let nestedLet := Expr.letE `u (mkConst ``Nat) shared
      (Expr.letE `v (mkConst ``Nat) (.bvar 0) (mkApp2 (mkConst ``Nat.add) (.bvar 0) a) false) false
    checkCase "nested lets" leaves nestedLet #[true, false, true, false]
    -- Explicit products are flattened, but a product-valued free variable is one atomic leaf.
    checkCase "atomic product leaf" #[pair, a] pair #[true, false]

run_meta do
  let info ← getConstInfo ``heterogeneousFixture
  forallTelescope info.type fun vars _ => do
    let a := vars[2]!; let b := vars[3]!
    checkCase "heterogeneous universes" #[a, b] b #[false, true]

run_meta do
  let info ← getConstInfo ``fixture
  forallTelescope info.type fun vars _ => do
    let leaves := vars.extract 0 4
    let x ← mkRight leaves
    let y ← mkAppM ``Nat.add #[leaves[0]!, leaves[3]!]
    let lctx ← getLCtx
    let childLctx ← withLocalDeclD `cacheChild (mkConst ``Nat) fun _ => getLCtx
    Lean.Meta.Sym.SymM.run do
      let x ← Lean.Meta.Sym.shareCommon x
      let y ← Lean.Meta.Sym.shareCommon y
      let context ← reflectProductContext x
      let rootId ← registerContext lctx
      let childId ← registerContext childLctx
      let first ← analyzeDependencyDAG rootId context y
      let second ← analyzeDependencyDAG rootId context y
      let different ← analyzeDependencyDAG childId context y
      unless first.stats.cacheMisses == 1 && second.stats.cacheHits == 1 &&
          different.stats.cacheMisses == 1 do
        throwError "dependency cache did not enforce exact-context hit/miss semantics"

run_meta do
  let size := 65
  let type := (Array.range size).foldr (fun _ body => mkForall `x .default (mkConst ``Nat) body)
    (mkConst ``True)
  forallTelescope type fun leaves _ => do
    let x ← mkRight leaves
    let sparse ← mkAppM ``Nat.add #[leaves[62]!, leaves[64]!]
    let all ← mkRight leaves
    Lean.Meta.Sym.SymM.run do
      let context ← reflectProductContext (← Lean.Meta.Sym.shareCommon x)
      let contextId ← registerContext (← getLCtx)
      let sparseResult ← analyzeDependencyDAG contextId context (← Lean.Meta.Sym.shareCommon sparse)
      unless sparseResult.bits.count == 2 && sparseResult.bits.contains 62 &&
          sparseResult.bits.contains 64 && sparseResult.kind == .proper &&
          sparseResult.stats.cacheMisses == 1 do
        throwError "65-leaf sparse DAG failed cross-word union/count classification"
      let allResult ← analyzeDependencyDAG contextId context (← Lean.Meta.Sym.shareCommon all)
      unless allResult.bits.count == 65 && allResult.kind == .all &&
          allResult.stats.cacheMisses == 1 && allResult.stats.cacheHits == 0 do
        throwError "different y root reused the sparse dependency mask"

end NumLean.Tactic.FwdDerivSym.S2Test
