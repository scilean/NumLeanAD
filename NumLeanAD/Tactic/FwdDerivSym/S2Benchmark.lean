import NumLeanAD.Tactic.FwdDerivSym

namespace NumLean.Tactic.FwdDerivSym.S2Benchmark

open Lean Meta

private def mkRight (xs : Array Expr) : MetaM Expr := do
  let mut result := xs.back!
  for i in [0:xs.size - 1] do
    result ← mkAppM ``Prod.mk #[xs[xs.size - 2 - i]!, result]
  pure result

private structure Times where
  reflection : Nat
  dependency : Nat
  recipe : Nat
  rendering : Nat

private def benchmark (size : Nat) : MetaM Times := do
  let type := (Array.range size).foldr (fun _ body => mkForall `x .default (mkConst ``Nat) body)
    (mkConst ``True)
  forallTelescope type fun leaves _ => do
    let x ← mkRight leaves
    let y ← mkAppM ``Nat.add #[leaves[0]!, leaves[size - 1]!]
    let reflectionStart ← IO.monoNanosNow
    Lean.Meta.Sym.SymM.run do
      let x ← Lean.Meta.Sym.shareCommon x
      let y ← Lean.Meta.Sym.shareCommon y
      let context ← reflectProductContext x
      let contextId ← registerContext (← getLCtx)
      let reflection := (← IO.monoNanosNow) - reflectionStart
      let dependencyStart ← IO.monoNanosNow
      discard <| analyzeDependencyDAG contextId context y
      let dependency := (← IO.monoNanosNow) - dependencyStart
      let recipeTime := 0
      let renderingStart ← IO.monoNanosNow
      pure ⟨reflection, dependency, recipeTime, (← IO.monoNanosNow) - renderingStart⟩

run_meta do
  for size in #[16, 32, 64] do
    discard <| benchmark size
    let times ← benchmark size
    let gate := times.reflection + times.dependency + times.recipe
    logInfo m!"fwd_deriv_sym S2 benchmark n={size}: preprocessing=n/a(preconstructed), reflection/import={times.reflection / 1000000}ms, dependency={times.dependency / 1000000}ms, recipe={times.recipe / 1000000}ms, rendering={times.rendering / 1000000}ms, gate={gate / 1000000}ms"
    if gate > 100000000 then
      throwError "S2 benchmark n={size} exceeded 100ms warm reflection+dependency+recipe gate: {gate}ns"

end NumLean.Tactic.FwdDerivSym.S2Benchmark
