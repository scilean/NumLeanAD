/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Fwd

/-!
# One derivation, one kernel check, for the consumers of a scope

`autodiff` asks the engine for the same derivative twice: the program `foo.revDeriv` is the output
of `revFDeriv_simproc` on the body of `foo`, and the theorem `HasRevFDeriv R foo foo.revDeriv` is
proved by `data_synth` on the same body. Each used to synthesize it, and each proof went to the
kernel whole (the equation of `rewrite_by` as an auxiliary theorem, then the theorem), which was two
syntheses and two kernel checks of the largest terms of the file (`docs/design/engine.md`, "The kernel's cost").

Inside `withMemo`, a derivation is kept by its goal (the relation applied to all but the output:
equal goals are the same term, free variables included, when the consumers work in one local
context), with its proof abstracted as an auxiliary theorem over the local context: the kernel
checks it once, there, and every consumer holds the theorem applied to the context's variables.
The table lives in the environment, like the auxiliary theorems it names: a branch of the
elaboration that has an entry has its theorem. Outside `withMemo` nothing is kept.
`set_option trace.data_synth.memo true` shows which derivations were synthesized and which taken
from the table.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta

/-- The derivations of the current scope: goal ↦ output and proof (an auxiliary theorem applied). -/
structure MemoState where
  depth : Nat := 0
  table : Std.HashMap Expr (Expr × Expr) := {}
  deriving Inhabited

initialize registerTraceClass `data_synth.memo

initialize memoExt : EnvExtension MemoState ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- `k` with the engine's derivations kept and shared (module doc); the table is dropped at the
end of the outermost scope. -/
def withMemo {m : Type → Type} {α : Type} [Monad m] [MonadEnv m] [MonadFinally m] (k : m α) : m α := do
  modifyEnv (memoExt.modifyState · fun s => { s with depth := s.depth + 1 })
  try k
  finally
    modifyEnv (memoExt.modifyState · fun s =>
      if s.depth ≤ 1 then {} else { s with depth := s.depth - 1 })

/-- `synth`, the engine on the goal `pre`, through the table of the scope if there is one. -/
def memoized (pre : Expr) (synth : MetaM Result) : MetaM Result := do
  unless (memoExt.getState (← getEnv)).depth > 0 do return ← synth
  let pre ← instantiateMVars pre
  if pre.hasMVar then return ← synth
  if let some (f', proof) := (memoExt.getState (← getEnv)).table[pre]? then
    trace[data_synth.memo] "taken from the table: {pre.getAppFn}"
    return { «out» := f', proof, stats := {} }
  trace[data_synth.memo] "synthesized: {pre.getAppFn}"
  let r ← synth
  let f' ← instantiateMVars r.out
  let proof ← mkAuxTheorem (mkApp pre f') (← instantiateMVars r.proof) (zetaDelta := true)
  modifyEnv (memoExt.modifyState · fun s => { s with table := s.table.insert pre (f', proof) })
  return { r with «out» := f', proof }

end NumLeanAD.DataSynth
