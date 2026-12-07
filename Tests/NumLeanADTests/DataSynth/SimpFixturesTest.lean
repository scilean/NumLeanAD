/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADTests.Bench.Harness

/-!
# User-level fixtures of the propositional tier
-/

open Lean Meta Elab NumLeanAD NumLeanAD.DataSynth NumLeanADTests

meta section

/-- Synthesizes the forward derivative of `f : ℝ → _` (tier on), kernel-checks the proof and
returns `f'`, which `#guard_msgs` prints. -/
def fwdOut (stx : TSyntax `term) : MetaM Expr := do
  let f ← Term.TermElabM.run' do instantiateMVars (← Term.elabTermAndSynthesize stx none)
  let goal ← Bench.mkPre ``NumLeanAD.HasFwdFDeriv (mkConst ``Real) f
  let r ← synthFwd goal
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.simpFixtures.thm, levelParams := [], type := mkApp goal r.out,
      value := r.proof }
  unless Bench.countTrivialLets r.out == 0 do throwError "a trivial binding in{indentExpr r.out}"
  return r.out

/-- The bindings of `f'` are at most `n`. -/
def fwdAtMost (n : Nat) (stx : TSyntax `term) : MetaM Expr := do
  let e ← fwdOut stx
  unless Bench.countLets e ≤ n do throwError "{Bench.countLets e} bindings in{indentExpr e}"
  return e

-- (1) the tangent of a constant through `+` and `*`: no `* 0`, `+ 0` or atom-valued binding
/--
info: fun x x' =>
  let y₁ := x * 2;
  let y₂ := 2 * x';
  let y₁ := y₁ + 3;
  let y₁_1 := y₁ * y₁;
  let y₂ := y₁ * y₂ + y₁ * y₂;
  (y₁_1, y₂)
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← fwdAtMost 5 (← `(fun x : ℝ => let a := x * 2; let b := a + 3; b * b))}"

-- (2) `x * 0 + x` is the atom `x` on the primal and the tangent side: the pair is never built, its
-- projections are `x` and `y₁`
/--
info: fun x x' =>
  let y₁ := x * x;
  let y₂ := x * x' + x * x';
  let y₁_1 := x * y₁;
  let y₂ := x * y₂ + y₁ * x';
  (y₁_1, y₂)
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← fwdAtMost 4 (← `(fun x : ℝ => let p := (x * 0 + x, x * x); p.1 * p.2))}"

-- (3) a binding that becomes zero disappears with its dependents (the tangent binder is the
-- engine's `x'`; `dx` was the rule template's name, alpha-shared in while templates were hash-consed)
/-- info: fun x x' => (x, x') -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← fwdAtMost 0
    (← `(fun x : ℝ => let a := x * 0; let b := a * a; let c := b * x; x + c))}"

-- (4) a user theorem in the set, scoped to a section: inside it `Real.sin 0` is `0` and the whole
-- value collapses, outside the binding is back
section
attribute [local data_synth_simp] Real.sin_zero
/-- info: fun x x' => (x, x') -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← fwdAtMost 0 (← `(fun x : ℝ => Real.sin (x * 0) + x))}"
end

/--
info: fun x x' =>
  let x₁ := Real.sin 0;
  let y₁ := x₁ + x;
  (y₁, x')
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← fwdAtMost 2 (← `(fun x : ℝ => Real.sin (x * 0) + x))}"

end
