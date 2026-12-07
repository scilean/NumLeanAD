/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean

/-!
# `silent_sorry`: tests only

`silentSorry : α` proves anything, as `sorry` does, without the `declaration uses sorry` warning: a
test closes with it the side conditions it is not about (a division's `x * x ≠ 0` in a check of
the engine's shape), so that the build is silent and every remaining warning is real. It is an
axiom of the test libraries; the engine and the rule libraries never import this module, and
`#print axioms` shows it wherever it was used. The tactic `silent_sorry` is `exact silentSorry`.
-/

public section

namespace NumLeanADTests

universe u

/-- A proof of anything, unreported. Tests only. -/
axiom silentSorry {α : Sort u} : α

/-- `silentSorry` at the proposition `p`, as a term (`Expr`). -/
def mkSilentSorry (p : Lean.Expr) : Lean.Expr :=
  Lean.mkApp (Lean.mkConst ``silentSorry [Lean.Level.zero]) p

/-- `silent_sorry`: close the goal without proof and without the `declaration uses sorry` warning.

Tests only (`Tests/NumLeanADTests/SilentSorry.lean`, never imported by the libraries): for side
conditions a test is not about, e.g. `simp (disch := silent_sorry) only [revFDeriv_simproc]` on
`log (x * x)`, whose `x * x ≠ 0` does not hold everywhere. The build then stays free of warnings,
so every warning left is real. `#print axioms` shows `silentSorry` wherever it was used. -/
macro "silent_sorry" : tactic => `(tactic| exact NumLeanADTests.silentSorry)

end NumLeanADTests
