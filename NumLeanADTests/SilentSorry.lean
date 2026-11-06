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

/-- Closes the goal with `silentSorry`. Tests only. -/
macro "silent_sorry" : tactic => `(tactic| exact NumLeanADTests.silentSorry)

end NumLeanADTests
