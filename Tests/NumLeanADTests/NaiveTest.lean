/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADTests.Naive
meta import NumLeanADTests.Bench.Generators

open Lean Meta Elab Term NumLeanADTests ComplexConjugate

meta section

/-- Runs the naive synthesizer on `f`, then kernel-checks the theorem `rel ℝ f f' := proof` once.
Returns `f'`. -/
def naiveCheck (rel : Name) (f : Expr) : MetaM Expr := do
  let K := Lean.mkConst ``Real
  let (f', proof) ← Naive.synth rel K f
  let type ← mkAppM rel #[K, f, f']
  -- synchronously, so that a kernel error is thrown here
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.naiveCheck.thm, levelParams := [], type, value := proof }
  return f'

/-- `naiveCheck` on an elaborated term, optionally comparing `f'` with `expected` up to defeq. -/
def naiveCheckTerm (rel : Name) (f : TermElabM Term) (expected : Option (TermElabM Term) := none) :
    TermElabM Unit := do
  let f ← instantiateMVars (← elabTermAndSynthesize (← f) none)
  let f' ← naiveCheck rel f
  if let some expected := expected then
    let expected ← instantiateMVars (← elabTermAndSynthesize (← expected) (← inferType f'))
    unless ← isDefEq f' expected do
      throwError "naive synth: unexpected derivative of{indentExpr f}\ngot{indentExpr f'
        }\ninstead of{indentExpr expected}"

-- hand-written inputs; the first three are compared with the expected derivative
#eval show TermElabM Unit from do
  let rel := ``NumLeanAD.HasFwdFDeriv
  naiveCheckTerm rel `(fun x : ℝ => x * x + Real.sin x)
    (some `(fun x dx => (x * x + Real.sin x, x * dx + x * dx + dx * Real.cos x)))
  naiveCheckTerm rel `(fun x : ℝ => let y := x * x; y + x)
    (some `(fun x dx => (x * x + x, x * dx + x * dx + dx)))
  naiveCheckTerm rel `(fun x : ℝ × ℝ => (x.1 * x.2, Real.exp x.2))
    (some `(fun x dx =>
      ((x.1 * x.2, Real.exp x.2), (x.1 * dx.2 + x.2 * dx.1, dx.2 * Real.exp x.2))))
  naiveCheckTerm rel `(fun x : ℝ => x / (x * x))
  naiveCheckTerm rel `(fun x : ℝ => -x - x)
  naiveCheckTerm rel `(fun x : ℝ => x • x)
  naiveCheckTerm rel `(fun x : ℝ => Real.cos (Real.exp (x * x)) / 2)
  naiveCheckTerm rel
    `(fun x : ℝ × ℝ × ℝ => let y := x.2.1 • x.2.2; (-y, x.1 - y, (3 : ℝ)))

-- a wrong expected derivative is rejected, and a missing rule is reported by the head of the body
#eval show TermElabM Unit from do
  let rel := ``NumLeanAD.HasFwdFDeriv
  let fails (x : TermElabM Unit) (msg : String) : TermElabM Unit := do
    let some e ← try x; pure none catch e => pure (some e)
      | throwError "naive synth: the failure '{msg}' did not happen"
    unless (← e.toMessageData.toString).contains msg do throw e
  fails (msg := "unexpected derivative") <|
    naiveCheckTerm rel `(fun x : ℝ => x * x) (some `(fun x dx => (x * x, dx)))
  fails (msg := "no rule for Real.sqrt") <| naiveCheckTerm rel `(fun x : ℝ => Real.sqrt x + x)

-- the benchmark families
#eval show MetaM Unit from do
  for fam in Bench.families do
    for n in [2, 4, 8] do
      discard <| naiveCheck ``NumLeanAD.HasFwdFDeriv (← fam.gen n)

-- reverse mode: the same inputs for both relations, two of them with the expected pullback
#eval show TermElabM Unit from do
  for rel in [``NumLeanAD.HasRevFDeriv, ``NumLeanAD.HasRevFDerivUpdate] do
    naiveCheckTerm rel `(fun x : ℝ => let y := x * x; y + x)
    naiveCheckTerm rel `(fun x : ℝ × ℝ => (x.1 * x.2, Real.exp x.2))
  let rel := ``NumLeanAD.HasRevFDeriv
  naiveCheckTerm rel `(fun x : ℝ => x * x + Real.sin x)
    (some `(fun x => (x * x + Real.sin x,
      fun dy => conj x • dy + conj x • dy + dy * Real.cos x)))
  naiveCheckTerm rel `(fun x : ℝ => -x - x) (some `(fun x => (-x - x, fun dy => -dy + -dy)))
  let rel := ``NumLeanAD.HasRevFDerivUpdate
  naiveCheckTerm rel `(fun x : ℝ => x * x + Real.sin x)
  naiveCheckTerm rel `(fun x : ℝ => -x - x)

#eval show MetaM Unit from do
  for fam in Bench.families do
    if ["composition chain", "let chain", "diamond", "repeated squaring"].contains fam.name then
      for n in [2, 4, 8] do
        discard <| naiveCheck ``NumLeanAD.HasRevFDeriv (← fam.gen n)

end
