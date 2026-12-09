/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public import NumLeanADKernel.Fwd.ExprCorrect

/-!
# `@[kernel_fwd_rule]`: the registered derivative rules of primitives

The derivative rule of a primitive is registered by tagging **the proof that it is right**:

```lean
@[kernel_fwd_rule] theorem fmaRule_correct : fmaRule.Correct := …
```

so a registered rule is a proved rule, and any module may register the rule of a primitive that another module
defined. Two terms read the register, at the place where they are written:

* `fwd_rules%` is the list of the registered rules, a `List PrimRule`: `k.fwd (rules := fwd_rules%)`;
* `fwd_rules_correct%` is the proof `∀ r ∈ fwd_rules%, r.Correct`, the hypothesis of the theorems of forward mode.

Both list the rules registered in the modules imported where the term is elaborated, in the order of
registration, so they agree with each other in one file. A statement about `k.fwd (rules := fwd_rules%)` is about
the rules known at the statement; a rule registered later does not change it.
-/

@[expose] public section

namespace NumLean.KernelLang

theorem PrimRule.correct_nil : ∀ r ∈ ([] : List PrimRule), r.Correct := by
  intro r hr
  cases hr

theorem PrimRule.correct_cons {a : PrimRule} {l : List PrimRule} (ha : a.Correct) (hl : ∀ r ∈ l, r.Correct) :
    ∀ r ∈ a :: l, r.Correct := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | h
  · exact ha
  · exact hl r h

end NumLean.KernelLang

end

public meta section

open Lean Meta Elab Term

namespace NumLean.KernelLang

/-- The names of the registered proofs `r.Correct`. -/
initialize fwdRuleExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension
    { addEntryFn := Array.push, addImportedFn := fun as => as.foldl (· ++ ·) #[] }

initialize registerBuiltinAttribute {
  name := `kernel_fwd_rule
  descr := "registers the derivative rule `r` of a primitive, on a theorem `r.Correct`"
  add := fun decl _ kind => do
    unless kind == AttributeKind.global do
      throwError "`@[kernel_fwd_rule]` is a global attribute"
    let info ← getConstInfo decl
    unless info.levelParams.isEmpty && info.type.isAppOfArity ``PrimRule.Correct 1 do
      throwError "`@[kernel_fwd_rule]` is for a theorem of the form `r.Correct` with `r : PrimRule`, not{indentExpr info.type}"
    modifyEnv (fwdRuleExt.addEntry · decl) }

/-- The registered proofs, in the order of registration. -/
def fwdRuleDecls : CoreM (Array Name) := return fwdRuleExt.getState (← getEnv)

/-- The list of the registered derivative rules of primitives (`@[kernel_fwd_rule]`). -/
elab "fwd_rules%" : term => do
  let rules ← (← fwdRuleDecls).mapM fun d => return (← getConstInfo d).type.appArg!
  mkListLit (Lean.mkConst ``PrimRule) rules.toList

/-- The proof that every registered derivative rule is right: `∀ r ∈ fwd_rules%, r.Correct`. -/
elab "fwd_rules_correct%" : term => do
  let mut pf : Lean.Expr := Lean.mkConst ``PrimRule.correct_nil
  for d in (← fwdRuleDecls).reverse do
    pf ← mkAppM ``PrimRule.correct_cons #[Lean.mkConst d, pf]
  return pf

end NumLean.KernelLang
