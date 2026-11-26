/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD

/-!
# The simplification set: the default theorems, `rewriteValue`, counts and scoping
-/

open Lean Meta Elab NumLeanAD NumLeanAD.DataSynth

meta section

/-- Elaborates the term `s` in the current local context. -/
def elabIn (s : Syntax) : MetaM Expr :=
  Term.TermElabM.run' do
    let e ← Term.elabTerm s none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

/-- The number of entries of `Meta`'s instance cache. -/
def instCount : MetaM Nat :=
  instCacheSize

/-- The sizes of the `Sym` pair cache and of `Meta`'s instance cache. -/
def counts : Sym.SymM (Nat × Nat) :=
  return ((← get).defEqI.toList.length, ← instCount)

/-- Runs `k` with fresh real variables `y z dy dz`. -/
def withVars [Inhabited α] (k : Array Expr → MetaM α) : MetaM α :=
  withLocalDeclsDND (#[`y, `z, `dy, `dz].map (·, mkConst ``Real)) k

/-- `rewriteValue` of `e` must give `rhs` (up to the instance path of a `0`), with a proof that passes `Meta.check` and the kernel. -/
def expectRewrite (xs : Array Expr) (e rhs : Expr) : MetaM Unit := do
  let thms ← DataSynth.getSimpTheorems
  let some (e', h) ← Sym.SymM.run (rewriteValue thms e) | throwError "no rewrite of {e}"
  unless ← isDefEq e' rhs do throwError "{e} became{indentExpr e'}\nexpected{indentExpr rhs}"
  Meta.check h
  unless ← isDefEq (← inferType h) (← mkEq e e') do throwError "wrong type of the proof of {e}"
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.simpTest.thm, levelParams := [],
      type := ← mkForallFVars xs (← mkEq e e'), value := ← mkLambdaFVars xs h }

-- the set contains the 16 default theorems and the 8 zero-operand lemmas of `dot` and the products `*ᵥ`, NumLean's
-- `zero_add`, `add_zero` (`Rules/NumLean/Dot.lean`, `Scalar.lean`, …), `VecTangent.col_zero`, and the
-- three zero laws of a sparse batch (`Rules/NumLean/VecFwdSparse.lean`), and `normed_zero_add`,
-- `normed_add_zero` (`Rules/NumLean/SmallTensor/Rules.lean`), and `sparseMatMul_zero_right`
-- (`Rules/NumLean/SparseMatMul.lean`)
#eval show MetaM Unit from do
  let thms ← DataSynth.getSimpTheorems
  let n := thms.thms.toArray.size
  unless n == 33 do throwError "{n} theorems"
  withVars fun _ => do
    let e ← elabIn (← `((0 : ℝ) + $(mkIdent `y)))
    let e ← Sym.SymM.run (Sym.share e)
    let ms := thms.getMatch (← getMCtx) e
    -- (NumLean's `LawfulAddMonoidOps.zero_add` and `normed_zero_add` have the same keys: the
    -- instances are not keys)
    unless ms.map (·.expr) == #[mkConst ``zero_add,
        mkConst ``NumLean.LawfulAddMonoidOps.zero_add, mkConst ``NumLeanAD.normed_zero_add] do
      throwError "matches {ms.map (·.expr)}"

-- the six rewrites
#eval show MetaM Unit from withVars fun xs => do
  let y := mkIdent `y; let z := mkIdent `z; let dy := mkIdent `dy
  let cases ← #[(← `($y * 0 + $z * $dy), ← `($z * $dy)), (← `($dy + 0), ← `($dy)),
    (← `(0 * $y + $y * 1), ← `($y)), (← `(-(0 : ℝ)), ← `((0 : ℝ))),
    (← `((0 : ℝ) • $y), ← `((0 : ℝ))), (← `($y / 1), ← `($y))].mapM fun (a, b) =>
      return (← elabIn a, ← elabIn b)
  for (e, rhs) in cases do expectRewrite xs e rhs

-- a value where nothing fires: no pair comparison, no instance synthesis
#eval show MetaM Unit from withVars fun _ => do
  let e ← elabIn (← `($(mkIdent `y) * $(mkIdent `dz) + $(mkIdent `z) * $(mkIdent `dy)))
  let thms ← DataSynth.getSimpTheorems
  let before := (← instCount)
  let (r, defEq) ← Sym.SymM.run do
    let r ← rewriteValue thms e
    return (r, (← get).defEqI.toList.length)
  unless r.isNone do throwError "rewritten"
  unless defEq == 0 do throwError "{defEq} pair comparisons"
  unless (← instCount) == before do
    throwError "instances synthesized"

-- repeating a firing rewrite on fresh variables adds no pair comparison and no instance
#eval show MetaM Unit from do
  let thms ← DataSynth.getSimpTheorems
  let c ← withVars fun _ => do
    let e ← elabIn (← `($(mkIdent `y) * 0 + $(mkIdent `z) * $(mkIdent `dy)))
    let e' ← elabIn (← `($(mkIdent `dz) * 0 + $(mkIdent `y) * $(mkIdent `z)))
    Sym.SymM.run do
      unless (← rewriteValue thms e).isSome do throwError "no rewrite"
      let c₁ ← counts
      unless c₁.1 > 0 && c₁.2 > 0 do throwError "nothing counted: {c₁.1}, {c₁.2}"
      unless (← rewriteValue thms e').isSome do throwError "no rewrite"
      return (c₁, ← counts)
  unless c.1 == c.2 do throwError "counts grew: {c.1.1}, {c.1.2} to {c.2.1}, {c.2.2}"

-- a lambda argument is left alone
#eval show MetaM Unit from withVars fun _ => do
  withLocalDeclD `g (← mkArrow (← mkArrow (mkConst ``Real) (mkConst ``Real)) (mkConst ``Real)) fun _ => do
    let e ← elabIn (← `($(mkIdent `g) (fun t : ℝ => t * 0 + $(mkIdent `y))))
    unless (← Sym.SymM.run (rewriteValue (← DataSynth.getSimpTheorems) e)).isNone do
      throwError "the lambda was entered"

/-- Whether `Real.sin 0` is rewritten. -/
def sinZeroFires : MetaM Bool := do
  let e ← elabIn (← `(Real.sin 0))
  return (← Sym.SymM.run (rewriteValue (← DataSynth.getSimpTheorems) e)).isSome

section
attribute [local data_synth_simp] Real.sin_zero
#eval show MetaM Unit from do unless ← sinZeroFires do throwError "Real.sin_zero is not used"
end

#eval show MetaM Unit from do if ← sinZeroFires then throwError "Real.sin_zero outlives its section"
