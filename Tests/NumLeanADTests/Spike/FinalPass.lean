/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD
public meta import NumLeanADTests.Bench.Harness

/-!
# Spike: one final simplification pass (the second candidate of Phase 3's two-tier paragraph)

`synth goal` runs the Phase 2 engine, then rounds on its output `f₀`, each in a `SymM.run` of its own: every
`let` of the current `fₖ` becomes a `have` (so that the have-telescope simplifier processes it in
parallel form), `Sym.simp` rewrites with the `data_synth_simp` set, and the result is normalized
definitionally again (`normalizeFun`: bindings that became atoms are inlined, dead ones dropped).
A round that fires may expose new zeros, so rounds repeat until `Sym.simp` changes nothing; they are
bounded by the number of bindings of `f₀` plus 2. The equation `H : f₀ = fₖ` chains the rounds' proofs
with `Eq.trans`, typed at the normalized term (the normalization step is a zeta/atom reduction, so
the kernel's definitional check stands for `Eq.refl`), and the result is
`Eq.mp (congrArg goal H) proof`. The returned count is the number of rounds that changed the term.

Lean 4.34.1's `Sym.Simp.toHave` (`Meta/Sym/Simp/Have.lean`) reverses the dependencies of a have value
that depends on two or more earlier haves (`betaRev` is given them in forward order), so
`Sym.simp`'s `simpLet` returns a wrong term with a proof the kernel rejects as soon as such a value
is rewritten (a `Sym.simp` bug of Lean 4.34.1). `simpHaveFixed` below is its have-telescope
simplifier with that one line corrected; it is installed as `pre` and replaces `simpLet`.
Also, the sharing table ignores the `nondep` flag of a `let` (`AlphaShareCommon.lean`), so it hands
back a `let` for the `have` of the same structure that `shareCommon` is asked for; hence a fresh
table per round (the second item of the same note).
-/

public meta section

namespace NumLeanADTests.Spike.FinalPass

open Lean Meta Sym Simp NumLeanAD NumLeanAD.DataSynth
open Lean.Meta.Sym.Internal

/-- `Sym.Simp.elimAuxApps`: the body's `xᵢ' deps` become `xᵢ`. -/
def elimAuxApps (e : Expr) (xs : Array Expr) (varDeps : Array (Array Nat)) : SymM Expr := do
  let n := xs.size
  replaceS e fun e offset => do
    if offset >= e.looseBVarRange then
      return some e
    match e.getAppFn with
    | .bvar idx =>
      if _h : idx >= offset then
        if _h : idx < offset + n then
          let i := n - (idx - offset) - 1
          if e.getAppNumArgs > varDeps[i]!.size then return none else return xs[i]
        else
          mkBVarS (idx - n)
      else
        return some e
    | _ => return none

/-- `Sym.Simp.toHave` with `betaRev` given the dependencies in reverse order (the fix). -/
def toHave (e : Expr) (varDeps : Array (Array Nat)) : SymM Expr :=
  e.withApp fun f args => do
  if _h : args.size ≠ varDeps.size then unreachable! else
  let rec go (f : Expr) (xs : Array Expr) (i : Nat) : SymM Expr := do
    if _h : i < args.size then
      let .lam n t b _ := f | unreachable!
      let varPos := varDeps[i]
      let ys := varPos.map fun i => xs[i]!
      let type := (List.range varPos.size).foldl (fun t _ => t.bindingBody!) t
      let val ← share <| args[i].betaRev ys.reverse
      withLetDecl (nondep := true) n type val fun x => do
      go b (xs.push (← share x)) (i+1)
    else
      let f ← elimAuxApps f xs varDeps
      share (← mkLetFVars (generalizeNondepLet := false) (usedLetOnly := false) xs f)
  go f #[] 0

/-- `Sym.Simp.getUnivs`: the universe levels of the argument types and of the partial applications. -/
def getUnivs (fType : Expr) : SymM (Array Level × Array Level) := do
  let rec go (type : Expr) (argUnivs : Array Level) : SymM (Array Level × Array Level) := do
    match type with
    | .forallE _ d b _ => go b (argUnivs.push (← Sym.getLevel d))
    | _ =>
      let mut v ← Sym.getLevel type
      let mut fnUnivs := #[]
      for u in argUnivs.reverse do
        v := mkLevelIMax' u v |>.normalize
        fnUnivs := fnUnivs.push v
      return (argUnivs, fnUnivs.reverse)
  go fType #[]

/-- `Sym.Simp.simpBetaApp`: simplifies `f a₁ … aₙ` with `congr`, `congrFun'`, `congrArg`. -/
def simpBetaApp (e : Expr) (fType : Expr) (fnUnivs argUnivs : Array Level) : Sym.Simp.SimpM Sym.Simp.Result := do
  return (← go e (argUnivs.size - 1)).1
where
  go (e : Expr) (i : Nat) : Sym.Simp.SimpM (Sym.Simp.Result × Expr) := do
    match e with
    | .app f a =>
      let (rf, fType) ← go f (i-1)
      let pre ← do
        let α := fType.bindingDomain!
        let β := fType.bindingBody!
        pure fun (n : Name) => mkApp2 (mkConst n [argUnivs[i]!, fnUnivs[i]!]) α β
      let r ← match rf, (← Sym.Simp.simp a) with
        | .rfl _ cd₁, .rfl _ cd₂ => pure (mkRflResultCD (cd₁ || cd₂))
        | .step f' hf _ cd₁, .rfl _ cd₂ =>
          pure <| .step (← mkAppS f' a) (mkApp4 (pre ``congrFun') f f' hf a)
            (contextDependent := cd₁ || cd₂)
        | .rfl _ cd₁, .step a' ha _ cd₂ =>
          pure <| .step (← mkAppS f a') (mkApp4 (pre ``congrArg) a a' f ha)
            (contextDependent := cd₁ || cd₂)
        | .step f' hf _ cd₁, .step a' ha _ cd₂ =>
          pure <| .step (← mkAppS f' a') (mkApp6 (pre `congr) f f' a a' hf ha)
            (contextDependent := cd₁ || cd₂)
      return (r, fType.bindingBody!)
    | .lam .. => return (← simpLambda e, fType)
    | _ => unreachable!

/-- `Sym.Simp.simpHave`, with the corrected `toHave`; `.rfl` or `.step e₄ h (done := true)`. -/
def simpHaveFixed (e : Expr) : Sym.Simp.SimpM Sym.Simp.Result := do
  let r ← toBetaApp e
  let (argUnivs, fnUnivs) ← getUnivs r.fType
  match ← simpBetaApp r.e r.fType fnUnivs argUnivs with
  | .rfl _ cd => return .rfl (done := true) (contextDependent := cd)
  | .step e₃ h _ cd =>
    let e₄ ← toHave e₃ r.varDeps
    let trans := mkConst ``Eq.trans [r.u]
    let h₁ := mkApp6 trans r.α e r.e e₃ r.h h
    let h₂ := mkExpectedPropHint (mkApp2 (mkConst ``Eq.refl [r.u]) r.α e₃)
      (mkApp3 (mkConst ``Eq [r.u]) r.α e₃ e₄)
    return .step e₄ (mkApp6 trans r.α e e₃ e₄ h₁ h₂) (done := true) (contextDependent := cd)

/-- Every `let` of `e` as a `have`. -/
partial def toHaves (e : Expr) : Expr :=
  e.replace fun
    | .letE n t v b false => some (.letE n (toHaves t) (toHaves v) (toHaves b) true)
    | _ => none

/-- `(f', proof, rounds)`, `proof : goal f'`, for `goal = @R K _ X _ _ Y _ _ f`. -/
def synth (goal : Expr) : MetaM (Expr × Expr × Nat) :=
  -- `Sym.simp` recurses through the pair chain of the body, one nesting level per binding
  withTheReader Core.Context ({ · with maxRecDepth := 1000000 }) do
  let r ← synthFwd goal (simp := false)
  let .forallE _ ty _ _ ← whnf (← inferType goal) | throwError "not a goal{indentExpr goal}"
  let u ← getLevel ty
  let thms ← DataSynth.getSimpTheorems
  let bound := Bench.countLets r.out + 2
  let pre : Sym.Simp.Simproc := fun e => do
    if e.isLet && e.letNondep! then simpHaveFixed e else return .rfl
  let mut f := r.out
  let mut H? : Option Expr := none
  let mut rounds := 0
  repeat
    -- One `SymM.run` per round: the sharing table identifies a `let` with the `have` of the same
    -- structure, so the `let`s `normalizeFun` registered would turn the next round's `have`s back.
    let some (f₂, h) ← SymM.run do
        match ← Sym.simp (← shareCommon (toHaves f)) { pre, post := thms.rewrite } with
        | .rfl .. => return none
        | .step e' h .. => return some ((← normalizeFun e' (← mkFreshId)).1, h)
      | break
    if rounds == bound then throwError "spike-final: more than {bound} rounds"
    rounds := rounds + 1
    H? := some <| match H? with
      | none => h
      | some H => mkApp6 (mkConst ``Eq.trans [u]) ty r.out f f₂ H h
    f := f₂
  let some H := H? | return (r.out, r.proof, 0)
  let eq := mkAppN (mkConst ``congrArg [u, 1]) #[ty, mkSort 0, r.out, f, goal, H]
  return (f, mkAppN (mkConst ``Eq.mp [0]) #[mkApp goal r.out, mkApp goal f, eq, r.proof], rounds)

end NumLeanADTests.Spike.FinalPass
