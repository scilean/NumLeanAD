/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Fwd

/-!
# `@[data_synth_preprocess]`: rewriting the function of a goal before the engine reads it

The engine differentiates `f` rule by rule, one rule per head constant. Some terms have no rule of their own
because what they are is decided by the term, not by its head: a kernel launch `Tensor.ofFnK f c` is a
primitive whose derivative is a launch of the derivative of **its** kernel `c.kernel`, so it needs a rule per
launch site. A preprocessor is a meta-program that sees the function of a goal `R K … f`, before the engine,
and may replace it by an equal one `f̃` (with the proof of `f = f̃`), declaring what the new function needs on
the way: the library `NumLeanADKernel` registers the one that turns every kernel site of `f` into a primitive
with its rules (`NumLeanADKernel/Site/`).

* `Preprocessor`: `pre ↦ some (f̃, h : f = f̃)` or `none`, for the relation prefix `pre = R K … f`;
* `@[data_synth_preprocess prio]` on a definition of that type registers it, for every module that imports it;
* `withPreprocess pre synth`: the registered preprocessors in the order of their priorities (the higher first),
  each on the function that the one before left, then `synth` on the last prefix, and the proof transported back
  to `f`. Every entry of the engine goes through it (the tactic,
  `data_synth%`, the simprocs);
* `letsToHaves`: in what the engine returns, a `let` whose body does not depend on its value but which
  `Lean.Meta.letToHave` does not recognise as such is a `have`, so that `simp` normalizes under it;
* `rewriteBelowLets rw f`: a rewriting `rw` by `Simp`, applied also below the `let`s at the head of `f` whose body
  depends on the value (a `Tensor.ofFnK` site that captures a `let`-bound tensor), where `Simp` does not rewrite.

A preprocessor runs on every goal, so it must return `none` fast when it has nothing to do.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta

/-- A preprocessor of a goal: for the relation prefix `pre = R K … f` it returns `some (f̃, h)` with
`h : f = f̃`, or `none` when it leaves `f` as it is. -/
abbrev Preprocessor := Expr → MetaM (Option (Expr × Expr))

/-- The registered preprocessors (names of definitions of type `Preprocessor`) with their priorities, in the
order in which they run: the higher priority first, at one priority the earlier registration first. -/
initialize preprocessExt : SimplePersistentEnvExtension (Name × Nat) (Array (Name × Nat)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun es e =>
      let i := (es.findIdx? fun e' => e'.2 < e.2).getD es.size
      es.insertIdx! i e
    addImportedFn := fun ess =>
      (ess.foldl (· ++ ·) #[]).insertionSort fun a b => a.2 > b.2
  }

/-- `@[data_synth_preprocess]`, `@[data_synth_preprocess prio]`: this definition, of type
`NumLeanAD.DataSynth.Preprocessor`, rewrites the function of every goal of the AD engine before the engine reads
it (the module docstring of `NumLeanAD/Meta/Tactic/DataSynth/Preprocess.lean`). The preprocessors run in the
order of their priorities, the higher first (`1000` when none is given). -/
syntax (name := Parser.Attr.data_synth_preprocess) "data_synth_preprocess" (ppSpace num)? : attr

initialize registerBuiltinAttribute {
  name := `data_synth_preprocess
  descr := "a meta-program that rewrites the function of a goal of the AD engine before the engine reads it"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "@[data_synth_preprocess]: only a global registration is supported"
    let info ← getConstInfo decl
    unless info.type.isConstOf ``Preprocessor do
      throwError "@[data_synth_preprocess]: {.ofConstName decl} is not of type \
        `NumLeanAD.DataSynth.Preprocessor`"
    let prio := match stx with
      | `(attr| data_synth_preprocess $n:num) => n.getNat
      | _ => 1000
    modifyEnv (preprocessExt.addEntry · (decl, prio))
}

private unsafe def evalPreprocessorUnsafe (n : Name) : CoreM Preprocessor :=
  evalConstCheck Preprocessor ``Preprocessor n

/-- The preprocessor that the definition `n` is. -/
@[implemented_by evalPreprocessorUnsafe]
opaque evalPreprocessor (n : Name) : CoreM Preprocessor

/-- **The `let`s that `Lean.Meta.letToHave` gets wrong, as `have`s.** `simp` rewrites under `let x := v; b` only
after `letToHave` has turned it into a `have`, and falls back to definitional simplification otherwise. That
procedure is conservative: it reports a dependence on `v` whenever checking `b` unfolds `x`, which the type of a
proof that mentions a projection of `x` does. The pullback of `Tensor.ofFn` over pairs is such a term
(`let i := fromFin j; … P[(i.1, ⟨0, (h i).2⟩)] …`, the read `P[ij.1, 0]`): under its `let` nothing was
normalized, and `conj y • dy` of the product rule stayed in the program.

Here a `let` that `letToHave` leaves is decided by typechecking its body with the variable opaque, and becomes a
`have` when that passes. Every other `let` stays as the rules wrote it (`simp` converts those itself). The result
is equal to the term by definition. -/
partial def letsToHaves (e : Expr) : MetaM Expr := do
  unless (e.find? fun s => s.isLet && !s.letNondep!).isSome do return e
  let e' ← letToHave e
  if (e'.find? fun s => s.isLet && !s.letNondep!).isNone then return e
  go e e'
where
  /-- The traversal of the term `e` next to `e'`, what `letToHave` made of it (the same term up to the flags of
  its `let`s). Where the two differ in shape the term is left as it is. -/
  go (e e' : Expr) : MetaM Expr := do
    match e, e' with
    | .letE n t v b nondep, .letE _ _ v' b' nondep' =>
      let v ← go v v'
      -- a `let` that `letToHave` left: decided exactly
      let nondep ← if nondep || nondep' then pure nondep else
        withLocalDeclD n t fun x => isTypeCorrect (b.instantiate1 x)
      let b ← withLetDecl n t v (nondep := nondep) fun x =>
        return (← go (b.instantiate1 x) (b'.instantiate1 x)).abstract #[x]
      return .letE n t v b nondep
    | .lam n t b bi, .lam _ _ b' _ =>
      let b ← withLocalDecl n bi t fun x =>
        return (← go (b.instantiate1 x) (b'.instantiate1 x)).abstract #[x]
      return .lam n t b bi
    | .app f a, .app f' a' => return e.updateApp! (← go f f') (← go a a')
    | .mdata _ b, .mdata _ b' => return e.updateMData! (← go b b')
    | .proj _ _ b, .proj _ _ b' => return e.updateProj! (← go b b')
    | _, _ => return e

/-- **A rewriting of a function, also below the `let`s at its head.** `Simp` does not rewrite in the body of
`let x := v; b` when `b` depends on the value `v` (it simplifies by definition only), and a `Tensor.ofFnK` site
that captures a `let`-bound tensor is such a body: its certificate is about the value. So in

    fun x => let s := Tensor.ofFnK …; Tensor.ofFnK fun i => x[i] * s[i]

the second site is out of the reach of a preprocessor that rewrites by `Simp`.

`rw e` is such a rewriting: the new term and the proof of the equation, or `none`. For a function with a `let`
that is not a `have`, it is applied below the binders and the `let`s at the head of the function, whose variables
are local definitions there (`lambdaLetTelescope`): to the body, and then from the innermost `let` outwards to
the value of each `let` whose rewritten rest no longer depends on that value (checked by typechecking the rest with
the variable opaque; such a `let` becomes a `have`). The equation of two terms under the same `let` is the
equation of the two `let`s, by definition. Last, `rw` is applied to the whole function, for what is not at its
head. -/
def rewriteBelowLets (rw : Expr → MetaM (Option (Expr × Expr))) (f : Expr) : MetaM (Option (Expr × Expr)) := do
  unless (f.find? fun s => s.isLet && !s.letNondep!).isSome do return ← rw f
  let below? ← lambdaLetTelescope f fun xs body => do
    let mut lhs := body
    let mut rhs := body
    -- the proof of `lhs = rhs`, once something was rewritten
    let mut pf? : Option Expr := none
    if let some (body', h) ← rw body then
      rhs := body'
      pf? := some h
    for x in xs.reverse do
      let decl ← x.fvarId!.getDecl
      if decl.isLet then
        let lhs' ← mkLetFVars #[x] lhs (usedLetOnly := false) (generalizeNondepLet := false)
        let mid ← mkLetFVars #[x] rhs (usedLetOnly := false) (generalizeNondepLet := false)
        if let some pf := pf? then
          pf? := some (← mkExpectedTypeHint
            (← mkLetFVars #[x] pf (usedLetOnly := false) (generalizeNondepLet := false)) (← mkEq lhs' mid))
        -- the value, when the rest does not depend on it
        let rest := rhs.abstract #[x]
        let g := Expr.lam decl.userName decl.type rest .default
        let mut new := mid
        if let some (v', hv) ← rw decl.value then
          if ← isTypeCorrect g then
            new := .letE decl.userName decl.type v' rest true
            let pv ← mkExpectedTypeHint (← mkCongrArg g hv) (← mkEq mid new)
            pf? := some (← match pf? with
              | some pf => mkEqTrans pf pv
              | none => pure pv)
        lhs := lhs'
        rhs := new
      else
        let lhs' ← mkLambdaFVars #[x] lhs
        let rhs' ← mkLambdaFVars #[x] rhs
        if let some pf := pf? then
          pf? := some (← mkAppOptM ``funext #[none, none, lhs', rhs', ← mkLambdaFVars #[x] pf])
        lhs := lhs'
        rhs := rhs'
    match pf? with
    | some pf => return some (rhs, ← mkExpectedTypeHint pf (← mkEq f rhs))
    | none => return none
  let (f₁, h₁?) ← match below? with
    | some (f₁, h₁) => pure (f₁, some h₁)
    | none => pure (f, none)
  -- the whole function: what is not at its head
  match ← rw f₁, h₁? with
  | some (f₂, h₂), some h₁ => return some (f₂, ← mkEqTrans h₁ h₂)
  | some (f₂, h₂), none => return some (f₂, h₂)
  | none, some h₁ => return some (f₁, h₁)
  | none, none => return none

/-- `synth` on the goal `pre = R K … f` after the registered preprocessors: each may replace `f` by an equal
function; the engine runs on the last one, and its proof of `R K … f̃ f'` is transported to `R K … f f'`
along the equations (`Eq.mpr`), so the caller gets a result of the goal it asked for. The output goes through
`letsToHaves`. -/
def withPreprocess (pre : Expr) (synth : Expr → MetaM Result) : MetaM Result := do
  let synth (pre : Expr) : MetaM Result := do
    let r ← synth pre
    return { r with «out» := ← letsToHaves r.out }
  let names := preprocessExt.getState (← getEnv)
  if names.isEmpty then return ← synth pre
  let mut cur := pre
  -- the equations `fᵢ = fᵢ₊₁`, the first step first
  let mut steps : Array (Expr × Expr) := #[]
  for (n, _) in names do
    let p ← evalPreprocessor n
    if let some (f', h) ← p cur then
      steps := steps.push (cur, h)
      cur := mkApp cur.appFn! f'
  let r ← synth cur
  if steps.isEmpty then return r
  let mut proof := r.proof
  for (preᵢ, h) in steps.reverse do
    -- `h : f = f̃` and `proof : R K … f̃ f'`: the motive is `fun g => R K … g f'`
    let fT ← inferType preᵢ.appArg!
    let motive ← withLocalDeclD `g fT fun g =>
      mkLambdaFVars #[g] (mkApp (mkApp preᵢ.appFn! g) r.out)
    proof ← mkEqMPR (← mkCongrArg motive h) proof
  return { r with proof }

end NumLeanAD.DataSynth
