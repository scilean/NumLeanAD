module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Fwd
public meta import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr
public meta import Mathlib.Tactic.FunProp.Decl
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.NatCast
public import Mathlib.Data.Nat.Cast.Defs

/-!
# The side-condition discharger

A `Discharger` proves a side condition of a rule (a hypothesis that is neither a premise nor an
instance, `∀ x, g x ≠ 0` of a division) in the engine's `SymM`: `Expr → SymM (Option Expr)`, a
proof or `none`. The engine (`Fwd.lean`, `discharge`) runs it in its own context on the condition
over the node's inputs with its functions unfolded to the source (`∀ x, 2 ≠ 0`).

`defaultDischarger` is what `data_synth`, the simproc forms and `autodiff` install:

1. `assumption?`: a hypothesis of the context whose type is the condition, or its body under the
   condition's binders (`intros; assumption`), or an instance of a universally quantified
   hypothesis (`exact h _ … _`, its arguments found by unification); the `(assuming := …)` facts
   of `autodiff` are binders of the theorem it proves, so they are found here.
2. `simpDischarge`: `Sym.simp` with the `@[data_synth_disch]` set, the condition closed when it
   rewrites to `True`. The set evaluates the numeral facts of the division and `log`/`sqrt`
   rules: `a = 0` is `False` for an `a` with `NeZero a` (a numeral at a `CharZero` ring, a
   `Nat.cast` of one), `a ^ n = 0` and `a⁻¹ = 0` reduce to `a = 0`, `a * b = 0` splits, and the
   `False`/`True` under `¬`, `→`, `∨`, `∀` collapse. The condition's reducible `≠` is unfolded to
   `¬ _ = _` first (`unfoldReducible`), so the set is stated on equalities. The `Sym.simp` cache
   is threaded through the discharger (`IO.Ref`) and the `Sym` caches are the engine run's, so a
   condition is rewritten once per run; a discharger value serves one run (its cache keys are the
   pointers of that run's shared terms).
3. `decideDischarge`: a closed decidable condition evaluated by `decide` (a numeral bound).
4. The user's discharger if given: `Discharger.ofTactic tac` for `(disch := tac)`, run as a tactic
   on the condition in the engine's context (`Mathlib.Meta.FunProp.tacticToDischarge`); the
   simproc forms add `simp`'s own discharger here.

A condition none of them proves fails the rule (`discharge`, naming the condition and the rule),
unless `data_synth.sorrySides` is set. `set_option trace.data_synth.discharge true` shows what the
first two stages did with each condition.
-/

namespace NumLeanAD.DataSynth

public section

/-- `a = 0` is `False` for an `a` that is `NeZero` (a numeral at a `CharZero` ring). -/
theorem eq_zero_eq_false {M : Type*} [Zero M] (a : M) [NeZero a] : (a = 0) = False :=
  eq_false (NeZero.ne a)

/-- `a ^ n = 0` is `False` when `a ≠ 0` (the hypothesis is discharged by the set itself). -/
theorem pow_eq_zero_eq_false {M : Type*} [MonoidWithZero M] [NoZeroDivisors M] (a : M) (n : ℕ)
    (ha : a ≠ 0) : (a ^ n = 0) = False :=
  eq_false (pow_ne_zero n ha)

end

public meta section

open Lean Meta

attribute [data_synth_disch] eq_zero_eq_false pow_eq_zero_eq_false mul_eq_zero inv_eq_zero
  Nat.cast_ofNat zero_lt_two pow_pos false_implies implies_true not_false_eq_true or_false
  false_or

initialize registerTraceClass `data_synth.discharge

/-- The theorems of `@[data_synth_disch]`. -/
def getDischTheorems : CoreM Sym.Simp.Theorems := dataSynthDischExt.getTheorems

/-- A `MetaM` discharger (`simp`'s) as a `Discharger`. -/
def Discharger.ofMeta (d : Expr → MetaM (Option Expr)) : Discharger := fun e => d e

/-- The tactic `tac` run on the condition as a goal in the engine's context (`(disch := tac)`). -/
def Discharger.ofTactic (tac : TSyntax `tactic) : Discharger :=
  .ofMeta (Mathlib.Meta.FunProp.tacticToDischarge tac)

/-- A hypothesis of the local context whose type is `e`, or, under the binders of `e`, its body
(`intros; assumption`), or an instance of a universally quantified hypothesis (`exact h _ … _`):
the proof, or `none`. -/
def assumption? (e : Expr) : Sym.SymM (Option Expr) := do
  if let some p ← ofContext e then return some p
  unless e.isForall do return none
  forallTelescope e fun xs b => do
    let some p ← ofContext b | return none
    return some (← mkLambdaFVars xs p)
where
  ofContext (t : Expr) : MetaM (Option Expr) := do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if ← isDefEq d.type t then return some d.toExpr
    -- a hypothesis `h : ∀ ys, P ys` instantiated to the condition, `h _ … _` (an `(assuming := …)`
    -- fact quantified over the data the condition is about: `∀ C i, IsUniqueArgmin k (… C i …)`)
    for d in (← getLCtx) do
      if d.isImplementationDetail || !d.type.isForall then continue
      unless ← isProp d.type do continue
      let s ← saveState
      let (ms, _, b) ← forallMetaTelescopeReducing d.type
      if (← isDefEq b t) && (← ms.allM fun m => return !(← instantiateMVars m).hasExprMVar) then
        return some (← instantiateMVars (mkAppN d.toExpr ms))
      s.restore
    return none

/-- `Sym.simp` of `e` (its reducible constants unfolded, shared) with `thms` (`post`, its
hypotheses discharged by the same simp), with the simp cache `cache` continued and updated: the
proof `of_eq_true h` when `e` rewrites to `True`, else `none`. -/
def simpDischarge (thms : Sym.Simp.Theorems) (cache : IO.Ref Sym.Simp.State) (e : Expr) :
    Sym.SymM (Option Expr) := do
  -- the reducible `≠` is `¬ _ = _` for the set (`shareCommon` unfolds a reducible constant only
  -- on its first sight, and the engine has seen `Ne` in the rules' statements)
  let e ← Sym.shareCommon (← Sym.unfoldReducible e)
  let methods : Sym.Simp.Methods := { post := thms.rewrite Sym.Simp.dischargeSimpSelf }
  let (r, s) ← Sym.Simp.SimpM.run (Sym.Simp.simp e) methods {} (← cache.get)
  cache.set s
  match r with
  | .step e' h _ _ =>
    trace[data_synth.discharge] "simp: {e} ~> {e'}"
    return if e'.isTrue then some (mkOfEqTrueCore e h) else none
  | .rfl .. =>
    trace[data_synth.discharge] "simp: {e} unchanged"
    return none

/-- A closed decidable condition (no free variable, no metavariable) evaluated by `decide`: the
bound `2 < 3` of a read `x[2]` of a small vector (`Rules/NumLean/SmallTensor`), `3 + 1 < 11`. -/
def decideDischarge (e : Expr) : MetaM (Option Expr) := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return none
  try
    let d ← mkDecide e
    let r ← withAtLeastTransparency .default <| whnf d
    if r.isConstOf ``true then
      trace[data_synth.discharge] "decide: {e}"
      return some (← mkDecideProof e)
    return none
  catch _ => return none

/-- The default discharger (the module doc): `assumption?`, then `simpDischarge` with the
`@[data_synth_disch]` set, then `decideDischarge`, then `user?`. One value per engine run. -/
def defaultDischarger (user? : Option Discharger := none) : MetaM Discharger := do
  let thms ← getDischTheorems
  let cache ← IO.mkRef ({} : Sym.Simp.State)
  return fun e => do
    if let some p ← assumption? e then
      trace[data_synth.discharge] "assumption: {e}"
      return some p
    if let some p ← try simpDischarge thms cache e catch ex =>
        trace[data_synth.discharge] "simp failed: {ex.toMessageData}"; pure none then
      return some p
    if let some p ← decideDischarge e then
      return some p
    match user? with
    | some d => d e
    | none => return none

end

end NumLeanAD.DataSynth
