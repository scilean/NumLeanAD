import NumLeanAD.Tactic.FwdDeriv.Database

namespace NumLean.Tactic.FwdDeriv.DatabaseTest

open Lean Meta NumLean.Tactic.FwdDeriv

@[fwd_deriv 1200] axiom mulFirst (x dx : ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ => z * z) x (x * x) (x, dx) (x * x, dx)

@[fwd_deriv 1200] axiom mulSecond (x dx : ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ => z * z) x (x * x) (x, dx) (x * x, dx + dx)

@[fwd_deriv 1300] axiom addRule (x dx : ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ => z + z) x (x + x) (x, dx) (x + x, dx)

@[fwd_deriv 100] axiom fallback (x y dx dy : ℝ) :
  HasFwdDeriv ℝ (fun _ : ℝ => y) x y (x, dx) (y, dy)

opaque addSelf : ℝ → ℝ
opaque mulSelf : ℝ → ℝ
opaque pointZero : ℝ
opaque pointOne : ℝ
opaque sharedY : ℝ
opaque prodFunction : ℝ × ℝ → ℝ
opaque prodPoint : ℝ × ℝ

@[fwd_deriv 1200] axiom zeroAdd (dx : ℝ) :
  HasFwdDeriv ℝ addSelf pointZero sharedY (pointZero, dx) (sharedY, dx)

@[fwd_deriv 1200] axiom zeroMul (dx : ℝ) :
  HasFwdDeriv ℝ mulSelf pointZero sharedY (pointZero, dx) (sharedY, dx)

@[fwd_deriv 1200] axiom zeroAddAtOne (dx : ℝ) :
  HasFwdDeriv ℝ addSelf pointOne sharedY (pointOne, dx) (sharedY, dx)

@[fwd_deriv 1200] axiom zeroAddProd (dx : ℝ × ℝ) :
  HasFwdDeriv ℝ prodFunction prodPoint sharedY (prodPoint, dx) (sharedY, 0)

axiom notFwdDeriv : True

private meta def lookupTarget (declName : Name) : MetaM Expr := do
  let info ← getConstInfo declName
  let (_, _, conclusion) ← forallMetaTelescopeReducing info.type
  let conclusion ← whnf conclusion
  let args := conclusion.getAppArgs
  let ydy ← mkFreshExprMVar (some (← inferType args[18]!))
  return mkAppN conclusion.getAppFn (args.set! 18 ydy)

private meta def lookupTargetWithOutput (declName : Name) (output : Expr) : MetaM Expr := do
  let info ← getConstInfo declName
  let (_, _, conclusion) ← forallMetaTelescopeReducing info.type
  let conclusion ← whnf conclusion
  return mkAppN conclusion.getAppFn (conclusion.getAppArgs.set! 18 output)

run_meta do
  for bad in #[``notFwdDeriv] do
    let rejected ← try
      addTheorem bad
      pure false
    catch _ => pure true
    unless rejected do throwError "malformed fixture {bad} was accepted"

  let mulMatches ← lookup (← lookupTarget ``mulFirst)
  let mulNames := mulMatches.map (·.name)
  unless mulNames == #[``mulFirst, ``mulSecond] do
    throwError "unexpected multiplication candidates: {repr mulNames}"
  unless mulNames.contains ``mulFirst && mulNames.contains ``mulSecond do
    throwError "rules differing only in output did not share a lookup key"
  let (xs, _, _) ← forallMetaTelescopeReducing (← getConstInfo ``mulSecond).type
  let alternateOutput ← mkAppM ``Prod.mk #[xs[0]!, xs[1]!]
  let alternateNames := (← lookup (← lookupTargetWithOutput ``mulFirst alternateOutput)).map (·.name)
  unless alternateNames == mulNames do
    throwError "changing only the queried output changed candidates: {repr alternateNames}"

  let addMatches ← lookup (← lookupTarget ``addRule)
  let addNames := addMatches.map (·.name)
  unless addNames == #[``addRule] do
    throwError "unexpected addition candidates: {repr addNames}"

  let zeroAddNames := (← lookup (← lookupTarget ``zeroAdd)).map (·.name)
  if zeroAddNames.contains ``zeroMul then
    throwError "a rule with the same y but an incompatible function spuriously matched"
  if zeroAddNames.contains ``zeroAddAtOne then
    throwError "a rule with the same y but an incompatible input spuriously matched"
  if zeroAddNames.contains ``zeroAddProd then
    throwError "a rule with the same y but an incompatible function type spuriously matched"

  unless mulMatches[0]!.priority == 1200 && mulMatches[0]!.order < mulMatches[1]!.order do
    throwError "priority/registration ordering metadata is incorrect"
  unless mulMatches[0]!.numBinders == 2 && mulMatches[0]!.yArgIndex == 16 &&
      mulMatches[0]!.ydyArgIndex == 18 do
    throwError "theorem application metadata is incorrect"

end NumLean.Tactic.FwdDeriv.DatabaseTest
