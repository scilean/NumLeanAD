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

axiom notFwdDeriv : True

private meta def symbolicY (declName : Name) : MetaM Expr := do
  let info ← getConstInfo declName
  let (_, _, conclusion) ← forallMetaTelescopeReducing info.type
  return (← whnf conclusion).getAppArgs[16]!

run_meta do
  for bad in #[``notFwdDeriv] do
    let rejected ← try
      addTheorem bad
      pure false
    catch _ => pure true
    unless rejected do throwError "malformed fixture {bad} was accepted"

  let mulMatches ← lookup (← symbolicY ``mulFirst)
  let mulNames := mulMatches.map (·.name)
  unless mulNames == #[``mulFirst, ``mulSecond, ``fallback] do
    throwError "unexpected multiplication candidates: {repr mulNames}"

  let addMatches ← lookup (← symbolicY ``addRule)
  let addNames := addMatches.map (·.name)
  unless addNames == #[``addRule, ``fallback] do
    throwError "unexpected addition candidates: {repr addNames}"

  unless mulMatches[0]!.priority == 1200 && mulMatches[0]!.order < mulMatches[1]!.order do
    throwError "priority/registration ordering metadata is incorrect"
  unless mulMatches[0]!.numBinders == 2 && mulMatches[0]!.yArgIndex == 16 &&
      mulMatches[0]!.ydyArgIndex == 18 do
    throwError "theorem application metadata is incorrect"

end NumLean.Tactic.FwdDeriv.DatabaseTest
