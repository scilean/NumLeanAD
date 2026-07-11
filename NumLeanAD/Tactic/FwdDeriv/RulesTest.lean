import NumLeanAD.Tactic.FwdDeriv.Rules

namespace NumLean.Tactic.FwdDeriv.RulesTest

open Lean Meta NumLean.Tactic.FwdDeriv

axiom constSmulEtaTarget (x dx c : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (c • ·) x (c • x) (x, dx) out

private meta def lookupTarget (declName : Name) : MetaM Expr := do
  let info ← getConstInfo declName
  let (_, _, conclusion) ← forallMetaTelescopeReducing info.type
  let conclusion ← whnf conclusion
  let args := conclusion.getAppArgs
  let ydy ← mkFreshExprMVar (some (← inferType args[18]!))
  return mkAppN conclusion.getAppFn (args.set! 18 ydy)

private meta def namesFor (declName : Name) : MetaM (Array Name) :=
  return (← lookup (← lookupTarget declName)).map (·.name)

private def intended : Array Name := #[
  ``NumLean.hasFwdDeriv_prod,
  ``NumLean.hasFwdDeriv_fst,
  ``NumLean.hasFwdDeriv_snd,
  ``NumLean.hasFwdDeriv_apply,
  ``NumLean.hasFwdDeriv_add,
  ``NumLean.hasFwdDeriv_sub,
  ``NumLean.hasFwdDeriv_neg,
  ``NumLean.hasFwdDeriv_const_smul,
  ``NumLean.hasFwdDeriv_smul_const,
  ``NumLean.hasFwdDeriv_smul_prod_search,
  ``NumLean.hasFwdDeriv_smul,
  ``NumLean.hasFwdDeriv_sum,
  ``NumLean.hasFwdDeriv_mul,
  ``NumLean.hasFwdDeriv_norm,
  ``NumLean.hasFwdDeriv_inner,
  ``NumLean.hasFwdDeriv_norm_sq,
  ``NumLean.hasFwdDeriv_comp]

run_meta do
  let cases : Array Name := intended.erase ``NumLean.hasFwdDeriv_comp
  let mut seen : Std.HashSet Name := {}
  for expected in cases do
    let names ← namesFor expected
    seen := names.foldl (init := seen) fun acc name => acc.insert name
    unless names.contains expected do
      throwError "rule {expected} was not found for its symbolic expression; candidates: {repr names}"
    if let some compIndex := names.findIdx? (· == ``NumLean.hasFwdDeriv_comp) then
      unless (names.findIdx? (· == expected)).getD names.size < compIndex do
        throwError "specific rule {expected} did not outrank composition: {repr names}"
    if expected != ``NumLean.hasFwdDeriv_apply then
      if let some applyIndex := names.findIdx? (· == ``NumLean.hasFwdDeriv_apply) then
        unless (names.findIdx? (· == expected)).getD names.size < applyIndex do
          throwError "specific rule {expected} did not outrank apply fallback: {repr names}"

  -- These overloaded rules share a scalar-action key and must precede the general rule.
  let smulNames ← namesFor ``NumLean.hasFwdDeriv_smul
  for specialized in #[``NumLean.hasFwdDeriv_const_smul, ``NumLean.hasFwdDeriv_smul_const] do
    unless (smulNames.findIdx? (· == specialized)).getD smulNames.size <
        (smulNames.findIdx? (· == ``NumLean.hasFwdDeriv_smul)).getD smulNames.size do
      throwError "specialized scalar rule ordering is incorrect: {repr smulNames}"

  let etaNames ← namesFor ``constSmulEtaTarget
  unless etaNames.contains ``NumLean.hasFwdDeriv_const_smul do
    throwError "eta-expanded const-smul target missed its specialized rule: {repr etaNames}"

  -- Discoverability is checked independently of whether overloaded notation shares a lookup.
  for rule in intended do
    unless seen.contains rule || smulNames.contains rule do
      unless (← lookup (← lookupTarget rule)).any (·.name == rule) do
        throwError "intended production rule {rule} is not discoverable"

  for structural in #[``NumLean.hasFwdDeriv_id, ``NumLean.hasFwdDeriv_const,
      ``NumLean.hasFwdDeriv_proj, ``NumLean.hasFwdDeriv_let, ``NumLean.hasFwdDeriv_pi] do
    if seen.contains structural then
      throwError "dedicated structural rule {structural} entered the general database"

end NumLean.Tactic.FwdDeriv.RulesTest
