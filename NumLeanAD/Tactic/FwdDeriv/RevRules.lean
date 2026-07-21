import NumLeanAD.Tactic.FwdDeriv.Rules
import NumLeanAD.AD.HasRevDeriv

/-! Production registrations for reverse-derivative search through `fwd_deriv2`. -/

attribute [fwd_deriv 1100]
  NumLean.hasRevDeriv_const_smul

attribute [fwd_deriv 1000]
  NumLean.hasRevDeriv_id
  NumLean.hasRevDeriv_const
  NumLean.hasRevDeriv_prod
  NumLean.hasRevDeriv_let
  NumLean.hasRevDeriv_fst
  NumLean.hasRevDeriv_snd
  NumLean.hasRevDeriv_add
  NumLean.hasRevDeriv_sub
  NumLean.hasRevDeriv_neg
  NumLean.hasRevDeriv_mul

attribute [fwd_deriv 100] NumLean.hasRevDeriv_comp
