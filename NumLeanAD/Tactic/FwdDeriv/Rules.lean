import NumLeanAD.Tactic.FwdDeriv.Database

/-!
Production registrations for general symbolic forward-derivative search.

Priorities form deliberate tiers: specialized scalar-multiplication rules are tried before the
general scalar-multiplication rule, ordinary syntax-directed rules use the default high tier,
function application is a secondary fallback, and composition is the final broad fallback. The two
fallback keys match many otherwise unrelated expressions. Structural rules are dispatched directly
by the tactic and are therefore not registered here.
-/

attribute [fwd_deriv 1000]
  NumLean.hasFwdDeriv_prod
  NumLean.hasFwdDeriv_fst
  NumLean.hasFwdDeriv_snd
  NumLean.hasFwdDeriv_add
  NumLean.hasFwdDeriv_sub
  NumLean.hasFwdDeriv_neg
  NumLean.hasFwdDeriv_smul
  NumLean.hasFwdDeriv_sum
  NumLean.hasFwdDeriv_mul
  NumLean.hasFwdDeriv_norm
  NumLean.hasFwdDeriv_inner
  NumLean.hasFwdDeriv_norm_sq

attribute [fwd_deriv 1100]
  NumLean.hasFwdDeriv_const_smul
  NumLean.hasFwdDeriv_smul_const

attribute [fwd_deriv 200] NumLean.hasFwdDeriv_apply
attribute [fwd_deriv 100] NumLean.hasFwdDeriv_comp
