import NumLeanAD.Tactic.FwdDeriv.Database

namespace NumLean

open FiberedAddTorsor

theorem hasFwdDeriv_smul_search {𝕜 TX TY X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup TX] [NormedSpace 𝕜 TX]
    [NormedAddCommGroup TY] [NormedSpace 𝕜 TY] [TopologicalSpace X]
    [TopologicalFiberedAddTorsor TX X]
    (c : X → 𝕜) (f : X → TY) {x e₁ e₂ xdx ydy zdz}
    (hc : HasFwdDeriv 𝕜 c x e₁ xdx ydy) (hf : HasFwdDeriv 𝕜 f x e₂ xdx zdz) :
    HasFwdDeriv 𝕜 (fun x => c x • f x) x (e₁ • e₂) xdx
      (let (y, dy) := ydy; let (z, dz) := zdz; (y • z, y • dz + dy • z)) :=
  hasFwdDeriv_smul hc hf

theorem hasFwdDeriv_sum_search {𝕜 TX TY X ι : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup TX] [NormedSpace 𝕜 TX]
    [NormedAddCommGroup TY] [NormedSpace 𝕜 TY] [TopologicalSpace X]
    [TopologicalFiberedAddTorsor TX X]
    (u : Finset ι) (A : ι → X → TY) {x} {e : ι → TY} {xdx} {ydy : ι → TY × TY}
    (h : ∀ i ∈ u, HasFwdDeriv 𝕜 (A i) x (e i) xdx (ydy i)) :
    HasFwdDeriv 𝕜 (∑ i ∈ u, A i) x (∑ i ∈ u, e i) xdx (∑ i ∈ u, ydy i) :=
  hasFwdDeriv_sum h

end NumLean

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

attribute [fwd_deriv 1050]
  NumLean.hasFwdDeriv_smul_search
  NumLean.hasFwdDeriv_sum_search

attribute [fwd_deriv 200] NumLean.hasFwdDeriv_apply
attribute [fwd_deriv 100] NumLean.hasFwdDeriv_comp
