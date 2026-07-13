import NumLeanAD.Tactic.FwdDeriv.Registration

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

/-- Scalar multiplication with a product-valued variable.  Mentioning the component torsors in the
statement fixes every `HasFwdDeriv` occurrence to the componentwise product torsor. -/
theorem hasFwdDeriv_smul_prod_search {𝕜 TX TY₁ TY₂ X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup TX] [NormedSpace 𝕜 TX]
    [NormedAddCommGroup TY₁] [NormedSpace 𝕜 TY₁]
    [NormedAddCommGroup TY₂] [NormedSpace 𝕜 TY₂] [TopologicalSpace X]
    [TopologicalFiberedAddTorsor TX X]
    (c : X → 𝕜) (f : X → TY₁ × TY₂) {x e₁ e₂ xdx ydy zdz}
    (hc : HasFwdDeriv 𝕜 c x e₁ xdx ydy) (hf : HasFwdDeriv 𝕜 f x e₂ xdx zdz) :
    HasFwdDeriv 𝕜 (fun x => c x • f x) x (e₁ • e₂) xdx
      (let (y, dy) := ydy; let (z, dz) := zdz; (y • z, y • dz + dy • z)) := by
  letI : TopologicalFiberedAddTorsor (TY₁ × TY₂) (TY₁ × TY₂) :=
    FiberedAddTorsor.instTopologicalFiberedAddTorsorProd
  obtain ⟨c', hc', hcsym, hcout⟩ := hc.deriv
  obtain ⟨f', hf', hfsym, hfout⟩ := hf.deriv
  refine ⟨c xdx.1 • f' + c'.smulRight (f xdx.1), ?_, ?_, ?_⟩
  · have hfDisplacement :
        HasFDerivAt (fun v : TX => f (v +ᵥ xdx.1) - f xdx.1) f' 0 := by
        exact hasFDerivWithinAt_univ.1 (by
          simpa only [FiberedAddTorsor.prod_vsub, vsub_eq_sub, Set.preimage_univ] using hf'.2)
    have hfRaw : HasFDerivAt (fun v : TX => f (v +ᵥ xdx.1)) f' 0 := by
      exact (hasFDerivAt_add_const_iff (c := -(f xdx.1))).1 (by
        simpa only [sub_eq_add_neg] using hfDisplacement)
    have hcRaw := hasTDerivAt_iff_comp_vadd.1 hc'
    have hRaw := hcRaw.smul hfRaw
    constructor
    · filter_upwards with y
      exact ⟨trivial, trivial⟩
    · apply hasFDerivWithinAt_univ.2
      have hDisplacement := hRaw.add_const (-(c xdx.1 • f xdx.1))
      simpa only [FiberedAddTorsor.prod_vsub, vsub_eq_sub, sub_eq_add_neg, zero_vadd] using
        hDisplacement
  · simp_all
  · simp_all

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
  NumLean.hasFwdDeriv_smul_prod_search
  NumLean.hasFwdDeriv_smul_search
  NumLean.hasFwdDeriv_sum_search

attribute [fwd_deriv 200] NumLean.hasFwdDeriv_apply
attribute [fwd_deriv 100] NumLean.hasFwdDeriv_comp
