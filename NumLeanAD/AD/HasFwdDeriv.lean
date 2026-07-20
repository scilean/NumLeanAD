import NumLean.Mathlib.Calculus.TDeriv
import NumLeanAD.Mathlib.FiberedAddTorsor.Pi


namespace NumLean

open Filter
open FiberedAddTorsor
open scoped Topology

variable (𝕜 : Type*) in
structure HasFwdDeriv
    {TX TY X Y : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup TX] [NormedSpace 𝕜 TX]
    [NormedAddCommGroup TY] [NormedSpace 𝕜 TY]
    [TopologicalSpace X] [TopologicalSpace Y]
    [FiberedAddTorsor TX X] [FiberedAddTorsor TY Y]
    (f : X → Y) (xdx : X × TX) (ydy : Y × TY) : Prop where
  deriv : ∃ f' : TX →L[𝕜] TY,
    HasTDerivAt f f' xdx.1 ∧
    ydy = (f xdx.1, f' xdx.2)


section Rules

variable {𝕜 TX TY TZ X Y Z : Type*}
variable [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup TX] [NormedSpace 𝕜 TX]
variable [NormedAddCommGroup TY] [NormedSpace 𝕜 TY]
variable [NormedAddCommGroup TZ] [NormedSpace 𝕜 TZ]
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [TopologicalFiberedAddTorsor TX X]
variable [TopologicalFiberedAddTorsor TY Y]
variable [TopologicalFiberedAddTorsor TZ Z]

theorem hasFwdDeriv_ydy_congr (f : X → Y) (xdx : X × TX) (ydy ydy' : Y × TY)
    (deriv : HasFwdDeriv 𝕜 f xdx ydy) (eq : ydy = ydy') : HasFwdDeriv 𝕜 f xdx ydy' := by
  rw[← eq]; exact deriv

theorem hasFwdDeriv_id (xdx : X × TX) :
    HasFwdDeriv 𝕜 (fun x : X => x) xdx xdx where
  deriv := by
    use ContinuousLinearMap.id 𝕜 TX
    constructor
    · exact hasTDerivAt_id xdx.1
    · rcases xdx with ⟨x', dx⟩
      simp

theorem hasFwdDeriv_const (xdx : X × TX) (y : Y) :
    HasFwdDeriv 𝕜 (fun _ : X => y) xdx (y, 0) where
  deriv := by
    use 0
    constructor
    · exact hasTDerivAt_const y xdx.1
    · simp

theorem hasFwdDeriv_comp {xdx ydy zdz}
    {g : X → Y} (hg : HasFwdDeriv 𝕜 g xdx ydy)
    {f : Y → Z} (hf : HasFwdDeriv 𝕜 f ydy zdz) :
    HasFwdDeriv 𝕜 (fun x => f (g x)) xdx zdz where
  deriv := by sorry

theorem hasFwdDeriv_proj
    {TX₁ X₁ : Type*}
    [NormedAddCommGroup TX₁] [NormedSpace 𝕜 TX₁]
    [TopologicalSpace X₁] [TopologicalFiberedAddTorsor TX₁ X₁]
    {f : X → Y} {g : X₁ → Y} {p₁ : X → X₁} {dp₁ : TX →L[𝕜] TX₁}
    {x : X} {u : X₁} {xdx : X × TX} {ydy : Y × TY}
    (hp₁ : HasTDerivAt p₁ dp₁ xdx.1)
    (hg : HasFwdDeriv 𝕜 g
      (let x₁ := p₁ xdx.1
       let dx₁ := dp₁ xdx.2
       (x₁, dx₁)) ydy)
    (hu : u = p₁ x)
    (hf : f = fun x => g (p₁ x)) :
    HasFwdDeriv 𝕜 f xdx ydy where
  deriv := sorry

theorem hasFwdDeriv_prod {xdx ydy zdz}
    {g : X → Y} (hg : HasFwdDeriv 𝕜 g xdx ydy)
    {f : X → Z} (hf : HasFwdDeriv 𝕜 f xdx zdz) :
    HasFwdDeriv 𝕜 (fun x => (g x, f x)) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       ((y, z), (dy, dz))) where
  deriv := by
    obtain ⟨df, hf', hfsym, hfout⟩ := hf.deriv
    obtain ⟨dg, hg', hgsym, hgout⟩ := hg.deriv
    use dg.prod df
    constructor
    · exact hg'.prodMk hf'
    · simp_all

theorem hasFwdDeriv_let {xdx ydy zdz}
    {g : X → Y} (hg : HasFwdDeriv 𝕜 g xdx ydy)
    {f : Y → X → Z}
    (hf : HasFwdDeriv 𝕜 (fun yx : Y × X => f yx.1 yx.2)
      (let (y, dy) := ydy
       let (x, dx) := xdx
       ((y, x), (dy, dx))) zdz) :
    HasFwdDeriv 𝕜
      (fun x =>
        let y := g x
        f y x)
      xdx zdz := by
  sorry

theorem hasFwdDeriv_fst (xydxy : (X × Y) × (TX × TY)) :
    HasFwdDeriv 𝕜 (Prod.fst : X × Y → X) xydxy
      (let ((x, _), (dx, _)) := xydxy
       (x, dx)) where
  deriv := by sorry

theorem hasFwdDeriv_snd (xydxy : (X × Y) × (TX × TY)) :
    HasFwdDeriv 𝕜 (Prod.snd : X × Y → Y) xydxy
      (let ((_, y), (_, dy)) := xydxy
       (y, dy)) where
  deriv := by sorry

theorem hasFwdDeriv_apply {I : Type*} [Fintype I] (i : I)
    (xdx : (I → X) × (I → TX)) :
    HasFwdDeriv 𝕜 (fun x : I → X => x i) xdx
      (let (x, dx) := xdx
       (x i, dx i)) where
  deriv := by sorry
    -- use ContinuousLinearMap.proj i
    -- constructor
    -- · constructor
    --   · simpa [nhdsWithin_univ] using
    --       (continuousAt_apply i xdx.1).eventually
    --         (eventually_fiber_nhds (G := TX) (xdx.1 i))
    --   · have hfun :
    --       (fun v : I → TX => ((v +ᵥ xdx.1) i) -ᵥ xdx.1 i) = fun v => v i := by
    --         funext v
    --         exact vadd_vsub (v i) (xdx.1 i)
    --     rw [hfun]
    --     exact hasFDerivWithinAt_univ.2 (hasFDerivAt_apply i 0)
    -- · rcases xdx with ⟨x', dx⟩
    --   simp

theorem hasFwdDeriv_pi {I : Type*} [Fintype I]
    {f : X → I → Y} {x : X} {e : I → Y}
    {xdx : X × TX} {ydy : I → Y × TY}
    (hf : ∀ i, HasFwdDeriv 𝕜 (fun x => f x i) xdx (ydy i)) :
    HasFwdDeriv 𝕜 f xdx
      (Equiv.arrowProdEquivProdArrow I (fun _ => Y) (fun _ => TY) ydy) where
  deriv := by sorry
    -- choose f' hf' hfsym hfout using fun i => (hf i).deriv
    -- use ContinuousLinearMap.pi f'
    -- constructor
    -- · constructor
    --   · simp only [nhdsWithin_univ, fiber_pi]
    --     exact eventually_all.2 fun i => (hf' i).eventually_fiber
    --   · exact hasFDerivWithinAt_univ.2
    --       (hasFDerivAt_pi.2 fun i => (hf' i).hasFDerivAt_displacement)
    -- · constructor
    --   · funext i
    --     exact hfsym i
    --   · apply Prod.ext
    --     · funext i
    --       simpa [Equiv.arrowProdEquivProdArrow] using congrArg Prod.fst (hfout i)
    --     · funext i
    --       simpa [Equiv.arrowProdEquivProdArrow] using congrArg Prod.snd (hfout i)

theorem hasFwdDeriv_add {xdx ydy zdz} {c d : X → TY}
    (hc : HasFwdDeriv 𝕜 c xdx ydy) (hd : HasFwdDeriv 𝕜 d xdx zdz) :
    HasFwdDeriv 𝕜 (fun x => c x + d x) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       (y + z, dy + dz)) where
  deriv := by
    obtain ⟨c', hc', hcsym, hcout⟩ := hc.deriv
    obtain ⟨d', hd', hdsym, hdout⟩ := hd.deriv
    use c' + d'
    constructor
    · exact hc'.add hd'
    · simp_all

theorem hasFwdDeriv_sub {xdx ydy zdz} {c d : X → TY}
    (hc : HasFwdDeriv 𝕜 c xdx ydy) (hd : HasFwdDeriv 𝕜 d xdx zdz) :
    HasFwdDeriv 𝕜 (fun x => c x - d x) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       (y - z, dy - dz)) where
  deriv := by
    obtain ⟨c', hc', hcsym, hcout⟩ := hc.deriv
    obtain ⟨d', hd', hdsym, hdout⟩ := hd.deriv
    use c' - d'
    constructor
    · exact hc'.sub hd'
    · simp_all

theorem hasFwdDeriv_neg {xdx ydy} {c : X → TY}
    (hc : HasFwdDeriv 𝕜 c xdx ydy) :
    HasFwdDeriv 𝕜 (fun x => -c x) xdx
      (let (y, dy) := ydy
       (-y, -dy)) where
  deriv := by
    obtain ⟨c', hc', hcsym, hcout⟩ := hc.deriv
    use -c'
    constructor
    · exact hc'.neg
    · simp_all

theorem hasFwdDeriv_const_smul {xdx ydy} {f : X → TY}
    (hf : HasFwdDeriv 𝕜 f xdx ydy) (c : 𝕜) :
    HasFwdDeriv 𝕜 (fun x => c • f x) xdx
      (let (y, dy) := ydy
       (c • y, c • dy)) where
  deriv := by
    obtain ⟨f', hf', hfsym, hfout⟩ := hf.deriv
    use c • f'
    constructor
    · exact hf'.const_smul c
    · simp_all

theorem hasFwdDeriv_smul_const {xdx ydy} {c : X → 𝕜}
    (hc : HasFwdDeriv 𝕜 c xdx ydy) (f : TY) :
    HasFwdDeriv 𝕜 (fun x => c x • f) xdx
      (let (y, dy) := ydy
       (y • f, dy • f)) where
  deriv := by
    obtain ⟨c', hc', hcsym, hcout⟩ := hc.deriv
    use c'.smulRight f
    constructor
    · exact hc'.smul_const f
    · simp_all

theorem hasFwdDeriv_smul {xdx ydy zdz} {c : X → 𝕜} {f : X → TY}
    (hc : HasFwdDeriv 𝕜 c xdx ydy) (hf : HasFwdDeriv 𝕜 f xdx zdz) :
    HasFwdDeriv 𝕜 (fun x => c x • f x) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       let y := y
       let z := z
       (y • z, y • dz + dy • z)) where
  deriv := by
    obtain ⟨c', hc', hcsym, hcout⟩ := hc.deriv
    obtain ⟨f', hf', hfsym, hfout⟩ := hf.deriv
    use c xdx.1 • f' + c'.smulRight (f xdx.1)
    constructor
    · exact hc'.smul hf'
    · simp_all

theorem hasFwdDeriv_sum {ι : Type*} {u : Finset ι} {A : ι → X → TY}
    {x : X} {e : ι → TY} {xdx : X × TX} {ydy : ι → TY × TY}
    (h : ∀ i ∈ u, HasFwdDeriv 𝕜 (A i) xdx (ydy i)) :
    HasFwdDeriv 𝕜 (∑ i ∈ u, A i) xdx
      (∑ i ∈ u, ydy i) where
  deriv := by sorry
    -- choose! A' hA' hAsym hAout using fun i hi => (h i hi).deriv
    -- use ∑ i ∈ u, A' i
    -- constructor
    -- · exact HasTDerivAt.sum hA'
    -- · constructor
    --   · simp only [Finset.sum_apply]
    --     exact Finset.sum_congr rfl fun i hi => hAsym i hi
    --   · apply Prod.ext
    --     · simp only [Prod.fst_sum, Finset.sum_apply]
    --       exact Finset.sum_congr rfl fun i hi => by
    --         simpa using congrArg Prod.fst (hAout i hi)
    --     · simp only [Prod.snd_sum, ContinuousLinearMap.sum_apply]
    --       exact Finset.sum_congr rfl fun i hi => by
    --         simpa using congrArg Prod.snd (hAout i hi)

theorem hasFwdDeriv_mul {A : Type*} [NormedCommRing A] [NormedAlgebra 𝕜 A]
    {xdx ydy zdz} {c d : X → A}
    (hc : HasFwdDeriv 𝕜 c xdx ydy) (hd : HasFwdDeriv 𝕜 d xdx zdz) :
    HasFwdDeriv 𝕜 (fun x => c x * d x) xdx
      (let (y, dy) := ydy
       let (z, dz) := zdz
       let y := y
       let z := z
       have dy := dy
       have dz := dz
       (y * z, y * dz + z * dy)) where
  deriv := by
    obtain ⟨c', hc', hcsym, hcout⟩ := hc.deriv
    obtain ⟨d', hd', hdsym, hdout⟩ := hd.deriv
    use c xdx.1 • d' + d xdx.1 • c'
    constructor
    · exact hc'.mul hd'
    · simp_all

end Rules


-- section RealRules

-- variable {TX TY X : Type*}
-- variable [NormedAddCommGroup TX] [NormedSpace ℝ TX]
-- variable [NormedAddCommGroup TY] [NormedSpace ℝ TY]
-- variable [TopologicalSpace X] [TopologicalFiberedAddTorsor TX X]

-- theorem hasFwdDeriv_norm {x e xdx ydy} {f : X → TY} {g' : TY →L[ℝ] ℝ}
--     (hf : HasFwdDeriv ℝ f x e xdx ydy)
--     (hnorm : HasFDerivAt (fun y : TY => ‖y‖) g' ydy.1) :
--     HasFwdDeriv ℝ (fun x => ‖f x‖) x ‖e‖ xdx
--       (let (y, dy) := ydy
--        (‖y‖, g' dy)) where
--   deriv := by
--     obtain ⟨f', hf', hfsym, hfout⟩ := hf.deriv
--     have hx : ydy.1 = f xdx.1 := by simp_all
--     rw [hx] at hnorm
--     use g'.comp f'
--     constructor
--     · exact hf'.norm hnorm
--     · simp_all

-- end RealRules


-- section RealInnerProductRules

-- variable {TX TY X : Type*}
-- variable [NormedAddCommGroup TX] [NormedSpace ℝ TX]
-- variable [NormedAddCommGroup TY] [InnerProductSpace ℝ TY]
-- variable [TopologicalSpace X] [TopologicalFiberedAddTorsor TX X]

-- theorem hasFwdDeriv_inner {x e₁ e₂ xdx ydy zdz} {f g : X → TY}
--     (hf : HasFwdDeriv ℝ f x e₁ xdx ydy) (hg : HasFwdDeriv ℝ g x e₂ xdx zdz) :
--     HasFwdDeriv ℝ (fun x => inner (𝕜 := ℝ) (f x) (g x)) x
--       (inner (𝕜 := ℝ) e₁ e₂) xdx
--       (let (y, dy) := ydy
--        let (z, dz) := zdz
--        let y := y
--        let z := z
--        (inner (𝕜 := ℝ) y z, inner (𝕜 := ℝ) y dz + inner (𝕜 := ℝ) dy z)) where
--   deriv := by
--     obtain ⟨f', hf', hfsym, hfout⟩ := hf.deriv
--     obtain ⟨g', hg', hgsym, hgout⟩ := hg.deriv
--     use (fderivInnerCLM ℝ (f xdx.1, g xdx.1)).comp (f'.prod g')
--     constructor
--     · exact hf'.inner hg'
--     · simp_all [fderivInnerCLM_apply]

-- theorem hasFwdDeriv_norm_sq {x e xdx ydy} {f : X → TY}
--     (hf : HasFwdDeriv ℝ f x e xdx ydy) :
--     HasFwdDeriv ℝ (fun x => ‖f x‖ ^ 2) x (‖e‖ ^ 2) xdx
--       (let (y, dy) := ydy
--        (‖y‖ ^ 2, 2 • inner (𝕜 := ℝ) y dy)) where
--   deriv := by
--     obtain ⟨f', hf', hfsym, hfout⟩ := hf.deriv
--     use 2 • (innerSL ℝ (f xdx.1)).comp f'
--     constructor
--     · exact hf'.norm_sq
--     · simp_all

-- end RealInnerProductRules

-- end NumLean
