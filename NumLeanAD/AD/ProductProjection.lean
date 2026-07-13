import NumLeanAD.AD.TorsorCompatibility

namespace NumLean

open FiberedAddTorsor
open Filter

universe u v w z q v₁ w₁ v₂ w₂ v₃ w₃

/-- The topology laws for a fixed fibered additive torsor.  Unlike
`TopologicalFiberedAddTorsor`, this structure does not own or replace the torsor. -/
structure TopologicalFiberedAddTorsorLaws (G : Type v) (P : Type w)
    [AddGroup G] [TopologicalSpace G] [TopologicalSpace P] [FiberedAddTorsor G P] : Prop where
  continuous_vadd : Continuous fun gp : G × P => gp.1 +ᵥ gp.2
  continuous_vsub : Continuous fun pp : P × P => pp.1 -ᵥ pp.2
  eventually_fiber_nhds : ∀ p : P, ∀ᶠ q in nhds p, FiberedAddTorsor.fiber q p

namespace TopologicalFiberedAddTorsorLaws

variable {G : Type v} {P : Type w}
variable [AddGroup G] [TopologicalSpace G] [TopologicalSpace P] [FiberedAddTorsor G P]

/-- Forget only the distinction between laws and the legacy bundled class. -/
abbrev toTopologicalFiberedAddTorsor (laws : TopologicalFiberedAddTorsorLaws G P) :
    TopologicalFiberedAddTorsor G P where
  toFiberedAddTorsor := ‹FiberedAddTorsor G P›
  continuous_vadd := laws.continuous_vadd
  continuous_vsub := laws.continuous_vsub
  eventually_fiber_nhds := laws.eventually_fiber_nhds

@[simp] theorem toTopologicalFiberedAddTorsor_toFiberedAddTorsor
    (laws : TopologicalFiberedAddTorsorLaws G P) :
    laws.toTopologicalFiberedAddTorsor.toFiberedAddTorsor = ‹FiberedAddTorsor G P› := rfl

end TopologicalFiberedAddTorsorLaws

/-- A primal type and tangent type with exact, separately stored mathematical structures. -/
structure ProductSpace (𝕜 : Type u) [NontriviallyNormedField 𝕜] where
  Point : Type v
  Tangent : Type w
  normedAddCommGroup : NormedAddCommGroup Tangent
  normedSpace : @NormedSpace 𝕜 Tangent _ normedAddCommGroup.toSeminormedAddCommGroup
  topologicalSpace : TopologicalSpace Point
  fiberedAddTorsor : @FiberedAddTorsor Tangent Point normedAddCommGroup.toAddGroup
  topologyLaws :
    @TopologicalFiberedAddTorsorLaws Tangent Point normedAddCommGroup.toAddGroup
      normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
      topologicalSpace fiberedAddTorsor

namespace ProductSpace

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

instance (X : ProductSpace 𝕜) : NormedAddCommGroup X.Tangent := X.normedAddCommGroup
instance (X : ProductSpace 𝕜) : NormedSpace 𝕜 X.Tangent := X.normedSpace
instance (X : ProductSpace 𝕜) : TopologicalSpace X.Point := X.topologicalSpace
instance (X : ProductSpace 𝕜) : FiberedAddTorsor X.Tangent X.Point := X.fiberedAddTorsor
instance (X : ProductSpace 𝕜) : TopologicalFiberedAddTorsor X.Tangent X.Point :=
  X.topologyLaws.toTopologicalFiberedAddTorsor

/-- Construct a product space from exact structures and compatibility proofs. -/
def ofExact (TX : Type w) (X : Type v)
    (normedAddCommGroup : NormedAddCommGroup TX)
    (normedSpace : @NormedSpace 𝕜 TX _ normedAddCommGroup.toSeminormedAddCommGroup)
    (topologicalSpace : TopologicalSpace X)
    (fiberedAddTorsor : @FiberedAddTorsor TX X normedAddCommGroup.toAddGroup)
    (topologyLaws : @TopologicalFiberedAddTorsorLaws TX X normedAddCommGroup.toAddGroup
      normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
      topologicalSpace fiberedAddTorsor) : ProductSpace 𝕜 :=
  ⟨X, TX, normedAddCommGroup, normedSpace, topologicalSpace, fiberedAddTorsor, topologyLaws⟩

/-- Capture the currently supplied leaf structures exactly. -/
def of (TX : Type w) (X : Type v) [ng : NormedAddCommGroup TX]
    [ns : NormedSpace 𝕜 TX] [top : TopologicalSpace X]
    [torsor : TopologicalFiberedAddTorsor TX X] : ProductSpace 𝕜 :=
  ofExact TX X ng ns top torsor.toFiberedAddTorsor
    { continuous_vadd := torsor.continuous_vadd
      continuous_vsub := torsor.continuous_vsub
      eventually_fiber_nhds := torsor.eventually_fiber_nhds }

/-- The exact derivative proposition determined by two product spaces. -/
abbrev HasTDerivAt (X : ProductSpace.{u, v₁, w₁} 𝕜)
    (Y : ProductSpace.{u, v₂, w₂} 𝕜) (f : X.Point → Y.Point)
    (f' : X.Tangent →L[𝕜] Y.Tangent) (x : X.Point) : Prop :=
  @FiberedAddTorsor.HasTDerivAt 𝕜 X.Tangent Y.Tangent X.Point Y.Point
    _ X.normedAddCommGroup X.normedSpace Y.normedAddCommGroup Y.normedSpace
    X.topologicalSpace X.fiberedAddTorsor Y.fiberedAddTorsor f f' x

/-- The exact forward-derivative proposition determined by two product spaces. -/
abbrev HasFwdDeriv (X : ProductSpace.{u, v₁, w₁} 𝕜)
    (Y : ProductSpace.{u, v₂, w₂} 𝕜) (f : X.Point → Y.Point)
    (x : X.Point) (y : Y.Point) (xdx : X.Point × X.Tangent)
    (ydy : Y.Point × Y.Tangent) : Prop :=
  @NumLean.HasFwdDeriv 𝕜 X.Tangent Y.Tangent X.Point Y.Point _
    X.normedAddCommGroup X.normedSpace Y.normedAddCommGroup Y.normedSpace
    X.topologicalSpace Y.topologicalSpace X.fiberedAddTorsor Y.fiberedAddTorsor
    f x y xdx ydy

/-- Product structures are built directly from the exact component fields. -/
def prod (X : ProductSpace.{u, v₁, w₁} 𝕜) (Y : ProductSpace.{u, v₂, w₂} 𝕜) :
    ProductSpace.{u, max v₁ v₂, max w₁ w₂} 𝕜 :=
  let ng := @Prod.normedAddCommGroup X.Tangent Y.Tangent
    X.normedAddCommGroup Y.normedAddCommGroup
  let ns := @Prod.normedSpace 𝕜 X.Tangent Y.Tangent _
    X.normedAddCommGroup.toSeminormedAddCommGroup
    Y.normedAddCommGroup.toSeminormedAddCommGroup X.normedSpace Y.normedSpace
  let top := @instTopologicalSpaceProd X.Point Y.Point X.topologicalSpace Y.topologicalSpace
  let torsor := @FiberedAddTorsor.instProd X.Tangent Y.Tangent
    X.normedAddCommGroup.toAddGroup Y.normedAddCommGroup.toAddGroup X.Point Y.Point
    X.fiberedAddTorsor Y.fiberedAddTorsor
  let laws : @TopologicalFiberedAddTorsorLaws (X.Tangent × Y.Tangent) (X.Point × Y.Point)
      ng.toAddGroup ng.toMetricSpace.toUniformSpace.toTopologicalSpace top torsor := by
    let tx : @TopologicalFiberedAddTorsor X.Tangent X.Point
        X.normedAddCommGroup.toAddGroup
        X.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
        X.topologicalSpace := X.topologyLaws.toTopologicalFiberedAddTorsor
    let ty : @TopologicalFiberedAddTorsor Y.Tangent Y.Point
        Y.normedAddCommGroup.toAddGroup
        Y.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
        Y.topologicalSpace := Y.topologyLaws.toTopologicalFiberedAddTorsor
    let txy := @FiberedAddTorsor.instTopologicalFiberedAddTorsorProd
      X.Tangent Y.Tangent X.Point Y.Point X.normedAddCommGroup.toAddGroup
      Y.normedAddCommGroup.toAddGroup
      X.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
      Y.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
      X.topologicalSpace Y.topologicalSpace tx ty
    exact
      { continuous_vadd := txy.continuous_vadd
        continuous_vsub := txy.continuous_vsub
        eventually_fiber_nhds := txy.eventually_fiber_nhds }
  ofExact (X.Tangent × Y.Tangent) (X.Point × Y.Point) ng ns top torsor laws

@[simp] theorem prod_fiberedAddTorsor (X : ProductSpace.{u, v₁, w₁} 𝕜)
    (Y : ProductSpace.{u, v₂, w₂} 𝕜) :
    (X.prod Y).fiberedAddTorsor = @FiberedAddTorsor.instProd X.Tangent Y.Tangent
      X.normedAddCommGroup.toAddGroup Y.normedAddCommGroup.toAddGroup X.Point Y.Point
      X.fiberedAddTorsor Y.fiberedAddTorsor := rfl

end ProductSpace

/-- A typed product projection with parallel primal and tangent interpretations. -/
structure ProductProjection (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    (X : ProductSpace.{u, v, w} 𝕜) (Y : ProductSpace.{u, z, q} 𝕜) where
  private mk ::
  primal : X.Point → Y.Point
  tangent : X.Tangent →L[𝕜] Y.Tangent
  hasTDerivAt' : ∀ x, X.HasTDerivAt Y primal tangent x

namespace ProductProjection

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

def id (X : ProductSpace.{u, v₁, w₁} 𝕜) : ProductProjection 𝕜 X X :=
  ⟨fun x => x, ContinuousLinearMap.id 𝕜 _, hasTDerivAt_id⟩

def fst (X : ProductSpace.{u, v₁, w₁} 𝕜) (Y : ProductSpace.{u, v₂, w₂} 𝕜) :
    ProductProjection 𝕜 (X.prod Y) X :=
  ⟨Prod.fst, ContinuousLinearMap.fst 𝕜 X.Tangent Y.Tangent, hasTDerivAt_fst⟩

def snd (X : ProductSpace.{u, v₁, w₁} 𝕜) (Y : ProductSpace.{u, v₂, w₂} 𝕜) :
    ProductProjection 𝕜 (X.prod Y) Y :=
  ⟨Prod.snd, ContinuousLinearMap.snd 𝕜 X.Tangent Y.Tangent, hasTDerivAt_snd⟩

def comp {X : ProductSpace.{u, v₁, w₁} 𝕜} {Y : ProductSpace.{u, v₂, w₂} 𝕜}
    {Z : ProductSpace.{u, v₃, w₃} 𝕜}
    (outer : ProductProjection 𝕜 Y Z) (inner : ProductProjection 𝕜 X Y) :
    ProductProjection 𝕜 X Z :=
  ⟨fun x => outer.primal (inner.primal x), outer.tangent.comp inner.tangent,
    fun x => (outer.hasTDerivAt' (inner.primal x)).comp (inner.hasTDerivAt' x)⟩

def prodMk {X : ProductSpace.{u, v₁, w₁} 𝕜} {Y : ProductSpace.{u, v₂, w₂} 𝕜}
    {Z : ProductSpace.{u, v₃, w₃} 𝕜}
    (left : ProductProjection 𝕜 X Y) (right : ProductProjection 𝕜 X Z) :
    ProductProjection 𝕜 X (Y.prod Z) :=
  ⟨fun x => (left.primal x, right.primal x), left.tangent.prod right.tangent,
    fun x => (left.hasTDerivAt' x).prodMk (right.hasTDerivAt' x)⟩

theorem hasTDerivAt {X : ProductSpace.{u, v₁, w₁} 𝕜}
    {Y : ProductSpace.{u, v₂, w₂} 𝕜} (p : ProductProjection 𝕜 X Y) (x : X.Point) :
    X.HasTDerivAt Y p.primal p.tangent x :=
  p.hasTDerivAt' x

end ProductProjection

theorem hasFwdDeriv_productProjection
    {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {PX : ProductSpace.{u, v₁, w₁} 𝕜} {PY : ProductSpace.{u, v₂, w₂} 𝕜}
    {TZ : Type w₃} {Z : Type v₃}
    [ngZ : NormedAddCommGroup TZ] [nsZ : NormedSpace 𝕜 TZ]
    [topZ : TopologicalSpace Z] [torsorZ : FiberedAddTorsor TZ Z]
    (p : ProductProjection 𝕜 PX PY)
    {f : PX.Point → Z} {g : PY.Point → Z}
    {x : PX.Point} {y : PY.Point} {e : Z}
    {xdx : PX.Point × PX.Tangent} {ydy : Z × TZ}
    (hg : @HasFwdDeriv 𝕜 PY.Tangent TZ PY.Point Z _
      PY.normedAddCommGroup PY.normedSpace ngZ nsZ PY.topologicalSpace topZ
      PY.fiberedAddTorsor torsorZ g y e (p.primal xdx.1, p.tangent xdx.2) ydy)
    (hy : y = p.primal x) (hf : f = fun z => g (p.primal z)) :
    @HasFwdDeriv 𝕜 PX.Tangent TZ PX.Point Z _
      PX.normedAddCommGroup PX.normedSpace ngZ nsZ PX.topologicalSpace topZ
      PX.fiberedAddTorsor torsorZ f x e xdx ydy :=
  by
    obtain ⟨dg, hg', hge, hgout⟩ := hg.deriv
    use dg.comp p.tangent
    constructor
    · rw [hf]
      have hg'' : @FiberedAddTorsor.HasTDerivAt 𝕜 PY.Tangent TZ PY.Point Z _
          PY.normedAddCommGroup PY.normedSpace ngZ nsZ PY.topologicalSpace
          PY.fiberedAddTorsor torsorZ g dg (p.primal xdx.1) := by
        simpa using hg'
      let hp := p.hasTDerivAt xdx.1
      exact hg''.comp_of_continuousAt hp hp.continuousAt
        (continuousAt_vadd_const (G := PX.Tangent) xdx.1)
    · constructor
      · rw [hf]
        change e = g (p.primal x)
        rw [← hy]
        exact hge
      · rw [hf]
        change ydy = (g (p.primal xdx.1), (dg.comp p.tangent) xdx.2)
        simpa using hgout

/-- Product projection with an explicitly compatible source torsor. The conclusion retains the
caller's torsor rather than replacing it with the descriptor's componentwise product torsor. -/
theorem hasFwdDeriv_productProjection_compatibleSource
    {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {PX : ProductSpace.{u, v₁, w₁} 𝕜} {PY : ProductSpace.{u, v₂, w₂} 𝕜}
    {TZ : Type w₃} {Z : Type v₃}
    [ngZ : NormedAddCommGroup TZ] [nsZ : NormedSpace 𝕜 TZ]
    [topZ : TopologicalSpace Z] [torsorZ : FiberedAddTorsor TZ Z]
    (sourceTorsor : @FiberedAddTorsor PX.Tangent PX.Point
      PX.normedAddCommGroup.toAddGroup)
    (sourceCompatible : FiberedAddTorsor.VAddCompatible PX.fiberedAddTorsor sourceTorsor)
    (p : ProductProjection 𝕜 PX PY)
    {f : PX.Point → Z} {g : PY.Point → Z}
    {x : PX.Point} {y : PY.Point} {e : Z}
    {xdx : PX.Point × PX.Tangent} {ydy : Z × TZ}
    (hg : @HasFwdDeriv 𝕜 PY.Tangent TZ PY.Point Z _
      PY.normedAddCommGroup PY.normedSpace ngZ nsZ PY.topologicalSpace topZ
      PY.fiberedAddTorsor torsorZ g y e (p.primal xdx.1, p.tangent xdx.2) ydy)
    (hy : y = p.primal x) (hf : f = fun z => g (p.primal z)) :
    @HasFwdDeriv 𝕜 PX.Tangent TZ PX.Point Z _
      PX.normedAddCommGroup PX.normedSpace ngZ nsZ PX.topologicalSpace topZ
      sourceTorsor torsorZ f x e xdx ydy := by
  apply (FiberedAddTorsor.hasFwdDeriv_iff_of_vaddCompatible
    PX.fiberedAddTorsor sourceTorsor torsorZ sourceCompatible f x e xdx ydy).mp
  exact hasFwdDeriv_productProjection p hg hy hf

end NumLean
