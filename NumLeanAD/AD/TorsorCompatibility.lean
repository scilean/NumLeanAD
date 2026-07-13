import NumLeanAD.AD.HasFwdDeriv

namespace NumLean

open FiberedAddTorsor

namespace FiberedAddTorsor

/-- Two torsors have the same translation operation. This is the exact source-side law used by
`HasTDerivAt`; it deliberately does not identify the torsor records. -/
structure VAddCompatible {G P : Type*} [AddGroup G]
    (a b : FiberedAddTorsor G P) : Prop where
  vadd_eq : ∀ g p, a.toAddAction.toVAdd.vadd g p = b.toAddAction.toVAdd.vadd g p

/-- Pointwise compatibility of the data fields that occur in tangent derivatives. -/
structure Compatible {G P : Type*} [AddGroup G]
    (a b : FiberedAddTorsor G P) : Prop extends VAddCompatible a b where
  vsub_eq : ∀ p q, a.toVSub.vsub p q = b.toVSub.vsub p q
  fiber_iff : ∀ p q, a.fiber p q ↔ b.fiber p q

theorem VAddCompatible.refl {G P : Type*} [AddGroup G] (a : FiberedAddTorsor G P) :
    VAddCompatible a a := ⟨fun _ _ => rfl⟩

theorem Compatible.refl {G P : Type*} [AddGroup G] (a : FiberedAddTorsor G P) :
    Compatible a a := ⟨⟨fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- The standard self torsor on a product and the product of the standard self torsors have the
same operations. Their fibers are only logically equivalent (`True` versus `True ∧ True`). -/
theorem compatible_standardSelf_prod {G H : Type*} [AddGroup G] [AddGroup H] :
    Compatible
      (@NumLean.instFiberedAddTorsor (G × H) Prod.instAddGroup)
      (@FiberedAddTorsor.instProd G H _ _ G H
        (@NumLean.instFiberedAddTorsor G _) (@NumLean.instFiberedAddTorsor H _)) := by
  constructor
  · exact ⟨fun _ _ => rfl⟩
  · intros; rfl
  · intros; exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩

/-- Transport tangent derivatives between compatible source and target torsors without equating
their class values. -/
theorem hasTDerivAt_iff_of_compatible
    {𝕜 E F X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace X] [TopologicalSpace Y]
    (sourceA sourceB : FiberedAddTorsor E X)
    (targetA targetB : FiberedAddTorsor F Y)
    (hs : Compatible sourceA sourceB) (ht : Compatible targetA targetB)
    (f : X → Y) (f' : E →L[𝕜] F) (x : X) :
    @HasTDerivAt 𝕜 E F X Y _ _ _ _ _ _ sourceA targetA f f' x ↔
      @HasTDerivAt 𝕜 E F X Y _ _ _ _ _ _ sourceB targetB f f' x := by
  simp only [HasTDerivAt, HasTDerivWithinAt]
  constructor
  · rintro ⟨hfiber, hderiv⟩
    refine ⟨hfiber.mono fun y hy => (ht.fiber_iff _ _).mp hy, ?_⟩
    change HasFDerivWithinAt
      (fun v => targetA.toVSub.vsub
        (f (sourceA.toAddAction.toVAdd.vadd v x)) (f x)) f' _ 0 at hderiv
    change HasFDerivWithinAt
      (fun v => targetB.toVSub.vsub
        (f (sourceB.toAddAction.toVAdd.vadd v x)) (f x)) f' _ 0
    simpa only [hs.vadd_eq, ht.vsub_eq] using hderiv
  · rintro ⟨hfiber, hderiv⟩
    refine ⟨hfiber.mono fun y hy => (ht.fiber_iff _ _).mpr hy, ?_⟩
    change HasFDerivWithinAt
      (fun v => targetB.toVSub.vsub
        (f (sourceB.toAddAction.toVAdd.vadd v x)) (f x)) f' _ 0 at hderiv
    change HasFDerivWithinAt
      (fun v => targetA.toVSub.vsub
        (f (sourceA.toAddAction.toVAdd.vadd v x)) (f x)) f' _ 0
    simpa only [hs.vadd_eq, ht.vsub_eq] using hderiv

/-- Source-only transport, requiring exactly the translation law used in displacement
coordinates. -/
theorem hasTDerivAt_iff_of_vaddCompatible
    {𝕜 E F X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace X] [TopologicalSpace Y]
    (sourceA sourceB : FiberedAddTorsor E X) (target : FiberedAddTorsor F Y)
    (hs : VAddCompatible sourceA sourceB)
    (f : X → Y) (f' : E →L[𝕜] F) (x : X) :
    @HasTDerivAt 𝕜 E F X Y _ _ _ _ _ _ sourceA target f f' x ↔
      @HasTDerivAt 𝕜 E F X Y _ _ _ _ _ _ sourceB target f f' x := by
  simp only [HasTDerivAt, HasTDerivWithinAt]
  apply and_congr Iff.rfl
  change HasFDerivWithinAt
      (fun v => target.toVSub.vsub
        (f (sourceA.toAddAction.toVAdd.vadd v x)) (f x)) f'
      ((fun v => sourceA.toAddAction.toVAdd.vadd v x) ⁻¹' Set.univ) 0 ↔
    HasFDerivWithinAt
      (fun v => target.toVSub.vsub
        (f (sourceB.toAddAction.toVAdd.vadd v x)) (f x)) f'
      ((fun v => sourceB.toAddAction.toVAdd.vadd v x) ⁻¹' Set.univ) 0
  simp only [hs.vadd_eq]

/-- Forward derivatives transport along compatible torsors; output data is unchanged. -/
theorem hasFwdDeriv_iff_of_compatible
    {𝕜 TX TY X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup TX] [NormedSpace 𝕜 TX]
    [NormedAddCommGroup TY] [NormedSpace 𝕜 TY]
    [TopologicalSpace X] [TopologicalSpace Y]
    (sourceA sourceB : FiberedAddTorsor TX X)
    (targetA targetB : FiberedAddTorsor TY Y)
    (hs : Compatible sourceA sourceB) (ht : Compatible targetA targetB)
    (f : X → Y) (x : X) (y : Y) (xdx : X × TX) (ydy : Y × TY) :
    @NumLean.HasFwdDeriv 𝕜 TX TY X Y _ _ _ _ _ _ _ sourceA targetA f x y xdx ydy ↔
      @NumLean.HasFwdDeriv 𝕜 TX TY X Y _ _ _ _ _ _ _ sourceB targetB f x y xdx ydy := by
  constructor <;> intro h
  · obtain ⟨⟨f', hf', hrest⟩⟩ := h
    exact @NumLean.HasFwdDeriv.mk 𝕜 TX TY X Y _ _ _ _ _ _ _ sourceB targetB
      f x y xdx ydy ⟨f', (hasTDerivAt_iff_of_compatible sourceA sourceB
        targetA targetB hs ht f f' xdx.1).mp hf', hrest⟩
  · obtain ⟨⟨f', hf', hrest⟩⟩ := h
    exact @NumLean.HasFwdDeriv.mk 𝕜 TX TY X Y _ _ _ _ _ _ _ sourceA targetA
      f x y xdx ydy ⟨f', (hasTDerivAt_iff_of_compatible sourceA sourceB
        targetA targetB hs ht f f' xdx.1).mpr hf', hrest⟩

/-- Source-only forward-derivative transport. -/
theorem hasFwdDeriv_iff_of_vaddCompatible
    {𝕜 TX TY X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup TX] [NormedSpace 𝕜 TX]
    [NormedAddCommGroup TY] [NormedSpace 𝕜 TY]
    [TopologicalSpace X] [TopologicalSpace Y]
    (sourceA sourceB : FiberedAddTorsor TX X) (target : FiberedAddTorsor TY Y)
    (hs : VAddCompatible sourceA sourceB)
    (f : X → Y) (x : X) (y : Y) (xdx : X × TX) (ydy : Y × TY) :
    @NumLean.HasFwdDeriv 𝕜 TX TY X Y _ _ _ _ _ _ _ sourceA target f x y xdx ydy ↔
      @NumLean.HasFwdDeriv 𝕜 TX TY X Y _ _ _ _ _ _ _ sourceB target f x y xdx ydy := by
  constructor <;> intro h
  · obtain ⟨⟨f', hf', hrest⟩⟩ := h
    exact @NumLean.HasFwdDeriv.mk 𝕜 TX TY X Y _ _ _ _ _ _ _ sourceB target
      f x y xdx ydy ⟨f', (hasTDerivAt_iff_of_vaddCompatible sourceA sourceB
        target hs f f' xdx.1).mp hf', hrest⟩
  · obtain ⟨⟨f', hf', hrest⟩⟩ := h
    exact @NumLean.HasFwdDeriv.mk 𝕜 TX TY X Y _ _ _ _ _ _ _ sourceA target
      f x y xdx ydy ⟨f', (hasTDerivAt_iff_of_vaddCompatible sourceA sourceB
        target hs f f' xdx.1).mpr hf', hrest⟩

end FiberedAddTorsor

end NumLean
