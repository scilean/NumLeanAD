import NumLean.Mathlib.Calculus.TDeriv
import NumLeanAD.Mathlib.FiberedAddTorsor.Pi
import NumLeanAD.Mathlib.AdjointSpace.Adjoint

namespace NumLean

open Filter
open FiberedAddTorsor
open scoped Topology

variable (𝕜 : Type*) in
structure HasRevDeriv
    {TX TY X Y : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup TX] [NormedSpace 𝕜 TX] [AdjointSpace 𝕜 TX] [CompleteSpace TX]
    [NormedAddCommGroup TY] [NormedSpace 𝕜 TY] [AdjointSpace 𝕜 TY] [CompleteSpace TY]
    [TopologicalSpace X] [TopologicalSpace Y]
    [FiberedAddTorsor TX X] [FiberedAddTorsor TY Y]
    (f : X → Y) (x : X) (ydf' : Y × (TY → TX → TX)) : Prop where
  deriv : ∃ f' : TX →L[𝕜] TY,
    HasTDerivAt f f' x ∧
    ydf' = (f x, fun dy dx => dx + adjoint 𝕜 f' dy)

section Rules

variable {𝕜 TX TY TZ X Y Z : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup TX] [NormedSpace 𝕜 TX] [AdjointSpace 𝕜 TX] [CompleteSpace TX]
variable [NormedAddCommGroup TY] [NormedSpace 𝕜 TY] [AdjointSpace 𝕜 TY] [CompleteSpace TY]
variable [NormedAddCommGroup TZ] [NormedSpace 𝕜 TZ] [AdjointSpace 𝕜 TZ] [CompleteSpace TZ]
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [TopologicalFiberedAddTorsor TX X]
variable [TopologicalFiberedAddTorsor TY Y]
variable [TopologicalFiberedAddTorsor TZ Z]

theorem hasRevDeriv_from_hasTDerivAt_hasAdjoint
    {f : X → Y} {x : X} {df : TX →L[𝕜] TY} (deriv : HasTDerivAt f df x)
    {df' : TY → TX} (adjoint : HasAdjoint 𝕜 df df')
    {ydf' : Y × (TY → TX → TX)}
    (eq : ydf' = (f x, fun dy dx => dx + df' dy)) :
    HasRevDeriv 𝕜 f x ydf' := by
  constructor
  refine ⟨df, deriv, ?_⟩
  rw [eq, adjoint.adjoint]

theorem hasRevDeriv_ydf'_congr (f : X → Y) (x : X)
    (ydf' ydf'' : Y × (TY → TX → TX))
    (deriv : HasRevDeriv 𝕜 f x ydf') (eq : ydf' = ydf'') :
    HasRevDeriv 𝕜 f x ydf'' := by
  rw [← eq]
  exact deriv

theorem HasRevDeriv.value_eq {f : X → Y} {x : X} {ydf'}
    (h : HasRevDeriv 𝕜 f x ydf') : ydf'.1 = f x := by
  obtain ⟨_, _, hout⟩ := h.deriv
  exact congrArg Prod.fst hout

theorem HasRevDeriv.deriv_adjoint {f : X → Y} {x : X} {ydf'}
    (h : HasRevDeriv 𝕜 f x ydf') :
    ∃ df : TX →L[𝕜] TY,
      HasTDerivAt f df x ∧ HasAdjoint 𝕜 df (fun dy => ydf'.2 dy 0) := by
  obtain ⟨df, hdf, hout⟩ := h.deriv
  refine ⟨df, hdf, ?_⟩
  rw [hout]
  simpa using df.hasAdjoint_adjoint

theorem hasRevDeriv_id (x : X) :
    HasRevDeriv 𝕜 (fun x : X => x) x (x, fun dx dx' => dx' + dx) := by
  apply hasRevDeriv_from_hasTDerivAt_hasAdjoint
      (df := ContinuousLinearMap.id 𝕜 TX) (df' := fun dx => dx)
  · exact hasTDerivAt_id x
  · exact hasAdjoint_id
  · rfl

theorem hasRevDeriv_const (x : X) (y : Y) :
    HasRevDeriv 𝕜 (fun _ : X => y) x (y, fun _ dx => dx) := by
  refine hasRevDeriv_from_hasTDerivAt_hasAdjoint
    (df := (0 : TX →L[𝕜] TY)) (df' := fun _ : TY => (0 : TX)) ?_ ?_ ?_
  · exact hasTDerivAt_const y x
  · exact hasAdjoint_zero (𝕜 := 𝕜) (E := TX) (F := TY)
  · simp

theorem hasRevDeriv_comp {x ydg' zdf'}
    {g : X → Y} (hg : HasRevDeriv 𝕜 g x ydg')
    {f : Y → Z} (hf : HasRevDeriv 𝕜 f ydg'.1 zdf') :
    HasRevDeriv 𝕜 (fun x => f (g x)) x
      (let (_, dg') := ydg'
       let (z, df') := zdf'
       (z, fun dz dx => dg' (df' dz 0) dx)) := by
  obtain ⟨dg, hg, hgout⟩ := hg.deriv
  obtain ⟨df, hf, hfout⟩ := hf.deriv
  have hy : ydg'.1 = g x := congrArg Prod.fst hgout
  have hf' : HasTDerivAt f df (g x) := by simpa [hy] using hf
  refine hasRevDeriv_from_hasTDerivAt_hasAdjoint
    (df := df.comp dg)
    (df' := fun dz => adjoint 𝕜 dg (adjoint 𝕜 df dz)) ?_ ?_ ?_
  · exact hf'.comp hg
  · exact df.hasAdjoint_adjoint.comp dg.hasAdjoint_adjoint
  · rw [hgout, hfout]
    simp [hy]

theorem hasRevDeriv_prod {x ydg' zdf'}
    {g : X → Y} (hg : HasRevDeriv 𝕜 g x ydg')
    {f : X → Z} (hf : HasRevDeriv 𝕜 f x zdf') :
    HasRevDeriv 𝕜 (fun x => (g x, f x)) x
      (let (y, dg') := ydg'
       let (z, df') := zdf'
       ((y, z), fun dyz dx =>
         let dx := dg' dyz.1 dx
         df' dyz.2 dx)) := by
  obtain ⟨dg, hg, hgout⟩ := hg.deriv
  obtain ⟨df, hf, hfout⟩ := hf.deriv
  refine hasRevDeriv_from_hasTDerivAt_hasAdjoint
    (df := dg.prod df)
    (df' := fun dyz => adjoint 𝕜 dg dyz.1 + adjoint 𝕜 df dyz.2) ?_ ?_ ?_
  · exact hg.prodMk hf
  · exact dg.hasAdjoint_adjoint.prodMk df.hasAdjoint_adjoint
  · rw [hgout, hfout]
    simp [add_assoc]

theorem hasRevDeriv_let {x ydg' zdf'}
    {g : X → Y} (hg : HasRevDeriv 𝕜 g x ydg')
    {f : Y → X → Z}
    (hf : HasRevDeriv 𝕜 (fun yx : Y × X => f yx.1 yx.2) (ydg'.1, x) zdf') :
    HasRevDeriv 𝕜
      (fun x =>
        let y := g x
        f y x)
      x
      (let (y, dg') := ydg'
       let (z, df') := zdf'
       (z, fun dz dx =>
         let dydx := df' dz (0, dx)
         dg' dydx.1 dydx.2)) := by
  sorry

theorem hasRevDeriv_fst (xy : X × Y) :
    HasRevDeriv 𝕜 (Prod.fst : X × Y → X) xy
      (xy.1, fun dx dxy => dxy + (dx, 0)) := by
  refine hasRevDeriv_from_hasTDerivAt_hasAdjoint
    (df := ContinuousLinearMap.fst 𝕜 TX TY) (df' := fun dx => (dx, 0)) ?_ ?_ ?_
  · exact hasTDerivAt_fst xy
  · exact (hasAdjoint_id (𝕜 := 𝕜) (E := TX × TY)).fst
  · rfl

theorem hasRevDeriv_snd (xy : X × Y) :
    HasRevDeriv 𝕜 (Prod.snd : X × Y → Y) xy
      (xy.2, fun dy dxy => dxy + (0, dy)) := by
  refine hasRevDeriv_from_hasTDerivAt_hasAdjoint
    (df := ContinuousLinearMap.snd 𝕜 TX TY) (df' := fun dy => (0, dy)) ?_ ?_ ?_
  · exact hasTDerivAt_snd xy
  · exact (hasAdjoint_id (𝕜 := 𝕜) (E := TX × TY)).snd
  · rfl

theorem hasRevDeriv_comp_fst {x ydg'} {g : X → Y × Z}
    (hg : HasRevDeriv 𝕜 g x ydg') :
    HasRevDeriv 𝕜 (fun x => (g x).1) x
      (let (yz, dg') := ydg'
       (yz.1, fun dy dx => dg' (dy, 0) dx)) := by
  simpa using hasRevDeriv_comp hg (hasRevDeriv_fst (𝕜 := 𝕜) ydg'.1)

theorem hasRevDeriv_comp_snd {x ydg'} {g : X → Y × Z}
    (hg : HasRevDeriv 𝕜 g x ydg') :
    HasRevDeriv 𝕜 (fun x => (g x).2) x
      (let (yz, dg') := ydg'
       (yz.2, fun dz dx => dg' (0, dz) dx)) := by
  simpa using hasRevDeriv_comp hg (hasRevDeriv_snd (𝕜 := 𝕜) ydg'.1)

theorem hasRevDeriv_add {x ydc' zdd'} {c d : X → TY}
    (hc : HasRevDeriv 𝕜 c x ydc') (hd : HasRevDeriv 𝕜 d x zdd') :
    HasRevDeriv 𝕜 (fun x => c x + d x) x
      (let (y, dc') := ydc'
       let (z, dd') := zdd'
       (y + z, fun dy dx =>
         let dx := dc' dy dx
         dd' dy dx)) := by
  obtain ⟨dc, hc, hcout⟩ := hc.deriv
  obtain ⟨dd, hd, hdout⟩ := hd.deriv
  refine hasRevDeriv_from_hasTDerivAt_hasAdjoint
    (df := dc + dd)
    (df' := fun dy => adjoint 𝕜 dc dy + adjoint 𝕜 dd dy) ?_ ?_ ?_
  · exact hc.add hd
  · exact dc.hasAdjoint_adjoint.add dd.hasAdjoint_adjoint
  · rw [hcout, hdout]
    simp [add_assoc]

theorem hasRevDeriv_sub {x ydc' zdd'} {c d : X → TY}
    (hc : HasRevDeriv 𝕜 c x ydc') (hd : HasRevDeriv 𝕜 d x zdd') :
    HasRevDeriv 𝕜 (fun x => c x - d x) x
      (let (y, dc') := ydc'
       let (z, dd') := zdd'
       (y - z, fun dy dx =>
         let dx := dc' dy dx
         dd' (-dy) dx)) := by
  obtain ⟨dc, hc, hcout⟩ := hc.deriv
  obtain ⟨dd, hd, hdout⟩ := hd.deriv
  refine hasRevDeriv_from_hasTDerivAt_hasAdjoint
    (df := dc - dd)
    (df' := fun dy => adjoint 𝕜 dc dy - adjoint 𝕜 dd dy) ?_ ?_ ?_
  · exact hc.sub hd
  · exact dc.hasAdjoint_adjoint.sub dd.hasAdjoint_adjoint
  · rw [hcout, hdout]
    have hneg (dy : TY) : adjoint 𝕜 dd (-dy) = -adjoint 𝕜 dd dy := by
      exact dd.hasAdjoint_adjoint.map_neg dy
    simp [hneg, sub_eq_add_neg, add_assoc]

theorem hasRevDeriv_neg {x ydc'} {c : X → TY}
    (hc : HasRevDeriv 𝕜 c x ydc') :
    HasRevDeriv 𝕜 (fun x => -c x) x
      (let (y, dc') := ydc'
       (-y, fun dy dx => dc' (-dy) dx)) := by
  obtain ⟨dc, hc, hcout⟩ := hc.deriv
  refine hasRevDeriv_from_hasTDerivAt_hasAdjoint
    (df := -dc) (df' := fun dy => -adjoint 𝕜 dc dy) ?_ ?_ ?_
  · exact hc.neg
  · exact dc.hasAdjoint_adjoint.neg
  · rw [hcout]
    have hneg (dy : TY) : adjoint 𝕜 dc (-dy) = -adjoint 𝕜 dc dy := by
      exact dc.hasAdjoint_adjoint.map_neg dy
    simp [hneg]

open ComplexConjugate in
theorem hasRevDeriv_const_smul {x ydf'} {f : X → TY}
    (hf : HasRevDeriv 𝕜 f x ydf') (c : 𝕜) :
    HasRevDeriv 𝕜 (fun x => c • f x) x
      (let (y, df') := ydf'
       (c • y, fun dy dx => df' ((conj c) • dy) dx)) := by
  obtain ⟨df, hf, hfout⟩ := hf.deriv
  refine hasRevDeriv_from_hasTDerivAt_hasAdjoint
    (df := c • df) (df' := fun dy => (conj c) • adjoint 𝕜 df dy) ?_ ?_ ?_
  · exact hf.const_smul c
  · exact df.hasAdjoint_adjoint.smul_left c
  · rw [hfout]
    have hsmul (dy : TY) :
        adjoint 𝕜 df ((conj c) • dy) = (conj c) • adjoint 𝕜 df dy := by
      exact df.hasAdjoint_adjoint.map_smul (conj c) dy
    simp [hsmul]

open ComplexConjugate in
theorem hasRevDeriv_mul {x ydc' zdd'} {c d : X → 𝕜}
    (hc : HasRevDeriv 𝕜 c x ydc') (hd : HasRevDeriv 𝕜 d x zdd') :
    HasRevDeriv 𝕜 (fun x => c x * d x) x
      (let (y, dc') := ydc'
       let (z, dd') := zdd'
       (y * z, fun dy dx =>
         let dx := dc' ((conj z) • dy) dx
         dd' ((conj y) • dy) dx)) := by
  obtain ⟨dc, hc, hcout⟩ := hc.deriv
  obtain ⟨dd, hd, hdout⟩ := hd.deriv
  refine hasRevDeriv_from_hasTDerivAt_hasAdjoint
    (df := d x • dc + c x • dd)
    (df' := fun dy =>
      (conj (d x)) • adjoint 𝕜 dc dy + (conj (c x)) • adjoint 𝕜 dd dy) ?_ ?_ ?_
  · simpa [add_comm] using hc.mul hd
  · exact (dc.hasAdjoint_adjoint.smul_left (d x)).add
      (dd.hasAdjoint_adjoint.smul_left (c x))
  · rw [hcout, hdout]
    have hcsmul (a : 𝕜) (dy : 𝕜) :
        adjoint 𝕜 dc (a • dy) = a • adjoint 𝕜 dc dy := by
      exact dc.hasAdjoint_adjoint.map_smul a dy
    have hdsmul (a : 𝕜) (dy : 𝕜) :
        adjoint 𝕜 dd (a • dy) = a • adjoint 𝕜 dd dy := by
      exact dd.hasAdjoint_adjoint.map_smul a dy
    dsimp only
    apply Prod.ext
    · rfl
    · funext dy dx
      change dx + adjoint 𝕜 dc ((conj (d x)) • dy) +
          adjoint 𝕜 dd ((conj (c x)) • dy) =
        dx + ((conj (d x)) • adjoint 𝕜 dc dy +
          (conj (c x)) • adjoint 𝕜 dd dy)
      rw [hcsmul, hdsmul]
      simp [add_assoc]

end Rules
