module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import NumLeanAD.Mathlib.AdjointSpace.Adjoint
public import NumLeanAD.Meta.Notation.LetPrime
public import NumLeanAD.Analysis.IsContinuousLinearMap
public import NumLeanAD.Mathlib.Data.Fin.Foldl
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
public import NumLeanAD.Meta.Tactic.DataSynth.Rule

@[expose] public section

namespace NumLeanAD

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [AdjointSpace K Z]

/-- `let y := v; f y` as an application: what the reverse engine matches a `let` under a binder as,
where a node has no let levels (`Fwd.lean`, `visit`), so that its two rules, `letIn_rule` and
`letIn_const_rule`, are ordinary rules. -/
@[inline] def letIn {α : Sort*} {β : Sort*} (v : α) (f : α → β) : β := f v

variable (K)
@[data_synth out f' in f]
structure HasRevFDeriv (f : X → Y) (f' : X → Y×(Y→X)) where
  val : ∀ x, (f' x).1 = f x
  deriv : ∃ df : X → X →L[K] Y,
      (∀ x, HasFDerivAt f (df x) x)
      ∧
      (∀ x, HasAdjoint K (df x) (f' x).2)

@[data_synth out f' in f]
structure HasRevFDerivUpdate (f : X → Y) (f' : X → Y×(Y→X→X)) where
  val : ∀ x, (f' x).1 = f x
  deriv : ∃ df : X → X →L[K] Y,
    (∀ x, HasFDerivAt f (df x) x)
    ∧
    ∃ df' : X → Y →L[K] X,
      (∀ x, HasAdjoint K (df x) (df' x))
      ∧
      (∀ x dy dx, (f' x).2 dy dx = dx + df' x dy)
variable {K}

variable (K) in
/-- The value and the pullback: `revFDeriv K f x = (f x, (fderiv K f x)†)`. -/
noncomputable
def revFDeriv (f : X → Y) (x : X) : Y×(Y→X) := (f x, adjoint K (fun dx => fderiv K f x dx))


----------------------------------------------------------------------------------------------------
-- API for constructing and deconstructing HasRevFDeriv(Update)  -----------------------------------
----------------------------------------------------------------------------------------------------

theorem hasRevFDeriv_from_hasRevFDeriv {f : X → Y}
    {f'} (deriv : HasRevFDeriv K f f')
    {f''} (simp : f'' = f') :
    HasRevFDeriv K f f'' := by rw[simp]; exact deriv

theorem hasRevFDerivUpdate_from_hasRevFDerivUpdate {f : X → Y}
    {f'} (deriv : HasRevFDerivUpdate K f f')
    {f''} (simp : f'' = f') :
    HasRevFDerivUpdate K f f'' := by rw[simp]; exact deriv

theorem revFDeriv_from_hasRevFDeriv {f : X → Y} {f'}
    (hf : HasRevFDeriv K f f') : revFDeriv K f = f' := by
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  funext x
  rw [revFDeriv, (hfd x).fderiv]
  exact Prod.ext (hfv x).symm (hfa x).adjoint

variable (K) in
/-- The value and the accumulating pullback: `revFDerivUpdate K f x = (f x, fun dy dx => dx +
(fderiv K f x)† dy)`, the function `HasRevFDerivUpdate` characterizes; `revFDerivUpdate_simproc`
rewrites it to the engine's program, whose pullback accumulates into `dx` in place (E17). -/
noncomputable
def revFDerivUpdate (f : X → Y) (x : X) : Y×(Y→X→X) :=
  (f x, fun dy dx => dx + adjoint K (fun dx => fderiv K f x dx) dy)

theorem revFDerivUpdate_from_hasRevFDerivUpdate {f : X → Y} {f'}
    (hf : HasRevFDerivUpdate K f f') : revFDerivUpdate K f = f' := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  funext x
  rw [revFDerivUpdate, (hfd x).fderiv]
  refine Prod.ext (hfv x).symm ?_
  funext dy dx
  rw [hfu x dy dx, show adjoint K (fun dx => df x dx) = df' x from (hfa x).adjoint]

set_option linter.unusedVariables false in
@[data_synth]
theorem HasRevFDeriv.toHasRevFDerivUpdate {f : X → Y} {f' : X → Y×(Y→X)}
    (h : HasRevFDeriv K f f') :
    HasRevFDerivUpdate K f
      (fun x =>
        let' (y,df') := f' x
        (y, fun dy dx => dx + df' dy)) := by
  obtain ⟨hfv, df, hfd, hfa⟩ := h
  exact ⟨hfv, df, hfd, fun x => (hfa x).clm, fun x => hfa x, fun x dy dx => rfl⟩

set_option linter.unusedVariables false in
@[data_synth]
theorem HasRevFDerivUpdate.toHasRevFDeriv {f : X → Y} {f' : X → Y×(Y→X→X)}
    (h : HasRevFDerivUpdate K f f') :
    HasRevFDeriv K f
      (fun x =>
        let' (y,df') := f' x
        (y, fun dy => df' dy 0)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := h
  refine ⟨hfv, df, hfd, fun x => HasAdjoint.congr_adj _ _ _ (hfa x) ?_⟩
  funext dy
  simp only [hfu, zero_add]


----------------------------------------------------------------------------------------------------
-- Decompositions: the hypothesis of the `proj_rule`s ---------------------------------------------
----------------------------------------------------------------------------------------------------

variable (K) in
/-- `X` decomposed as `X₁ × X₂` by the projections `p₁`, `p₂` and the pairing `q`, orthogonally:
the three laws of the pairing, the three maps continuous linear, and `fun a => q a 0` the adjoint
of `p₁`, so that the adjoint of `g ∘ p₁` is `dy ↦ q (g† dy) 0` (the pullback the `proj_rule`s
state; the laws alone do not give it: `p₁ x = x.1`, `p₂ x = x.2 - x.1`, `q a b = (a, a + b)` on
`ℝ × ℝ` satisfy them with `q dy 0 = (dy, dy) ≠ (dy, 0)`). The engine's instances are the
projection chains of a right-nested tuple and their reassembly (`Rev.liftCont`), built from
`Decomposition.fst`, `snd`, `consLive` and `consDead`. -/
structure Decomposition {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [AdjointSpace K X₂]
    (p₁ : X → X₁) (p₂ : X → X₂) (q : X₁ → X₂ → X) : Prop where
  mk_proj : ∀ x, q (p₁ x) (p₂ x) = x
  proj₁_mk : ∀ a b, p₁ (q a b) = a
  proj₂_mk : ∀ a b, p₂ (q a b) = b
  p₁_clm : IsContinuousLinearMap K p₁
  p₂_clm : IsContinuousLinearMap K p₂
  q_clm : IsContinuousLinearMap K (fun ab : X₁ × X₂ => q ab.1 ab.2)
  adj₁ : HasAdjoint K p₁ (fun a => q a 0)

namespace Decomposition

variable
  {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
  {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [AdjointSpace K X₂]

/-- `q` is additive: `q (a + a') (b + b') = q a b + q a' b'`. -/
theorem q_add {p₁ : X → X₁} {p₂ : X → X₂} {q : X₁ → X₂ → X} (h : Decomposition K p₁ p₂ q)
    (a a' : X₁) (b b' : X₂) : q (a + a') (b + b') = q a b + q a' b' :=
  h.q_clm.linear.map_add (a, b) (a', b')

/-- A pair, split into its components: the first live, the second dead. -/
theorem fst : Decomposition K (fun xy : X × Y => xy.1) (fun xy => xy.2) (fun a b => (a, b)) where
  mk_proj _ := rfl
  proj₁_mk _ _ := rfl
  proj₂_mk _ _ := rfl
  p₁_clm := by fun_prop
  p₂_clm := by fun_prop
  q_clm := by fun_prop
  adj₁ := HasAdjoint.fst hasAdjoint_id

/-- A pair, split into its components: the second live, the first dead. -/
theorem snd : Decomposition K (fun xy : X × Y => xy.2) (fun xy => xy.1) (fun a b => (b, a)) where
  mk_proj _ := rfl
  proj₁_mk _ _ := rfl
  proj₂_mk _ _ := rfl
  p₁_clm := by fun_prop
  p₂_clm := by fun_prop
  q_clm := by fun_prop
  adj₁ := HasAdjoint.snd hasAdjoint_id

/-- One more entry in front of a decomposed tuple, live: it joins the live part. -/
theorem consLive {p₁ : X → X₁} {p₂ : X → X₂} {q : X₁ → X₂ → X} (h : Decomposition K p₁ p₂ q) :
    Decomposition K (fun yx : Y × X => (yx.1, p₁ yx.2)) (fun yx => p₂ yx.2)
      (fun a b => (a.1, q a.2 b)) where
  mk_proj yx := Prod.ext rfl (h.mk_proj yx.2)
  proj₁_mk a b := Prod.ext rfl (h.proj₁_mk a.2 b)
  proj₂_mk a b := h.proj₂_mk a.2 b
  p₁_clm := by have := h.p₁_clm; fun_prop
  p₂_clm := by have := h.p₂_clm; fun_prop
  q_clm :=
    IsContinuousLinearMap.prod_mk_rule (fun ab : (Y × X₁) × X₂ => ab.1.1) (by fun_prop)
      (fun ab : (Y × X₁) × X₂ => q ab.1.2 ab.2)
      (IsContinuousLinearMap.comp_rule (fun ab : (Y × X₁) × X₂ => (ab.1.2, ab.2)) (by fun_prop)
        (fun ab : X₁ × X₂ => q ab.1 ab.2) h.q_clm)
  adj₁ := by
    refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.prodMk (HasAdjoint.fst hasAdjoint_id)
        (HasAdjoint.comp h.adj₁ (HasAdjoint.snd hasAdjoint_id))) ?_
    funext a
    exact Prod.ext (add_zero a.1) (zero_add (q a.2 0))

/-- One more entry in front of a decomposed tuple, dead: it joins the dead part. -/
theorem consDead {p₁ : X → X₁} {p₂ : X → X₂} {q : X₁ → X₂ → X} (h : Decomposition K p₁ p₂ q) :
    Decomposition K (fun yx : Y × X => p₁ yx.2) (fun yx => (yx.1, p₂ yx.2))
      (fun a b => (b.1, q a b.2)) where
  mk_proj yx := Prod.ext rfl (h.mk_proj yx.2)
  proj₁_mk a b := h.proj₁_mk a b.2
  proj₂_mk a b := Prod.ext rfl (h.proj₂_mk a b.2)
  p₁_clm := by have := h.p₁_clm; fun_prop
  p₂_clm := by have := h.p₂_clm; fun_prop
  q_clm :=
    IsContinuousLinearMap.prod_mk_rule (fun ab : X₁ × (Y × X₂) => ab.2.1) (by fun_prop)
      (fun ab : X₁ × (Y × X₂) => q ab.1 ab.2.2)
      (IsContinuousLinearMap.comp_rule (fun ab : X₁ × (Y × X₂) => (ab.1, ab.2.2)) (by fun_prop)
        (fun ab : X₁ × X₂ => q ab.1 ab.2) h.q_clm)
  adj₁ := by
    refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.comp h.adj₁ (HasAdjoint.snd hasAdjoint_id)) ?_
    funext a
    simp only [Prod.fst_zero, Prod.snd_zero]

end Decomposition

----------------------------------------------------------------------------------------------------
-- Lambda Theorems ---------------------------------------------------------------------------------
----------------------------------------------------------------------------------------------------

namespace HasRevFDeriv

@[data_synth]
theorem id_rule : HasRevFDeriv K (fun x : X => x) (fun x => (x,fun dy => dy)) :=
  ⟨fun _ => rfl, fun _ => ContinuousLinearMap.id K X, fun x => hasFDerivAt_id x,
    fun _ => hasAdjoint_id⟩

@[data_synth]
theorem const_rule (y : Y) : HasRevFDeriv K (fun _ : X => y) (fun _ => (y, fun _ => 0)) :=
  ⟨fun _ => rfl, fun _ => 0, fun x => hasFDerivAt_const y x, fun _ => hasAdjoint_zero⟩

@[data_synth]
theorem comp_rule (g : X → Y) (f : Y → Z) {g' f'}
    (hg : HasRevFDeriv K g g') (hf : HasRevFDeriv K f f') :
    HasRevFDeriv K
      (fun x => f (g x))
      (fun x =>
        let' (y,dg') := g' x
        let' (z,df') := f' y
        (z, fun dz =>
          let dy := df' dz
          let dx := dg' dy
          dx)) := by
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  refine ⟨fun x => ?_, fun x => (df (g x)).comp (dg x), fun x => (hfd (g x)).comp x (hgd x),
    fun x => ?_⟩
  · simp only [hgv, hfv]
  · have e : (fun dx => ((df (g x)).comp (dg x)) dx) = fun dx => df (g x) (dg x dx) := rfl
    refine HasAdjoint.congr_adj _ _ _ (e ▸ HasAdjoint.comp (hfa (g x)) (hga x)) ?_
    funext dz
    simp only [hgv]

@[data_synth]
theorem let_rule (g : X → Y) (f : Y → X → Z) {g' f'}
    (hg : HasRevFDerivUpdate K g g') (hf : HasRevFDeriv K (fun yx : Y×X => f yx.1 yx.2) f') :
    HasRevFDeriv K
      (fun x =>
        let y := g x
        f y x)
      (fun x =>
        let' (y,dg') := g' x
        let' (z,df') := f' (y,x)
        (z, fun dz =>
          let' (dy, dx) := df' dz
          let dx := dg' dy dx
          dx)) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  refine ⟨fun x => ?_,
    fun x => (df (g x, x)).comp ((dg x).prod (ContinuousLinearMap.id K X)), fun x => ?_,
    fun x => ?_⟩
  · simp only [hgv, hfv]
  · exact (hfd (g x, x)).comp (f := fun x => (g x, x)) x ((hgd x).prodMk (hasFDerivAt_id x))
  · have e : (fun dx => ((df (g x, x)).comp ((dg x).prod (ContinuousLinearMap.id K X))) dx) =
        fun dx => df (g x, x) (dg x dx, dx) := rfl
    refine HasAdjoint.congr_adj _ _ _
      (e ▸ HasAdjoint.comp (hfa (g x, x)) (HasAdjoint.prodMk (hga x) hasAdjoint_id)) ?_
    funext dz
    simp only [hgv, hgu, add_comm]

set_option linter.unusedVariables false in
/-- The eta-expanded `fun x i => f x i` is the shape the compiler recognizes. -/
@[data_synth]
theorem pi_rule {n : ℕ} (f : X → Fin n → Y) {f' : Fin n → X → Y×(Y→X→X)}
    (hf : ∀ i, HasRevFDerivUpdate K (f · i) (f' i)) :
    HasRevFDeriv K (fun x i => f x i)
      (fun x =>
        (fun i => f x i, fun dy =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dyi := dy i
            let dx := df' dyi dx
            dx) (0 : X))) := by
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  refine ⟨fun x => rfl, fun x => ContinuousLinearMap.pi fun i => df i x, fun x => ?_, fun x => ?_⟩
  · refine hasFDerivAt_pi'.2 fun i => ?_
    rw [ContinuousLinearMap.proj_pi]
    exact hdf i x
  · have h : HasAdjoint K (fun dx => ContinuousLinearMap.pi (fun i => df i x) dx)
        (fun dy => ∑ i, df' i x (dy i)) := by
      constructor
      intro dx dy
      rw [sum_inner', pi_inner_apply']
      exact Finset.sum_congr rfl fun i _ => (hda i x).adjoint_inner_left dx (dy i)
    refine HasAdjoint.congr_adj _ _ _ h ?_
    funext dy
    simp only [hdu, Fin.foldl_add_eq_add_sum, zero_add]

set_option linter.unusedVariables false in
@[data_synth]
theorem proj_rule
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [AdjointSpace K X₂]
    (f : X → Y) (g : X₁ → Y) (p₁ : X → X₁) (p₂ : X → X₂) (q : X₁ → X₂ → X) {g'}
    (hg : HasRevFDeriv K g g') (hf : f = fun x => g (p₁ x) := by rfl)
    (hp₁ : IsContinuousLinearMap K p₁ := by fun_prop) (hdec : Decomposition K p₁ p₂ q) :
    HasRevFDeriv K f
      (fun x =>
        let x₁ := p₁ x
        let' (y,dg') := g' x₁
        (y, fun dy =>
          let dx₁ := dg' dy
          let dx := q dx₁ 0
          dx)) := by
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  let P : X →L[K] X₁ := ⟨IsLinearMap.mk' p₁ hp₁.linear, hp₁.cont⟩
  subst hf
  exact ⟨fun x => hgv (p₁ x), fun x => (dg (p₁ x)).comp P,
    fun x => (hgd (p₁ x)).comp x P.hasFDerivAt,
    fun x => ⟨fun dx dy => (HasAdjoint.comp (hga (p₁ x)) hdec.adj₁).adjoint_inner_left dx dy⟩⟩

end HasRevFDeriv


namespace HasRevFDerivUpdate

@[data_synth]
theorem id_rule : HasRevFDerivUpdate K (fun x : X => x) (fun x => (x, fun dx dx' => dx' + dx)) :=
  ⟨fun _ => rfl, fun _ => ContinuousLinearMap.id K X, fun x => hasFDerivAt_id x,
    fun _ => ContinuousLinearMap.id K X, fun _ => hasAdjoint_id, fun _ _ _ => rfl⟩

@[data_synth]
theorem const_rule {y : Y} :
    HasRevFDerivUpdate K (fun _ : X => (y : Y)) (fun _ => (y, fun _ dx => dx)) :=
  ⟨fun _ => rfl, fun _ => 0, fun x => hasFDerivAt_const y x, fun _ => 0, fun _ => hasAdjoint_zero,
    fun _ _ dx => by simp⟩

@[data_synth]
theorem comp_rule (g : X → Y) (f : Y → Z) {g' f'}
    (hg : HasRevFDerivUpdate K g g') (hf : HasRevFDeriv K f f') :
    HasRevFDerivUpdate K
      (fun x => f (g x))
      (fun x =>
        let' (y,dg') := g' x
        let' (z,df') := f' y
        (z, fun dz dx =>
          let dy := df' dz
          let dx := dg' dy dx
          dx)) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  refine ⟨fun x => ?_, fun x => (df (g x)).comp (dg x), fun x => (hfd (g x)).comp x (hgd x),
    fun x => (dg' x).comp (hfa (g x)).clm, fun x => HasAdjoint.comp (hfa (g x)) (hga x),
    fun x dz dx => ?_⟩
  · simp only [hgv, hfv]
  · simp only [hgv, hgu, ContinuousLinearMap.comp_apply, HasAdjoint.clm_apply]

@[data_synth]
theorem let_rule (g : X → Y) (f : Y → X → Z) {g' f'}
    (hg : HasRevFDerivUpdate K g g') (hf : HasRevFDerivUpdate K (fun yx : Y×X => f yx.1 yx.2) f') :
    HasRevFDerivUpdate K
      (fun x =>
        let y := g x
        f y x)
      (fun x =>
        let' (y,dg') := g' x
        let' (z,df') := f' (y,x)
        (z, fun dz dx =>
          let' (dy,dx) := df' dz (0,dx)
          let dx := dg' dy dx
          dx)) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  refine ⟨fun x => ?_,
    fun x => (df (g x, x)).comp ((dg x).prod (ContinuousLinearMap.id K X)), fun x => ?_,
    fun x => (ContinuousLinearMap.snd K Y X).comp (df' (g x, x))
      + (dg' x).comp ((ContinuousLinearMap.fst K Y X).comp (df' (g x, x))),
    fun x => ?_, fun x dz dx => ?_⟩
  · simp only [hgv, hfv]
  · exact (hfd (g x, x)).comp (f := fun x => (g x, x)) x ((hgd x).prodMk (hasFDerivAt_id x))
  · have e : (fun dx => ((df (g x, x)).comp ((dg x).prod (ContinuousLinearMap.id K X))) dx) =
        fun dx => df (g x, x) (dg x dx, dx) := rfl
    refine HasAdjoint.congr_adj _ _ _
      (e ▸ HasAdjoint.comp (hfa (g x, x)) (HasAdjoint.prodMk (hga x) hasAdjoint_id)) ?_
    funext dz
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', add_comm]
  · simp only [hgv, hgu, hfu, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', Prod.snd_add, Prod.fst_add,
      zero_add, add_assoc]

/-- A `let` whose value depends on the variable, under a binder: the variable's cotangent is summed
before it is pulled back through the value, once (the body over the packed domain `X × Y`). -/
@[data_synth]
theorem letIn_rule (v : X → Y) {v'} (hv : HasRevFDerivUpdate K v v')
    (f : X → Y → Z) {f'} (hf : HasRevFDerivUpdate K (fun xy : X×Y => f xy.1 xy.2) f') :
    HasRevFDerivUpdate K
      (fun x => letIn (v x) (f x))
      (fun x =>
        let' (y,dv') := v' x
        let' (z,df') := f' (x,y)
        (z, fun dz dx =>
          let' (dx,dy) := df' dz (dx,0)
          let dx := dv' dy dx
          dx)) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hv
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  refine ⟨fun x => ?_,
    fun x => (df (x, v x)).comp ((ContinuousLinearMap.id K X).prod (dg x)), fun x => ?_,
    fun x => (ContinuousLinearMap.fst K X Y).comp (df' (x, v x))
      + (dg' x).comp ((ContinuousLinearMap.snd K X Y).comp (df' (x, v x))),
    fun x => ?_, fun x dz dx => ?_⟩
  · simp only [hgv, hfv, letIn]
  · exact (hfd (x, v x)).comp (f := fun x => (x, v x)) x ((hasFDerivAt_id x).prodMk (hgd x))
  · have e : (fun dx => ((df (x, v x)).comp ((ContinuousLinearMap.id K X).prod (dg x))) dx) =
        fun dx => df (x, v x) (dx, dg x dx) := rfl
    refine HasAdjoint.congr_adj _ _ _
      (e ▸ HasAdjoint.comp (hfa (x, v x)) (HasAdjoint.prodMk hasAdjoint_id (hga x))) ?_
    funext dz
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
  · simp only [hgv, hgu, hfu, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', Prod.snd_add, Prod.fst_add,
      zero_add, add_assoc]

/-- A `let` whose value does not depend on the variable, under a binder: the variable is a constant
of the body, for which the rules see no variable to differentiate, and it stays out of the
pullback's cotangents (the body under the binder `y`, as a sum's or a fold's parameter). -/
@[data_synth 1100]
theorem letIn_const_rule {α : Sort*} (v : α) (f : X → α → Z) {f' : α → X → Z×(Z→X→X)}
    (hf : ∀ y, HasRevFDerivUpdate K (fun x => f x y) (f' y)) :
    HasRevFDerivUpdate K (fun x => letIn v (fun y => f x y))
      (fun x =>
        let' (z,df') := f' v x
        (z, fun dz dx => df' dz dx)) :=
  hf v

set_option linter.unusedVariables false in
/-- The eta-expanded `fun x i => f x i` is the shape the compiler recognizes. -/
@[data_synth]
theorem pi_rule {n : ℕ} (f : X → Fin n → Y) {f' : Fin n → X → Y×(Y→X→X)}
    (hf : ∀ i, HasRevFDerivUpdate K (f · i) (f' i)) :
    HasRevFDerivUpdate K (fun x i => f x i)
      (fun x =>
        (fun i => f x i, fun dy dx =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dyi := dy i
            let dx := df' dyi dx
            dx) dx)) := by
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  have h : ∀ x, HasAdjoint K (ContinuousLinearMap.pi fun i => df i x)
      (fun dy => ∑ i, df' i x (dy i)) := by
    intro x
    constructor
    intro dx dy
    rw [sum_inner', pi_inner_apply']
    exact Finset.sum_congr rfl fun i _ => (hda i x).adjoint_inner_left dx (dy i)
  refine ⟨fun x => rfl, fun x => ContinuousLinearMap.pi fun i => df i x, fun x => ?_,
    fun x => (h x).clm, fun x => h x, fun x dy dx => ?_⟩
  · refine hasFDerivAt_pi'.2 fun i => ?_
    rw [ContinuousLinearMap.proj_pi]
    exact hdf i x
  · simp only [HasAdjoint.clm_apply, hdu, Fin.foldl_add_eq_add_sum]

set_option linter.unusedVariables false in
@[data_synth]
theorem proj_rule
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [AdjointSpace K X₂]
    (f : X → Y) (g : X₁ → Y) (p₁ : X → X₁) (p₂ : X → X₂) (q : X₁ → X₂ → X) {g'}
    (hg : HasRevFDerivUpdate K g g') (hf : f = fun x => g (p₁ x) := by rfl)
    (hp₁ : IsContinuousLinearMap K p₁ := by fun_prop) (hdec : Decomposition K p₁ p₂ q) :
    HasRevFDerivUpdate K f
      (fun x =>
        let x₁ := p₁ x
        let' (y,dg') := g' x₁
        (y, fun dy dx =>
          let dx₁ := p₁ dx
          let dx₂ := p₂ dx
          let dx₁ := dg' dy dx₁
          let dx := q dx₁ dx₂
          dx)) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  let P : X →L[K] X₁ := ⟨IsLinearMap.mk' p₁ hp₁.linear, hp₁.cont⟩
  subst hf
  have ha : ∀ x, HasAdjoint K ((dg (p₁ x)).comp P) (fun dy => q (dg' (p₁ x) dy) 0) :=
    fun x => ⟨fun dx dy => (HasAdjoint.comp (hga (p₁ x)) hdec.adj₁).adjoint_inner_left dx dy⟩
  refine ⟨fun x => hgv (p₁ x), fun x => (dg (p₁ x)).comp P,
    fun x => (hgd (p₁ x)).comp x P.hasFDerivAt, fun x => (ha x).clm, ha, fun x dy dx => ?_⟩
  show q ((g' (p₁ x)).2 dy (p₁ dx)) (p₂ dx) = dx + q (dg' (p₁ x) dy) 0
  rw [hgu, ← add_zero (p₂ dx), hdec.q_add, hdec.mk_proj]

end HasRevFDerivUpdate

end NumLeanAD
open NumLeanAD ComplexConjugate

macro "⟪" x:term ", " y:term "⟫[" K:term "]" : term => `(@Inner.inner $K _ _ $x $y)
open ComplexConjugate

set_option linter.unusedVariables false

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [AdjointSpace K Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [AdjointSpace K W]

/-- The adjoint of `dx ↦ dx * c` on `ℝ` (the derivative map of a real function) is `dy ↦ dy * c`. -/
theorem hasAdjoint_mul_right (c : ℝ) :
    HasAdjoint ℝ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c) (fun dy => dy * c) := by
  constructor
  intro dx dy
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  ring

@[data_synth]
theorem Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule (f : X → Y) (g : X → Z) {f' g'}
  (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') :
  HasRevFDeriv K
    (fun x => (f x, g x))
    (fun x =>
      let' (y, df') := f' x
      let' (z, dg') := g' x
      ((y,z), fun dyz =>
        let' (dy,dz) := dyz
        let dx := df' dy
        let dx := dg' dz dx
        dx)) := by
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_, fun x => (df x).prod (dg x), fun x => (hfd x).prodMk (hgd x), fun x => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.prodMk (hfa x) (hga x)) ?_
    funext dyz
    simp only [hgu]

@[data_synth]
theorem Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule (f : X → Y) (g : X → Z) {f' g'}
  (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
  HasRevFDerivUpdate K
    (fun x => (f x, g x))
    (fun x =>
      let' (y, df') := f' x
      let' (z, dg') := g' x
      ((y,z), fun dyz dx =>
        let' (dy,dz) := dyz
        let dx := df' dy dx
        let dx := dg' dz dx
        dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_, fun x => (df x).prod (dg x), fun x => (hfd x).prodMk (hgd x),
    fun x => (df' x).comp (ContinuousLinearMap.fst K Y Z) + (dg' x).comp (ContinuousLinearMap.snd K Y Z),
    fun x => ?_, fun x dyz dx => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.prodMk (hfa x) (hga x)) ?_
    funext dyz
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  · simp only [hfu, hgu, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_assoc]

@[data_synth]
theorem Prod.fst.arg_self.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun xy : X×Y => xy.1) (fun xy => (xy.1, fun dx => (dx,0))) :=
  ⟨fun _ => rfl, fun _ => ContinuousLinearMap.fst K X Y, fun _ => hasFDerivAt_fst,
    fun _ => HasAdjoint.fst hasAdjoint_id⟩

@[data_synth]
theorem Prod.fst.arg_self.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K
      (fun xy : X×Y => xy.1)
      (fun xy => (xy.1, fun dx dxy => let' (dx',dy') := dxy; (dx'+dx,dy'))) :=
  ⟨fun _ => rfl, fun _ => ContinuousLinearMap.fst K X Y, fun _ => hasFDerivAt_fst,
    fun _ => ContinuousLinearMap.inl K X Y, fun _ => HasAdjoint.fst hasAdjoint_id,
    fun _ dx dxy => Prod.ext rfl (add_zero dxy.2).symm⟩

@[data_synth]
theorem Prod.snd.arg_self.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun xy : X×Y => xy.2) (fun xy => (xy.2, fun dy => (0,dy))) :=
  ⟨fun _ => rfl, fun _ => ContinuousLinearMap.snd K X Y, fun _ => hasFDerivAt_snd,
    fun _ => HasAdjoint.snd hasAdjoint_id⟩

@[data_synth]
theorem Prod.snd.arg_self.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K
      (fun xy : X×Y => xy.2)
      (fun xy => (xy.2, fun dy dxy => let' (dx',dy') := dxy; (dx',dy'+dy))) :=
  ⟨fun _ => rfl, fun _ => ContinuousLinearMap.snd K X Y, fun _ => hasFDerivAt_snd,
    fun _ => ContinuousLinearMap.inr K X Y, fun _ => HasAdjoint.snd hasAdjoint_id,
    fun _ dy dxy => Prod.ext (add_zero dxy.1).symm rfl⟩

/-- `g` on the first component of a pair: the update lands on that component, the other passes
through. The engine applies a `simple` rule whose argument is a projection chain of its variable
at the component and wraps it along the chain with these two lemmas (`Fwd.restrictPieces`), so
that a read of one entry of a tensor in a pair writes one entry of its cotangent. -/
theorem NumLeanAD.HasRevFDerivUpdate.restrict_fst (g : X → Z) {g'}
    (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K
      (fun xy : X×Y => g xy.1)
      (fun xy =>
        let' (z, dg) := g' xy.1
        (z, fun dz dxy => (dg dz dxy.1, dxy.2))) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun xy => hgv xy.1, fun xy => (dg xy.1).comp (ContinuousLinearMap.fst K X Y),
    fun xy => (hgd xy.1).comp xy hasFDerivAt_fst,
    fun xy => (ContinuousLinearMap.inl K X Y).comp (dg' xy.1),
    fun xy => HasAdjoint.comp (hga xy.1) (HasAdjoint.fst hasAdjoint_id), fun xy dz dxy => ?_⟩
  exact Prod.ext (hgu xy.1 dz dxy.1) (add_zero dxy.2).symm

/-- `g` on the second component of a pair (`restrict_fst`). -/
theorem NumLeanAD.HasRevFDerivUpdate.restrict_snd (g : Y → Z) {g'}
    (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K
      (fun xy : X×Y => g xy.2)
      (fun xy =>
        let' (z, dg) := g' xy.2
        (z, fun dz dxy => (dxy.1, dg dz dxy.2))) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun xy => hgv xy.2, fun xy => (dg xy.2).comp (ContinuousLinearMap.snd K X Y),
    fun xy => (hgd xy.2).comp xy hasFDerivAt_snd,
    fun xy => (ContinuousLinearMap.inr K X Y).comp (dg' xy.2),
    fun xy => HasAdjoint.comp (hga xy.2) (HasAdjoint.snd hasAdjoint_id), fun xy dz dxy => ?_⟩
  exact Prod.ext (add_zero dxy.1).symm (hgu xy.2 dz dxy.2)

@[data_synth]
theorem HAdd.hAdd.arg_a0a1.HasRevFDeriv_rule
    (f g : X → Y) (f' g')
    (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDeriv K (fun x => f x + g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y + z, fun dy =>
                  let dx := df dy
                  let dx := dg dy dx
                  dx)) := by
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_, fun x => df x + dg x, fun x => (hfd x).add (hgd x), fun x => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.add (hfa x) (hga x)) ?_
    funext dy
    simp only [hgu]

@[data_synth]
theorem HAdd.hAdd.arg_a0a1.HasRevFDerivUpdate_rule
    (f g : X → Y) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => f x + g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y + z, fun dy dx =>
                  let dx := df dy dx
                  let dx := dg dy dx
                  dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_, fun x => df x + dg x, fun x => (hfd x).add (hgd x), fun x => df' x + dg' x,
    fun x => HasAdjoint.add (hfa x) (hga x), fun x dy dx => ?_⟩
  · simp only [hfv, hgv]
  · simp only [hfu, hgu, add_apply, add_assoc]

@[data_synth]
theorem HSub.hSub.arg_a0a1.HasRevFDeriv_rule
    (f g : X → Y) (f' g')
    (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDeriv K (fun x => f x - g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y - z, fun dy =>
                  let dx := df dy
                  let dx := dg (-dy) dx
                  dx)) := by
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_, fun x => df x - dg x, fun x => (hfd x).sub (hgd x), fun x => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.sub (hfa x) (hga x)) ?_
    funext dy
    simp only [hgu, map_neg, sub_eq_add_neg]

@[data_synth]
theorem HSub.hSub.arg_a0a1.HasRevFDerivUpdate_rule
    (f g : X → Y) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => f x - g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y - z, fun dy dx =>
                  let dx := df dy dx
                  let dx := dg (-dy) dx
                  dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_, fun x => df x - dg x, fun x => (hfd x).sub (hgd x), fun x => df' x - dg' x,
    fun x => HasAdjoint.sub (hfa x) (hga x), fun x dy dx => ?_⟩
  · simp only [hfv, hgv]
  · simp only [hfu, hgu, add_apply, neg_apply, map_neg,
      sub_eq_add_neg, add_assoc]

@[data_synth]
theorem Neg.neg.arg_a0.HasRevFDeriv_rule
    (f : X → Y) (f')
    (hf : HasRevFDeriv K f f') :
    HasRevFDeriv K (fun x => -f x)
      (fun x =>
        let' (y,df) := f' x
        (-y, fun dy =>
          let dx := df (-dy)
          dx)) := by
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  refine ⟨fun x => ?_, fun x => -df x, fun x => (hfd x).neg, fun x => ?_⟩
  · simp only [hfv]
  · refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.neg (hfa x)) ?_
    funext dy
    simp only [(hfa x).map_neg]

@[data_synth]
theorem Neg.neg.arg_a0.HasRevFDerivUpdate_rule
    (f : X → Y) (f')
    (hf : HasRevFDerivUpdate K f f') :
    HasRevFDerivUpdate K (fun x => -f x)
      (fun x =>
        let' (y,df) := f' x
        (-y, fun dy dx =>
          let dx := df (-dy) dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  refine ⟨fun x => ?_, fun x => -df x, fun x => (hfd x).neg, fun x => -df' x,
    fun x => HasAdjoint.neg (hfa x), fun x dy dx => ?_⟩
  · simp only [hfv]
  · simp only [hfu, neg_apply, map_neg]

@[data_synth]
theorem Neg.neg.arg_a0.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun x : X => -x)
      (fun x =>
        let x := -x
        (x, fun dy => let dy := -dy; dy)) :=
  ⟨fun _ => rfl, fun _ => -ContinuousLinearMap.id K X, fun x => (hasFDerivAt_id x).neg,
    fun _ => HasAdjoint.neg hasAdjoint_id⟩

@[data_synth]
theorem Neg.neg.arg_a0.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K (fun x : X => -x)
      (fun x =>
        let x := -x
        (x, fun dy dx => let dx := dx - dy; dx)) :=
  ⟨fun _ => rfl, fun _ => -ContinuousLinearMap.id K X, fun x => (hasFDerivAt_id x).neg,
    fun _ => -ContinuousLinearMap.id K X, fun _ => HasAdjoint.neg hasAdjoint_id,
    fun _ dy dx => sub_eq_add_neg dx dy⟩

@[data_synth]
theorem HSMul.hSMul.arg_a0a1.HasRevFDeriv_rule
    (f : X → K) (g : X → Y) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDeriv K g g') :
    HasRevFDeriv K (fun x => f x • g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y • z, fun dy : Y =>
          let ds := ⟪z, dy⟫[K]
          let dx := dg (conj y•dy)
          let dx := df ds dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  refine ⟨fun x => ?_, fun x => f x • dg x + (df x).smulRight (g x), fun x => (hfd x).smul (hgd x),
    fun x => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.add (HasAdjoint.smul_left (f x) (hga x)) (HasAdjoint.smul_right (g x) (hfa x))) ?_
    funext dy
    simp only [hfv, hgv, hfu, (hga x).map_smul, inner_conj_symm']

@[data_synth]
theorem HSMul.hSMul.arg_a0a1.HasRevFDerivUpdate_rule
    (f : X → K) (g : X → Y) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => f x • g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y • z, fun dy dx =>
          let ds := ⟪z, dy⟫[K]
          let dx := dg (conj y•dy) dx
          let dx := df ds dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have h : ∀ x, HasAdjoint K (f x • dg x + (df x).smulRight (g x))
      (fun dy => conj (f x) • dg' x dy + df' x (conj ⟪dy, g x⟫[K])) := fun x =>
    HasAdjoint.add (HasAdjoint.smul_left (f x) (hga x)) (HasAdjoint.smul_right (g x) (hfa x))
  refine ⟨fun x => ?_, fun x => f x • dg x + (df x).smulRight (g x), fun x => (hfd x).smul (hgd x),
    fun x => (h x).clm, fun x => h x, fun x dy dx => ?_⟩
  · simp only [hfv, hgv]
  · simp only [hfv, hgv, hfu, hgu, HasAdjoint.clm_apply, map_smul, inner_conj_symm', add_assoc]

@[data_synth]
theorem HMul.hMul.arg_a0a1.HasRevFDeriv_rule
    (f g : X → K) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDeriv K g g') :
    HasRevFDeriv K (fun x => f x * g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y * z, fun dy =>
          let dy₁ := (conj y) • dy
          let dy₂ := (conj z) • dy
          let dx := dg dy₁
          let dx := df dy₂ dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  refine ⟨fun x => ?_, fun x => f x • dg x + g x • df x, fun x => (hfd x).mul (hgd x),
    fun x => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.add (HasAdjoint.smul_left (f x) (hga x)) (HasAdjoint.smul_left (g x) (hfa x))) ?_
    funext dy
    simp only [hfv, hgv, hfu, (hga x).map_smul, map_smul]

@[data_synth]
theorem HMul.hMul.arg_a0a1.HasRevFDerivUpdate_rule
    (f g : X → K) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => f x * g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y * z, fun dy dx =>
          let dy₁ := (conj y) • dy
          let dy₂ := (conj z) • dy
          let dx := dg dy₁ dx
          let dx := df dy₂ dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have h : ∀ x, HasAdjoint K (f x • dg x + g x • df x)
      (fun dy => conj (f x) • dg' x dy + conj (g x) • df' x dy) := fun x =>
    HasAdjoint.add (HasAdjoint.smul_left (f x) (hga x)) (HasAdjoint.smul_left (g x) (hfa x))
  refine ⟨fun x => ?_, fun x => f x • dg x + g x • df x, fun x => (hfd x).mul (hgd x),
    fun x => (h x).clm, fun x => h x, fun x dy dx => ?_⟩
  · simp only [hfv, hgv]
  · simp only [hfv, hgv, hfu, hgu, HasAdjoint.clm_apply, map_smul, add_assoc]

@[data_synth]
theorem HDiv.hDiv.arg_a0a1.HasRevFDeriv_rule
    (f g : X → K) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDeriv K g g') (hg' : ∀ x, g x ≠ 0) :
    HasRevFDeriv K (fun x => f x / g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y / z, fun dy =>
          let s := ((conj z)^2)⁻¹
          let dy₁ := -s * (conj y) • dy
          let dy₂ := s * (conj z) • dy
          let dx := dg dy₁
          let dx := df dy₂ dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  have e : (fun x => f x / g x) = f * fun x => (g x)⁻¹ := funext fun x => div_eq_mul_inv _ _
  refine ⟨fun x => ?_,
    fun x => f x • ((ContinuousLinearMap.smulRight (1 : K →L[K] K) (-(g x ^ 2)⁻¹)).comp (dg x))
      + (g x)⁻¹ • df x,
    fun x => ?_, fun x => ?_⟩
  · simp only [hfv, hgv]
  · rw [e]
    exact (hfd x).mul ((hasFDerivAt_inv (hg' x)).comp x (hgd x))
  · have hz : conj (g x) ≠ 0 := (map_ne_zero _).mpr (hg' x)
    refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.add (HasAdjoint.smul_left (f x) (HasAdjoint.smul_right (-(g x ^ 2)⁻¹) (hga x)))
        (HasAdjoint.smul_left (g x)⁻¹ (hfa x))) ?_
    funext dy
    simp only [hfv, hgv, hfu, ← (hga x).map_smul, ← map_smul (df' x), smul_eq_mul,
      RCLike.inner_apply, map_mul, map_neg, map_inv₀, map_pow, RCLike.conj_conj]
    congr 1
    · field_simp
    · congr 1
      field_simp

@[data_synth]
theorem HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule
    (f g : X → K) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') (hg' : ∀ x, g x ≠ 0) :
    HasRevFDerivUpdate K (fun x => f x / g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y / z, fun dy dx =>
          let s := ((conj z)^2)⁻¹
          let dy₁ := -s * (conj y) • dy
          let dy₂ := s * (conj z) • dy
          let dx := dg dy₁ dx
          let dx := df dy₂ dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have e : (fun x => f x / g x) = f * fun x => (g x)⁻¹ := funext fun x => div_eq_mul_inv _ _
  have h : ∀ x, HasAdjoint K
      (f x • ((ContinuousLinearMap.smulRight (1 : K →L[K] K) (-(g x ^ 2)⁻¹)).comp (dg x))
        + (g x)⁻¹ • df x)
      (fun dy => conj (f x) • dg' x (conj ⟪dy, -(g x ^ 2)⁻¹⟫[K]) + conj (g x)⁻¹ • df' x dy) :=
    fun x => HasAdjoint.add
      (HasAdjoint.smul_left (f x) (HasAdjoint.smul_right (-(g x ^ 2)⁻¹) (hga x)))
      (HasAdjoint.smul_left (g x)⁻¹ (hfa x))
  refine ⟨fun x => ?_,
    fun x => f x • ((ContinuousLinearMap.smulRight (1 : K →L[K] K) (-(g x ^ 2)⁻¹)).comp (dg x))
      + (g x)⁻¹ • df x,
    fun x => ?_, fun x => (h x).clm, fun x => h x, fun x dy dx => ?_⟩
  · simp only [hfv, hgv]
  · rw [e]
    exact (hfd x).mul ((hasFDerivAt_inv (hg' x)).comp x (hgd x))
  · have hz : conj (g x) ≠ 0 := (map_ne_zero _).mpr (hg' x)
    simp only [hfv, hgv, hfu, hgu, HasAdjoint.clm_apply, ← map_smul (dg' x), ← map_smul (df' x),
      smul_eq_mul, RCLike.inner_apply, map_mul, map_neg, map_inv₀, map_pow, RCLike.conj_conj,
      add_assoc]
    congr 2
    · congr 1
      field_simp
    · congr 1
      field_simp

@[data_synth]
theorem Real.exp.arg_x.HasRevFDeriv_simple_rule :
    HasRevFDeriv ℝ (fun x : ℝ => Real.exp x)
      (fun x => let y := Real.exp x; (y, fun dy => dy * y)) :=
  ⟨fun _ => rfl, fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x),
    fun x => (Real.hasDerivAt_exp x).hasFDerivAt, fun x => hasAdjoint_mul_right (Real.exp x)⟩

@[data_synth]
theorem Real.exp.arg_x.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate ℝ (fun x : ℝ => Real.exp x)
      (fun x => let y := Real.exp x; (y, fun dy dx => dx + dy * y)) :=
  ⟨fun _ => rfl, fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x),
    fun x => (Real.hasDerivAt_exp x).hasFDerivAt,
    fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x),
    fun x => hasAdjoint_mul_right (Real.exp x), fun _ _ _ => rfl⟩

@[data_synth]
theorem Real.sin.arg_x.HasRevFDeriv_simple_rule :
    HasRevFDeriv ℝ (fun x : ℝ => Real.sin x)
      (fun x => (Real.sin x, fun dy => dy * Real.cos x)) :=
  ⟨fun _ => rfl, fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.cos x),
    fun x => (Real.hasDerivAt_sin x).hasFDerivAt, fun x => hasAdjoint_mul_right (Real.cos x)⟩

@[data_synth]
theorem Real.sin.arg_x.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate ℝ (fun x : ℝ => Real.sin x)
      (fun x => (Real.sin x, fun dy dx => dx + dy * Real.cos x)) :=
  ⟨fun _ => rfl, fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.cos x),
    fun x => (Real.hasDerivAt_sin x).hasFDerivAt,
    fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.cos x),
    fun x => hasAdjoint_mul_right (Real.cos x), fun _ _ _ => rfl⟩

@[data_synth]
theorem Real.cos.arg_x.HasRevFDeriv_simple_rule :
    HasRevFDeriv ℝ (fun x : ℝ => Real.cos x)
      (fun x => (Real.cos x, fun dy => -(dy * Real.sin x))) := by
  refine ⟨fun _ => rfl, fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Real.sin x),
    fun x => (Real.hasDerivAt_cos x).hasFDerivAt, fun x => ?_⟩
  refine HasAdjoint.congr_adj _ _ _ (hasAdjoint_mul_right (-Real.sin x)) ?_
  funext dy
  simp only [mul_neg]

@[data_synth]
theorem Real.cos.arg_x.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate ℝ (fun x : ℝ => Real.cos x)
      (fun x => (Real.cos x, fun dy dx => dx - dy * Real.sin x)) :=
  ⟨fun _ => rfl, fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Real.sin x),
    fun x => (Real.hasDerivAt_cos x).hasFDerivAt,
    fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Real.sin x),
    fun x => hasAdjoint_mul_right (-Real.sin x),
    fun _ dy dx => by simp only [ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul, mul_neg, sub_eq_add_neg]⟩

set_option linter.unusedVariables false in
@[data_synth]
theorem Finset.sum.arg_f.HasRevFDeriv_rule {n : ℕ}
    (f : X → Fin n → Y) {f' : Fin n → X → Y×(Y→X→X)}
    (hf : ∀ i, HasRevFDerivUpdate K (f · i) (f' i)) :
    HasRevFDeriv K (fun x => ∑ i, f x i)
      (fun x =>
        (∑ i, f x i, fun dy =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dx := df' dy dx
            dx) (0 : X))) := by
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  have e : (fun x => ∑ i, f x i) = ∑ i, (f · i) := by
    funext x
    simp only [Finset.sum_apply]
  refine ⟨fun x => rfl, fun x => ∑ i, df i x, fun x => ?_, fun x => ?_⟩
  · rw [e]
    exact HasFDerivAt.sum fun i _ => hdf i x
  · have h := HasAdjoint.sum (f := fun i dx => df i x dx) (f' := fun i dy => df' i x dy)
      fun i => hda i x
    have e2 : (fun dx => (∑ i, df i x) dx) = fun dx => ∑ i, df i x dx := by
      funext dx
      simp only [_root_.sum_apply]
    refine HasAdjoint.congr_adj _ _ _ (e2 ▸ h) ?_
    funext dy
    simp only [hdu, Fin.foldl_add_eq_add_sum, zero_add]

set_option linter.unusedVariables false in
@[data_synth]
theorem Finset.sum.arg_f.HasRevFDerivUpdate_rule {n : ℕ}
    (f : X → Fin n → Y) {f' : Fin n → X → Y×(Y→X→X)}
    (hf : ∀ i, HasRevFDerivUpdate K (f · i) (f' i)) :
    HasRevFDerivUpdate K (fun x => ∑ i, f x i)
      (fun x =>
        (∑ i, f x i, fun dy dx =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dx := df' dy dx
            dx) dx)) := by
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  have e : (fun x => ∑ i, f x i) = ∑ i, (f · i) := by
    funext x
    simp only [Finset.sum_apply]
  have h : ∀ x, HasAdjoint K (fun dx => (∑ i, df i x) dx) (fun dy => ∑ i, df' i x dy) := by
    intro x
    have h := HasAdjoint.sum (f := fun i dx => df i x dx) (f' := fun i dy => df' i x dy)
      fun i => hda i x
    have e2 : (fun dx => (∑ i, df i x) dx) = fun dx => ∑ i, df i x dx := by
      funext dx
      simp only [_root_.sum_apply]
    exact e2 ▸ h
  refine ⟨fun x => rfl, fun x => ∑ i, df i x, fun x => ?_, fun x => (h x).clm, fun x => h x,
    fun x dy dx => ?_⟩
  · rw [e]
    exact HasFDerivAt.sum fun i _ => hdf i x
  · simp only [HasAdjoint.clm_apply, hdu, Fin.foldl_add_eq_add_sum]

set_option linter.unusedVariables false in
/-- The reverse update rule of `Fin.foldl` with an arbitrary initial closure `c` and final map
`fin` (the pullback of `init` is `fin ∘ c`): the generalization the induction on `n` needs, since
`Fin.foldl (n+1) f a = Fin.foldl n (f · ·.succ) (f a 0)` by definition, on the values and on the
witness alike, and the step `0` moves into the closure. -/
private theorem Fin.foldl.hasRevFDerivUpdate_aux {n : ℕ}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [AdjointSpace K A]
    (init : X → A) (a₀ : X → A) (c : X → A → X → A × X) (fin : X → A → X → X)
    (hinit : HasRevFDerivUpdate K init
      (fun x => (a₀ x, fun da dx => let' (da, dx) := c x da dx; fin x da dx)))
    (f : X → A → Fin n → A) {f' : Fin n → X×A → A×(A→X×A→X×A)}
    (hf : ∀ i, HasRevFDerivUpdate K (fun xa : X×A => f xa.1 xa.2 i) (f' i)) :
    HasRevFDerivUpdate K
      (fun x => Fin.foldl n (f x) (init x))
      (fun x =>
        let' (a, df) := Fin.foldl n
          (fun (adf : A × (A → X → A×X)) (i : Fin n) =>
            let' (a, df) := adf
            let' (b, dfᵢ) := f' i (x, a)
            (b, fun da dx =>
              let' (dx, da) := dfᵢ da (dx, 0)
              let' (da, dx) := df da dx
              (da, dx)))
          (a₀ x, c x)
        (a, fun da dx =>
          let' (da, dx) := df da dx
          fin x da dx)) := by
  induction n generalizing init a₀ c fin with
  | zero => exact hinit
  | succ n ih =>
    refine ih (fun x => f x (init x) 0) (fun x => (f' 0 (x, a₀ x)).1)
      (fun x da dx =>
        let' (dx, da) := (f' 0 (x, a₀ x)).2 da (dx, 0)
        let' (da, dx) := c x da dx
        (da, dx)) fin ?_ (fun x a i => f x a i.succ) (fun i => hf i.succ)
    obtain ⟨hiv, di, hid, di', hia, hiu⟩ := hinit
    obtain ⟨h0v, d0, h0d, d0', h0a, h0u⟩ := hf 0
    have hiv' : ∀ x, a₀ x = init x := hiv
    have hiu' : ∀ x da dx, fin x (c x da dx).1 (c x da dx).2 = dx + di' x da := hiu
    refine ⟨fun x => ?_,
      fun x => (d0 (x, init x)).comp ((ContinuousLinearMap.id K X).prod (di x)), fun x => ?_,
      fun x => (ContinuousLinearMap.fst K X A).comp (d0' (x, init x))
        + (di' x).comp ((ContinuousLinearMap.snd K X A).comp (d0' (x, init x))),
      fun x => ?_, fun x da dx => ?_⟩
    · simp only [h0v, hiv']
    · exact (h0d (x, init x)).comp (f := fun x => (x, init x)) x
        ((hasFDerivAt_id x).prodMk (hid x))
    · have e : (fun dx => ((d0 (x, init x)).comp ((ContinuousLinearMap.id K X).prod (di x))) dx) =
          fun dx => d0 (x, init x) (dx, di x dx) := rfl
      refine HasAdjoint.congr_adj _ _ _
        (e ▸ HasAdjoint.comp (h0a (x, init x)) (HasAdjoint.prodMk hasAdjoint_id (hia x))) ?_
      funext da
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
    · simp only [hiv', h0u, hiu', add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_add, Prod.snd_add,
        zero_add, add_assoc]

set_option linter.unusedVariables false in
@[data_synth]
theorem Fin.foldl.arg_initf.HasRevFDerivUpdate_rule {n : ℕ}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [AdjointSpace K A]
    (init : X → A) {init'} (hinit : HasRevFDerivUpdate K init init')
    (f : X → A → Fin n → A) {f' : Fin n → X×A → A×(A→X×A→X×A)}
    (hf : ∀ i, HasRevFDerivUpdate K (fun xa : X×A => f xa.1 xa.2 i) (f' i)) :
    HasRevFDerivUpdate K
      (fun x => Fin.foldl n (f x) (init x))
      (fun x =>
        let' (a₀, dinit) := init' x
        let' (a, df) := Fin.foldl n
          (fun (adf : A × (A → X → A×X)) (i : Fin n) =>
            let' (a, df) := adf
            let' (b, dfᵢ) := f' i (x, a)
            (b, fun da dx =>
              let' (dx, da) := dfᵢ da (dx, 0)
              let' (da, dx) := df da dx
              (da, dx)))
          (a₀, fun da dx => (da, dx))
        (a, fun da dx =>
          let' (da, dx) := df da dx
          let dx := dinit da dx
          dx)) :=
  Fin.foldl.hasRevFDerivUpdate_aux init (fun x => (init' x).1) (fun _ da dx => (da, dx))
    (fun x => (init' x).2) hinit f hf

set_option linter.unusedVariables false in
@[data_synth]
theorem Fin.foldl.arg_initf.HasRevFDeriv_rule {n : ℕ}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [AdjointSpace K A]
    (init : X → A) {init'} (hinit : HasRevFDerivUpdate K init init')
    (f : X → A → Fin n → A) {f' : Fin n → X×A → A×(A→X×A→X×A)}
    (hf : ∀ i, HasRevFDerivUpdate K (fun xa : X×A => f xa.1 xa.2 i) (f' i)) :
    HasRevFDeriv K
      (fun x => Fin.foldl n (f x) (init x))
      (fun x =>
        let' (a₀, dinit) := init' x
        let' (a, df) := Fin.foldl n
          (fun (adf : A × (A → X → A×X)) (i : Fin n) =>
            let' (a, df) := adf
            let' (b, dfᵢ) := f' i (x, a)
            (b, fun da dx =>
              let' (dx, da) := dfᵢ da (dx, 0)
              let' (da, dx) := df da dx
              (da, dx)))
          (a₀, fun da dx => (da, dx))
        (a, fun da =>
          let' (da, dx) := df da 0
          let dx := dinit da dx
          dx)) :=
  (Fin.foldl.arg_initf.HasRevFDerivUpdate_rule init hinit f hf).toHasRevFDeriv
