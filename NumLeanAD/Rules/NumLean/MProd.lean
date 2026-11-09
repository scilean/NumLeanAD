module

public import NumLeanAD.Rules.NumLean.ForAllIn
public meta import Lean
public meta import NumLeanAD.Rules.NumLean.SimpAttr
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# `MProd` in the analytic hierarchy, and its derivative rules

A `for_all_fast` loop with several mutable variables packs them in `MProd β₁ (MProd β₂ …)`
(`NumLean/Meta/ForAll/Notation.lean`), and over a native range such a state runs NumLean's arity
loops (`instForAllIn'RcoNativeMProd{2..6}`, the components unboxed). For the engine to
differentiate such a loop, `MProd α β` needs the instances of a state (`NormedAddCommGroup`,
`NormedSpace K`, `AdjointSpace K`) and the rules of its constructor and projections.

`MProd α β` is `α × β` up to the name: `toProd`/`ofProd` are inverse, and every instance here is
the componentwise one, the operations `Zero`, `Add`, `Neg`, `Sub`, `SMul` stated first (so that
`assuming` finds them at `Float64` by unfolding instances), the group and module through
`Function.Injective.addCommGroup`/`module` along `toProd`, the norm `‖p‖ = ‖toProd p‖`
(`NormedAddCommGroup.induced`, `NormedSpace.induced`), the adjoint space the `Prod` one through
`toProd` (`toProd` is then a linear isometry equivalence, `toProdₗᵢ`, with `HasAdjoint K toProd
ofProd` by `rfl`). The rules `MProd.mk.arg_a0a1.*_comp_rule` and `MProd.fst/snd.arg_self.*_rule`
mirror the `Prod` rules of `NumLeanAD/AD/HasFwdFDeriv.lean` and `HasRevFDeriv.lean`, through the
`Prod` adjoint lemmas composed with `toProd`/`ofProd`. `forAllIn'_mprod2_eq_forAllInAcc`
(`@[for_all_simp]`) brings a two-variable loop to `forAllInAcc` (the base loop on the packed
state, NumLean's `forAllInRcoNativeMProd2Loop_eq_foldRcoNativeLoop`), where the
`forAllInAcc.arg_initf.*_rule`s apply; the derivative program then runs the base loop on the
`MProd` state (the tape's state is a pair with a closure in any case).

Before differentiating, `for_all_simp` also states such a loop on the `Prod` state
(`forAllInAcc_mprod`, E36): the engine's tuples, projection chains and zero projections are `Prod`'s,
so a tensor among the variables is read and pulled back in place, one entry per step. The `MProd`
rules stay for a state that reaches the engine as an `MProd` (a `conv` without `for_all_simp`).
-/

@[expose] public section

namespace NumLeanAD

universe u v

namespace MProd

variable {α β : Type u}

/-- `MProd α β` as `α × β`. -/
@[inline] def toProd (p : MProd α β) : α × β := (p.1, p.2)

/-- `α × β` as `MProd α β`. -/
@[inline] def ofProd (p : α × β) : MProd α β := ⟨p.1, p.2⟩

theorem toProd_injective : Function.Injective (toProd (α := α) (β := β)) := by
  intro p q h
  cases p
  cases q
  simpa [toProd] using h

/-! ### The componentwise operations -/

instance [Zero α] [Zero β] : Zero (MProd α β) := ⟨⟨0, 0⟩⟩
instance [Add α] [Add β] : Add (MProd α β) := ⟨fun p q => ⟨p.1 + q.1, p.2 + q.2⟩⟩
instance [Neg α] [Neg β] : Neg (MProd α β) := ⟨fun p => ⟨-p.1, -p.2⟩⟩
instance [Sub α] [Sub β] : Sub (MProd α β) := ⟨fun p q => ⟨p.1 - q.1, p.2 - q.2⟩⟩
instance {K : Type*} [SMul K α] [SMul K β] : SMul K (MProd α β) :=
  ⟨fun c p => ⟨c • p.1, c • p.2⟩⟩

instance [AddCommGroup α] [AddCommGroup β] : AddCommGroup (MProd α β) :=
  toProd_injective.addCommGroup toProd rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- `toProd` as an additive homomorphism. -/
def toProdAddHom [AddCommGroup α] [AddCommGroup β] : MProd α β →+ α × β where
  toFun := toProd
  map_zero' := rfl
  map_add' _ _ := rfl

instance {K : Type*} [Semiring K] [AddCommGroup α] [AddCommGroup β] [Module K α] [Module K β] :
    Module K (MProd α β) :=
  Function.Injective.module K toProdAddHom toProd_injective (fun _ _ => rfl)

/-- `toProd` as a linear map. -/
def toProdLinear (K : Type*) [Semiring K] [AddCommGroup α] [AddCommGroup β] [Module K α]
    [Module K β] : MProd α β →ₗ[K] α × β where
  toFun := toProd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### The norm and the adjoint space -/

noncomputable instance [NormedAddCommGroup α] [NormedAddCommGroup β] :
    NormedAddCommGroup (MProd α β) :=
  NormedAddCommGroup.induced (MProd α β) (α × β) toProdAddHom toProd_injective

noncomputable instance {K : Type*} [NormedField K] [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedSpace K α] [NormedSpace K β] : NormedSpace K (MProd α β) :=
  NormedSpace.induced K (MProd α β) (α × β) (toProdLinear K)

section Normed

variable (K : Type*) [NormedField K] [NormedAddCommGroup α] [NormedAddCommGroup β]
  [NormedSpace K α] [NormedSpace K β]

/-- `toProd` as a linear isometry equivalence. -/
def toProdₗᵢ : MProd α β ≃ₗᵢ[K] α × β where
  toLinearEquiv :=
    { toProdLinear K with
      invFun := ofProd
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  norm_map' _ := rfl

variable (α β) in
/-- `toProd` as a continuous linear equivalence. -/
noncomputable def toProdCLE : MProd α β ≃L[K] α × β := (toProdₗᵢ K).toContinuousLinearEquiv

variable (α β) in
/-- `ofProd` as a continuous linear equivalence. -/
noncomputable def ofProdCLE : (α × β) ≃L[K] MProd α β := (toProdCLE α β K).symm

theorem toProdCLE_apply (p : MProd α β) : toProdCLE α β K p = toProd p := rfl
theorem ofProdCLE_apply (p : α × β) : ofProdCLE α β K p = ofProd p := rfl

end Normed

section Adjoint

variable {K : Type*} [RCLike K] [NormedAddCommGroup α] [NormedAddCommGroup β] [NormedSpace K α]
  [NormedSpace K β] [AdjointSpace K α] [AdjointSpace K β]

/-- The inner product of `α × β`, through `toProd`. -/
@[instance_reducible]
noncomputable def innerCore : InnerProductSpace.Core K (MProd α β) where
  inner p q := inner K (toProd p) (toProd q)
  conj_inner_symm p q :=
    (inferInstance : InnerProductSpace.Core K (α × β)).conj_inner_symm (toProd p) (toProd q)
  re_inner_nonneg p := (inferInstance : InnerProductSpace.Core K (α × β)).re_inner_nonneg (toProd p)
  add_left p q r :=
    (inferInstance : InnerProductSpace.Core K (α × β)).add_left (toProd p) (toProd q) (toProd r)
  smul_left p q a :=
    (inferInstance : InnerProductSpace.Core K (α × β)).smul_left (toProd p) (toProd q) a
  definite p h :=
    toProd_injective ((inferInstance : InnerProductSpace.Core K (α × β)).definite (toProd p) h)

theorem innerCore_inner (p q : MProd α β) :
    (innerCore (K := K)).inner p q = inner K (toProd p) (toProd q) := rfl

/-- The adjoint space of `α × β`, through `toProd`. -/
noncomputable instance : AdjointSpace K (MProd α β) where
  norm₂ p := Norm₂.norm₂ (toProd p)
  core := innerCore
  norm₂_sq_eq_re_inner p := AdjointSpace.norm₂_sq_eq_re_inner (𝕜 := K) (toProd p)
  inner_top_equiv_norm := by
    obtain ⟨c, d, hc, hd, h⟩ := AdjointSpace.inner_top_equiv_norm (𝕜 := K) (E := α × β)
    exact ⟨c, d, hc, hd, fun p => h (toProd p)⟩

theorem inner_def (p q : MProd α β) : inner K p q = inner K (toProd p) (toProd q) := rfl

theorem hasAdjoint_toProd : HasAdjoint K (toProd (α := α) (β := β)) ofProd := by
  constructor
  intro x y
  cases y
  rfl

theorem hasAdjoint_ofProd : HasAdjoint K (ofProd (α := α) (β := β)) toProd := by
  constructor
  intro x y
  cases x
  rfl

end Adjoint

end MProd

-- The engine seeds a projection's pullback with the accumulator `0`, so `⟨0, 0⟩.fst` and
-- `⟨0, 0⟩.snd` appear; `ops_simp` reads the components (then `zero_add`).
@[ops_simp] theorem MProd.fst_zero {α β : Type u} [Zero α] [Zero β] : (0 : MProd α β).1 = 0 := rfl
@[ops_simp] theorem MProd.snd_zero {α β : Type u} [Zero α] [Zero β] : (0 : MProd α β).2 = 0 := rfl

/-! ### The rules -/

open _root_.NumLeanAD.MProd (toProd ofProd toProdCLE ofProdCLE hasAdjoint_toProd hasAdjoint_ofProd)

-- `MProd Y Z` puts `Y` and `Z` in one universe.
variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [AdjointSpace K X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace K Y] [AdjointSpace K Y]
  {Z : Type v} [NormedAddCommGroup Z] [NormedSpace K Z] [AdjointSpace K Z]

omit [AdjointSpace K X] [AdjointSpace K Y] [AdjointSpace K Z] in
@[data_synth]
theorem MProd.mk.arg_a0a1.HasFwdFDeriv_comp_rule {f : X → Y} {g : X → Z} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K
      (fun x => (⟨f x, g x⟩ : MProd Y Z))
      (fun x dx =>
        let' (y, dy) := f' x dx;
        let' (z, dz) := g' x dx;
        (⟨y, z⟩, ⟨dy, dz⟩)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => (ofProdCLE Y Z K).toContinuousLinearMap.comp ((df x).prod (dg x)))
  · intro x
    exact (ofProdCLE Y Z K).hasFDerivAt.comp x ((hfd x).prodMk (hgd x))
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply]
    rfl

omit [AdjointSpace K Y] [AdjointSpace K Z] in
@[data_synth]
theorem MProd.fst.arg_self.HasFwdFDeriv_proj_rule :
    HasFwdFDeriv K (fun p : MProd Y Z => p.1) (fun p dp => (p.1, dp.1)) := by
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun _ => (ContinuousLinearMap.fst K Y Z).comp (toProdCLE Y Z K).toContinuousLinearMap)
  · intro p
    exact ((toProdCLE Y Z K).hasFDerivAt (x := p)).fst
  · intro p dp
    rfl

omit [AdjointSpace K Y] [AdjointSpace K Z] in
@[data_synth]
theorem MProd.snd.arg_self.HasFwdFDeriv_proj_rule :
    HasFwdFDeriv K (fun p : MProd Y Z => p.2) (fun p dp => (p.2, dp.2)) := by
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun _ => (ContinuousLinearMap.snd K Y Z).comp (toProdCLE Y Z K).toContinuousLinearMap)
  · intro p
    exact ((toProdCLE Y Z K).hasFDerivAt (x := p)).snd
  · intro p dp
    rfl

@[data_synth]
theorem MProd.mk.arg_a0a1.HasRevFDeriv_comp_rule (f : X → Y) (g : X → Z) {f' g'}
    (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDeriv K
      (fun x => (⟨f x, g x⟩ : MProd Y Z))
      (fun x =>
        let' (y, df') := f' x
        let' (z, dg') := g' x
        (⟨y, z⟩, fun dyz =>
          let' (dy, dz) := dyz
          let dx := df' dy
          let dx := dg' dz dx
          dx)) := by
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_,
    fun x => (ofProdCLE Y Z K).toContinuousLinearMap.comp ((df x).prod (dg x)),
    fun x => (ofProdCLE Y Z K).hasFDerivAt.comp x ((hfd x).prodMk (hgd x)), fun x => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.comp (f := ofProd) (g := fun dx => (df x dx, dg x dx)) hasAdjoint_ofProd
        (HasAdjoint.prodMk (hfa x) (hga x))) ?_
    funext dyz
    simp only [hgu]
    rfl

@[data_synth]
theorem MProd.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule (f : X → Y) (g : X → Z) {f' g'}
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K
      (fun x => (⟨f x, g x⟩ : MProd Y Z))
      (fun x =>
        let' (y, df') := f' x
        let' (z, dg') := g' x
        (⟨y, z⟩, fun dyz dx =>
          let' (dy, dz) := dyz
          let dx := df' dy dx
          let dx := dg' dz dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_,
    fun x => (ofProdCLE Y Z K).toContinuousLinearMap.comp ((df x).prod (dg x)),
    fun x => (ofProdCLE Y Z K).hasFDerivAt.comp x ((hfd x).prodMk (hgd x)),
    fun x => ((df' x).comp (ContinuousLinearMap.fst K Y Z)
      + (dg' x).comp (ContinuousLinearMap.snd K Y Z)).comp
        (toProdCLE Y Z K).toContinuousLinearMap,
    fun x => ?_, fun x dyz dx => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.comp (f := ofProd) (g := fun dx => (df x dx, dg x dx)) hasAdjoint_ofProd
        (HasAdjoint.prodMk (hfa x) (hga x))) ?_
    funext dyz
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    rfl
  · simp only [hfu, hgu, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_assoc]
    rfl

@[data_synth]
theorem MProd.fst.arg_self.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun p : MProd Y Z => p.1) (fun p => (p.1, fun dx => ⟨dx, 0⟩)) :=
  ⟨fun _ => rfl,
    fun _ => (ContinuousLinearMap.fst K Y Z).comp (toProdCLE Y Z K).toContinuousLinearMap,
    fun p => ((toProdCLE Y Z K).hasFDerivAt (x := p)).fst,
    fun _ => HasAdjoint.fst hasAdjoint_toProd⟩

@[data_synth]
theorem MProd.fst.arg_self.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K
      (fun p : MProd Y Z => p.1)
      (fun p => (p.1, fun dx dp => let' (dx', dy') := dp; ⟨dx' + dx, dy'⟩)) :=
  ⟨fun _ => rfl,
    fun _ => (ContinuousLinearMap.fst K Y Z).comp (toProdCLE Y Z K).toContinuousLinearMap,
    fun p => ((toProdCLE Y Z K).hasFDerivAt (x := p)).fst,
    fun _ => (ofProdCLE Y Z K).toContinuousLinearMap.comp (ContinuousLinearMap.inl K Y Z),
    fun _ => HasAdjoint.fst hasAdjoint_toProd,
    fun _ _ dp => congrArg (MProd.mk _) (add_zero dp.2).symm⟩

@[data_synth]
theorem MProd.snd.arg_self.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun p : MProd Y Z => p.2) (fun p => (p.2, fun dy => ⟨0, dy⟩)) :=
  ⟨fun _ => rfl,
    fun _ => (ContinuousLinearMap.snd K Y Z).comp (toProdCLE Y Z K).toContinuousLinearMap,
    fun p => ((toProdCLE Y Z K).hasFDerivAt (x := p)).snd,
    fun _ => HasAdjoint.snd hasAdjoint_toProd⟩

@[data_synth]
theorem MProd.snd.arg_self.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K
      (fun p : MProd Y Z => p.2)
      (fun p => (p.2, fun dy dp => let' (dx', dy') := dp; ⟨dx', dy' + dy⟩)) :=
  ⟨fun _ => rfl,
    fun _ => (ContinuousLinearMap.snd K Y Z).comp (toProdCLE Y Z K).toContinuousLinearMap,
    fun p => ((toProdCLE Y Z K).hasFDerivAt (x := p)).snd,
    fun _ => (ofProdCLE Y Z K).toContinuousLinearMap.comp (ContinuousLinearMap.inr K Y Z),
    fun _ => HasAdjoint.snd hasAdjoint_toProd,
    fun _ _ dp => congrArg (MProd.mk · _) (add_zero dp.1).symm⟩

/-! ### A two-variable loop as `forAllInAcc` -/

open NumLean (RcoNativeStep forAllInRcoNativeMProd2Loop foldRcoNativeLoop
  forAllInRcoNativeMProd2Loop_eq_foldRcoNativeLoop)

/-- The loop of `for_all_fast` with two mutable variables over a native range (NumLean's
`instForAllIn'RcoNativeMProd2`, the components unboxed) as `forAllInAcc`, the base loop on the
`MProd` state. -/
@[for_all_simp]
theorem forAllIn'_mprod2_eq_forAllInAcc {α : Type u} [LE α] [LT α] [DecidableLT α]
    [RcoNativeStep α] {B C : Type v} (xs : Std.Rco α) (init : MProd B C)
    (f : (i : α) → i ∈ xs → MProd B C → MProd B C) :
    @NumLean.ForAllIn'.forAllIn' _ _ _ _ NumLean.instForAllIn'RcoNativeMProd2 xs init f =
      forAllInAcc xs init fun acc i h => f i h acc := by
  change forAllInRcoNativeMProd2Loop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower)
    init.1 init.2 f = foldRcoNativeLoop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower)
    init (fun i h acc => f i h acc)
  rw [forAllInRcoNativeMProd2Loop_eq_foldRcoNativeLoop]

/-- The loop with the two-variable state as `for_all_fast` compiles it: NumLean's
`instForAllIn'RcoNativeMProd2`, whose loop takes the components as two arguments, so a step
allocates no state (`forAllInAcc` runs the base loop, which allocates the `MProd` per step). What
the stack rules of `Tape/Rules.lean` run. -/
@[inline] def forAllInAcc₂ {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    {B C : Type v} (xs : Std.Rco α) (init : MProd B C)
    (f : MProd B C → (i : α) → i ∈ xs → MProd B C) : MProd B C :=
  @NumLean.ForAllIn'.forAllIn' _ _ _ _ NumLean.instForAllIn'RcoNativeMProd2 xs init
    fun i h acc => f acc i h

/-- `forAllInAcc₂` as the base loop on the pair state. -/
theorem forAllInAcc₂_eq_prod {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    {B C : Type v} (xs : Std.Rco α) (init : MProd B C)
    (f : MProd B C → (i : α) → i ∈ xs → MProd B C) :
    forAllInAcc₂ xs init f = MProd.ofProd (forAllInAcc xs (MProd.toProd init)
      fun acc i h => MProd.toProd (f (MProd.ofProd acc) i h)) := by
  unfold forAllInAcc₂
  rw [forAllIn'_mprod2_eq_forAllInAcc, forAllInAcc_eq_fin_foldl, forAllInAcc_eq_fin_foldl,
    Fin.foldl_eq_foldl_finRange, Fin.foldl_eq_foldl_finRange]
  refine List.foldl_hom (init := MProd.toProd init) MProd.ofProd ?_
  intro _ _
  rfl

/-- The base loop on the `MProd` state as the loop on the `Prod` state. -/
theorem forAllInAcc_mprod_eq_prod {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    {B C : Type v} (xs : Std.Rco α) (init : MProd B C)
    (f : MProd B C → (i : α) → i ∈ xs → MProd B C) :
    forAllInAcc xs init f = MProd.ofProd (forAllInAcc xs (MProd.toProd init)
      fun acc i h => MProd.toProd (f (MProd.ofProd acc) i h)) := by
  rw [forAllInAcc_eq_fin_foldl, forAllInAcc_eq_fin_foldl,
    Fin.foldl_eq_foldl_finRange, Fin.foldl_eq_foldl_finRange]
  refine List.foldl_hom (init := MProd.toProd init) MProd.ofProd ?_
  intro _ _
  rfl

end NumLeanAD

public meta section

namespace NumLeanAD

open Lean Meta

/-- `e : MProd α β` as a pair, the `let`s of `e` kept: a tail `⟨a, b⟩` is `(a, b)`, any other tail
`t` is `(t.fst, t.snd)`. `α`, `β` have no loose bound variables. -/
partial def mprodAsPair (u : Level) (α β e : Expr) : Expr :=
  match e with
  | .letE n t v b nd => .letE n t v (mprodAsPair u α β b) nd
  | .mdata m b => .mdata m (mprodAsPair u α β b)
  | e =>
    let mk := mkApp2 (mkConst ``Prod.mk [u, u]) α β
    if e.isAppOfArity ``MProd.mk 4 then mkApp2 mk (e.getArg! 2) (e.getArg! 3)
    else mkApp2 mk (mkApp3 (mkConst ``MProd.fst [u]) α β e) (mkApp3 (mkConst ``MProd.snd [u]) α β e)

/-- `forAllInAcc xs init f` on an `MProd` state as `⟨l.1, l.2⟩`, `l` the loop on the `Prod` state,
`acc` as `⟨acc.1, acc.2⟩` in the body, which simp's projections then read. A simproc, not a simp
lemma: `toProd` must reach the `⟨a, b⟩` under the `let`s of the body, which `simp -zeta` keeps. The
proof is `forAllInAcc_mprod_eq_prod`, the two forms equal by unfolding `toProd`
and `ofProd`. -/
simproc [for_all_simp] forAllInAcc_mprod (forAllInAcc _ _ _) := fun e => do
  let args := e.getAppArgs
  let n := args.size
  let .lam nA tA body bi := args[n - 1]! | return .continue
  unless tA.isAppOfArity ``MProd 2 do return .continue
  let (α, β) := (tA.getArg! 0, tA.getArg! 1)
  let u := tA.getAppFn.constLevels![0]!
  let f' ← withLocalDecl nA bi (mkApp2 (mkConst ``Prod [u, u]) α β) fun acc => do
    let a ← mkAppM ``MProd.mk #[← mkAppM ``Prod.fst #[acc], ← mkAppM ``Prod.snd #[acc]]
    mkLambdaFVars #[acc] (← lambdaBoundedTelescope (body.instantiate1 a) 2 fun ih tail => do
      mkLambdaFVars ih (mprodAsPair u α β tail))
  let (xs, init) := (args[n - 3]!, args[n - 2]!)
  let loop ← mkAppM ``forAllInAcc #[xs, mprodAsPair u α β init, f']
  let r ← mkAppM ``MProd.mk #[← mkAppM ``Prod.fst #[loop], ← mkAppM ``Prod.snd #[loop]]
  let h ← mkAppM ``forAllInAcc_mprod_eq_prod #[xs, init, args[n - 1]!]
  return .visit { expr := r, proof? := some (← mkExpectedTypeHint h (← mkEq e r)) }

end NumLeanAD
