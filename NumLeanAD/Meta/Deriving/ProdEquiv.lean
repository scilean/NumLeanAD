/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv

/-!
# A structure as a product: `ProdEquiv`

`ProdEquiv K S P` is an equivalence `S ≃ P` of a structure type `S` with the (right-nested)
product `P` of its field types that respects the componentwise operations of `S`
(`map_add`, `map_zero`, `map_neg`, `map_sub`, `map_smul`; `rfl` for a structure whose instances
are componentwise, against `Prod`'s). From one such value every Mathlib-tier instance of `S` is a
`def` here: `AddCommGroup`, `Module K`, and from the inner product `⟪a, b⟫ = ⟪e a, e b⟫` (the sum
of the fields' inner products, since `P`'s `AdjointSpace` is the one of the `Prod` inner product) the
`InnerProductSpace.Core` and with it `NormedAddCommGroup` (the `L₂` norm `√⟪a, a⟫`),
`NormedSpace K` and `InnerProductSpace K`; `AdjointSpace K S` is then the global instance of an
inner product space. All are instance-reducible, with `toAdd`, `toZero`, `toNeg`, `toSub`,
`toSMul` the operations the equivalence was built on (the ones a program at `Float64` runs with).

The derivative rules of a structure are the `Prod` rules transported along the equivalence:
`e` and `e.symm` are their own derivatives and each other's adjoint (`hasRevFDeriv_toFun`, …),
so `fun s => s.x = fun s => (e s).1` and `fun s => ⟨f s, g s⟩ = fun s => e.symm (f s, g s)` get
their rules from `comp_rule` and the `Prod` rules (`docs/design/autodiff.md`). `P`
carries the max norm and `S` the `L₂` one, so `e` is not an isometry but a norm equivalence; its
continuity goes through `AdjointSpace.fromL2`/`toL2` (`S → WithLp 2 P` is an isometry).
-/

@[expose] public section

-- The proofs put the derived instances in scope with `letI`, as the statements do.
set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint)

variable {K : Type*} [RCLike K]

/-! ### Restating a rule's output -/

section Restate

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]

/-- The update form of a reverse rule from its plain form and the update function stated as the
structure wants it (`{ dv with x := dv.x + dr }` for `dv + ⟨dr, 0, 0⟩`). -/
theorem hasRevFDerivUpdate_of_hasRevFDeriv {f : X → Y} {f' : X → Y × (Y → X)}
    (h : HasRevFDeriv K f f') {f'' : X → Y × (Y → X → X)} (hval : ∀ x, (f'' x).1 = (f' x).1)
    (hupd : ∀ x dy dx, (f'' x).2 dy dx = dx + (f' x).2 dy) : HasRevFDerivUpdate K f f'' := by
  obtain ⟨hv, df, hd, ha⟩ := h
  exact ⟨fun x => (hval x).trans (hv x), df, hd, fun x => (ha x).clm, ha,
    fun x dy dx => by rw [hupd, HasAdjoint.clm_apply]⟩

end Restate

/-- An equivalence of `S` (with componentwise operations) with a product `P` with an inner product
that respects the operations; everything of the Mathlib tier of `S` is derived from it. -/
structure ProdEquiv (K : Type*) [RCLike K] (S P : Type*) [Add S] [Zero S] [Neg S] [Sub S]
    [SMul K S] [NormedAddCommGroup P] [NormedSpace K P] extends S ≃ P where
  map_add (a b : S) : toFun (a + b) = toFun a + toFun b
  map_zero : toFun 0 = 0
  map_neg (a : S) : toFun (-a) = -toFun a
  map_sub (a b : S) : toFun (a - b) = toFun a - toFun b
  map_smul (c : K) (a : S) : toFun (c • a) = c • toFun a

namespace ProdEquiv

variable {S P : Type*} [Add S] [Zero S] [Neg S] [Sub S] [SMul K S] [NormedAddCommGroup P]
  [NormedSpace K P] (d : ProdEquiv K S P)

theorem injective : Function.Injective d.toFun := d.toEquiv.injective

/-! ### The algebra -/

/-- The additive group of `S`, with `S`'s own `+`, `0`, `-`; the `ℕ`- and `ℤ`-actions are
transported (no program uses them). -/
@[instance_reducible]
def addCommGroup : AddCommGroup S :=
  letI : SMul ℕ S := ⟨fun n a => d.invFun (n • d.toFun a)⟩
  letI : SMul ℤ S := ⟨fun n a => d.invFun (n • d.toFun a)⟩
  d.injective.addCommGroup d.toFun d.map_zero d.map_add d.map_neg d.map_sub
    (fun _ _ => d.right_inv _) (fun _ _ => d.right_inv _)

/-- `e` as an additive monoid homomorphism. -/
def addMonoidHom : letI := d.addCommGroup; S →+ P :=
  letI := d.addCommGroup
  { toFun := d.toFun, map_zero' := d.map_zero, map_add' := d.map_add }

/-- The `K`-module of `S`, with `S`'s own `•`. -/
@[instance_reducible]
def module : letI := d.addCommGroup; Module K S :=
  letI := d.addCommGroup
  d.injective.module K d.addMonoidHom d.map_smul

/-- `e` as a linear map. -/
def linearMap : letI := d.addCommGroup; letI := d.module; S →ₗ[K] P :=
  letI := d.addCommGroup; letI := d.module
  { toFun := d.toFun, map_add' := d.map_add, map_smul' := d.map_smul }

/-- `e` as a linear equivalence. -/
def linearEquiv : letI := d.addCommGroup; letI := d.module; S ≃ₗ[K] P :=
  letI := d.addCommGroup; letI := d.module
  { d.toEquiv, d.linearMap with }

/-! ### The inner product and the norms -/

section Inner

variable [Inner K P] [hP : AdjointSpace K P]

open NumLean.AdjointSpace in
/-- `toLp ∘ e : S →ₗ[K] WithLp 2 P`, the isometry the norm of `S` is induced along. -/
def toL2LinearMap : letI := d.addCommGroup; letI := d.module; S →ₗ[K] WithLp 2 P :=
  letI := d.addCommGroup; letI := d.module
  (WithLp.linearEquiv 2 K P).symm.toLinearMap.comp d.linearMap

omit [Inner K P] hP in
theorem toL2LinearMap_injective : Function.Injective d.toL2LinearMap :=
  fun _ _ h => d.injective ((WithLp.linearEquiv 2 K P).symm.injective h)

open NumLean.AdjointSpace in
/-- The normed group of `S`: the `L₂` norm `√(re ⟪e a, e a⟫)` induced along `toLp ∘ e` from
`WithLp 2 P` (NumLean's `AdjointSpace.toNormedAddCommGroupWithL2`), on `S`'s own group. -/
@[instance_reducible]
noncomputable def normedAddCommGroup : NormedAddCommGroup S :=
  letI := d.addCommGroup; letI := d.module
  letI := toNormedAddCommGroupWithL2 (𝕜 := K) (E := P)
  NormedAddCommGroup.induced S (WithLp 2 P) d.toL2LinearMap d.toL2LinearMap_injective

theorem norm_def (a : S) :
    letI := d.normedAddCommGroup
    ‖a‖ = √(RCLike.re (inner K (d.toFun a) (d.toFun a))) := rfl

open NumLean.AdjointSpace in
/-- The normed space of `S`, on `S`'s own module. -/
@[instance_reducible]
noncomputable def normedSpace : letI := d.normedAddCommGroup; NormedSpace K S :=
  letI := d.addCommGroup; letI := d.module; letI := d.normedAddCommGroup
  letI := toNormedAddCommGroupWithL2 (𝕜 := K) (E := P)
  letI := toNormedSpaceWithL2 (𝕜 := K) (E := P)
  { toModule := d.module
    norm_smul_le c a := by
      change ‖d.toL2LinearMap (c • a)‖ ≤ ‖c‖ * ‖d.toL2LinearMap a‖
      rw [LinearMap.map_smul]
      exact norm_smul_le c (d.toL2LinearMap a) }

open NumLean.AdjointSpace in
/-- The inner product space of `S`: `⟪a, b⟫ = ⟪e a, e b⟫`, the laws from `P`'s `AdjointSpace`
(the norm identity from `WithLp 2 P`'s inner product space). -/
@[instance_reducible]
noncomputable def innerProductSpace :
    letI := d.normedAddCommGroup; letI := d.normedSpace; InnerProductSpace K S :=
  letI := d.normedAddCommGroup; letI := d.normedSpace
  { inner a b := inner K (d.toFun a) (d.toFun b)
    norm_sq_eq_re_inner a :=
      (toInnerProductSpaceWithL2 (𝕜 := K) (E := P)).norm_sq_eq_re_inner (WithLp.toLp 2 (d.toFun a))
    conj_inner_symm a b := hP.conj_inner_symm (d.toFun a) (d.toFun b)
    add_left a b x := by simp only [d.map_add]; exact hP.add_left _ _ _
    smul_left a b r := by simp only [d.map_smul]; exact hP.smul_left _ _ _ }

theorem inner_def (a b : S) :
    letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
    inner K a b = inner K (d.toFun a) (d.toFun b) := rfl

/-! ### The equivalence as its own derivative -/

open NumLean.AdjointSpace in
/-- `e` as a continuous linear map: the isometry `S → WithLp 2 P` followed by `fromL2`. -/
noncomputable def toCLM : letI := d.normedAddCommGroup; letI := d.normedSpace; S →L[K] P :=
  letI := d.addCommGroup; letI := d.module; letI := d.normedAddCommGroup; letI := d.normedSpace
  (fromL2 K).comp <| LinearMap.mkContinuous d.toL2LinearMap 1 fun a => by
    rw [one_mul]
    exact le_of_eq rfl

open NumLean.AdjointSpace in
/-- `e.symm` as a continuous linear map: `toL2` followed by the isometry `WithLp 2 P → S`. -/
noncomputable def invCLM : letI := d.normedAddCommGroup; letI := d.normedSpace; P →L[K] S :=
  letI := d.addCommGroup; letI := d.module; letI := d.normedAddCommGroup; letI := d.normedSpace
  (LinearMap.mkContinuous
    (d.linearEquiv.symm.toLinearMap.comp (WithLp.linearEquiv 2 K P).toLinearMap) 1 fun q => by
      rw [one_mul]
      change √(RCLike.re (inner K (d.toFun (d.invFun (WithLp.ofLp q)))
        (d.toFun (d.invFun (WithLp.ofLp q))))) ≤ ‖q‖
      rw [d.right_inv]
      exact le_of_eq rfl).comp (toL2 K)

theorem toCLM_apply (s : S) :
    letI := d.normedAddCommGroup; letI := d.normedSpace; d.toCLM s = d.toFun s := rfl

theorem invCLM_apply (p : P) :
    letI := d.normedAddCommGroup; letI := d.normedSpace; d.invCLM p = d.invFun p := rfl

theorem hasFDerivAt_toFun (s : S) :
    letI := d.normedAddCommGroup; letI := d.normedSpace
    HasFDerivAt (𝕜 := K) d.toFun d.toCLM s := by
  letI := d.normedAddCommGroup; letI := d.normedSpace
  exact d.toCLM.hasFDerivAt

theorem hasFDerivAt_invFun (p : P) :
    letI := d.normedAddCommGroup; letI := d.normedSpace
    HasFDerivAt (𝕜 := K) d.invFun d.invCLM p := by
  letI := d.normedAddCommGroup; letI := d.normedSpace
  exact d.invCLM.hasFDerivAt

/-- `⟪e.symm p, s⟫ = ⟪p, e s⟫`: the inner product of `S` is `⟪e ·, e ·⟫`. -/
theorem hasAdjoint_toFun :
    letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
    HasAdjoint K d.toFun d.invFun := by
  letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
  constructor
  intro s p
  change inner K (d.toFun (d.invFun p)) (d.toFun s) = inner K p (d.toFun s)
  rw [d.right_inv p]

theorem hasAdjoint_invFun :
    letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
    HasAdjoint K d.invFun d.toFun := by
  letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
  constructor
  intro p s
  change inner K (d.toFun s) p = inner K (d.toFun s) (d.toFun (d.invFun p))
  rw [d.right_inv p]

theorem hasFwdFDeriv_toFun :
    letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
    HasFwdFDeriv K d.toFun (fun s ds => (d.toFun s, d.toFun ds)) := by
  letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
  exact hasFwdFDeriv_from_hasFDerivAt (df := fun _ => d.toCLM) d.hasFDerivAt_toFun fun _ _ => rfl

theorem hasFwdFDeriv_invFun :
    letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
    HasFwdFDeriv K d.invFun (fun p dp => (d.invFun p, d.invFun dp)) := by
  letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
  exact hasFwdFDeriv_from_hasFDerivAt (df := fun _ => d.invCLM) d.hasFDerivAt_invFun
    fun _ _ => rfl

theorem hasRevFDeriv_toFun :
    letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
    HasRevFDeriv K d.toFun (fun s => (d.toFun s, fun dp => d.invFun dp)) := by
  letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
  exact ⟨fun _ => rfl, fun _ => d.toCLM, d.hasFDerivAt_toFun, fun _ => d.hasAdjoint_toFun⟩

theorem hasRevFDeriv_invFun :
    letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
    HasRevFDeriv K d.invFun (fun p => (d.invFun p, fun ds => d.toFun ds)) := by
  letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
  exact ⟨fun _ => rfl, fun _ => d.invCLM, d.hasFDerivAt_invFun, fun _ => d.hasAdjoint_invFun⟩

theorem hasRevFDerivUpdate_toFun :
    letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
    HasRevFDerivUpdate K d.toFun (fun s => (d.toFun s, fun dp ds => ds + d.invFun dp)) := by
  letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
  exact ⟨fun _ => rfl, fun _ => d.toCLM, d.hasFDerivAt_toFun, fun _ => d.invCLM,
    fun _ => d.hasAdjoint_toFun, fun _ _ _ => rfl⟩

theorem hasRevFDerivUpdate_invFun :
    letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
    HasRevFDerivUpdate K d.invFun (fun p => (d.invFun p, fun ds dp => dp + d.toFun ds)) := by
  letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
  exact ⟨fun _ => rfl, fun _ => d.invCLM, d.hasFDerivAt_invFun, fun _ => d.toCLM,
    fun _ => d.hasAdjoint_invFun, fun _ _ _ => rfl⟩

/-- A lens of the product is a lens of the structure, along the equivalence: what a field's lens is
(`derive_ad_structure`), its statement restated by `rfl`. -/
theorem lens {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [Inner K W] [AdjointSpace K W]
    {g : P → W} {s : W → P → P} (h : Lens K g s) :
    letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
    Lens K (fun x => g (d.toFun x)) (fun a x => d.invFun (s a (d.toFun x))) := by
  letI := d.normedAddCommGroup; letI := d.normedSpace; letI := d.innerProductSpace
  have hc : IsContinuousLinearMap K d.toFun := IsContinuousLinearMap.of_clm d.toCLM
  have hi : IsContinuousLinearMap K d.invFun := IsContinuousLinearMap.of_clm d.invCLM
  have hg := h.get_clm
  have hs := h.set_clm
  refine ⟨fun x => ?_, IsContinuousLinearMap.comp_rule d.toFun hc g hg, ?_, ?_⟩
  · simp only [h.set_get]
    exact d.left_inv x
  · exact IsContinuousLinearMap.comp_rule (fun ax : W × S => s ax.1 (d.toFun ax.2))
      (IsContinuousLinearMap.comp_rule (fun ax : W × S => (ax.1, d.toFun ax.2))
        (IsContinuousLinearMap.prod_mk_rule _ (by fun_prop) _
          (IsContinuousLinearMap.comp_rule (fun ax : W × S => ax.2) (by fun_prop) d.toFun hc))
        (fun ax : W × P => s ax.1 ax.2) hs)
      d.invFun hi
  · have e : d.toFun 0 = 0 := d.map_zero
    refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.comp h.adj d.hasAdjoint_toFun) ?_
    funext a
    simp only [e]

end Inner

end ProdEquiv

end NumLeanAD
