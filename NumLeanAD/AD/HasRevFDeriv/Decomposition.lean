/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasRevFDeriv.Basic

/-!
# Decompositions, lenses and the restriction of a rule to a component

The structure behind the engine's handling of a part of the variable (a component of a pair, a field
of a registered structure, a projection chain):

* `Decomposition K p₁ p₂ q`: an orthogonal split `X ≃ X₁ × X₂` (`p₁`, `p₂` and their inverse `q`),
  the hypothesis of the `proj_rule`s (`Lambda.lean`), with the lemmas the engine builds its
  instances from: `fst`, `snd`, `consLive`, `consDead`, `snocLive`, `snocDead`, `prod`, `id`,
  `mapLive`;
* `Lens K get set`: a part `get x` with its update `set`, linear and adjoint to each other (`fst`,
  `snd`, `pair`, `comp`, `compose`, `Lens.step.<proj>`), and `lens_prove`;
* `Reassoc K r r'`: a re-bracketing of a tuple and its inverse (`pushL`, `pushR`, `mapL`, `mapR`,
  `comp`);
* `HasRevFDerivUpdate.restrict` (a `simple` rule on the live part of a decomposition),
  `restrictLens` (on the part of a lens: a primitive with several named arguments accumulating
  into their components in place, E17) and the steps `restrict.Prod.fst`, `restrict.Prod.snd`,
  which the engine finds by name (`Fwd.restrictPieces`).
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint hasAdjoint_id)

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [Inner K Z] [AdjointSpace K Z]

/-- A continuous linear map, as the predicate. -/
theorem IsContinuousLinearMap.of_clm {K : Type*} [Semiring K]
    {X : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module K X]
    {Y : Type*} [TopologicalSpace Y] [AddCommMonoid Y] [Module K Y] (f : X →L[K] Y) :
    IsContinuousLinearMap K (fun x => f x) :=
  ⟨f.toLinearMap.isLinear, f.continuous⟩

variable (K) in
/-- A part of `X` with its update: `get x : X₁` reads the part, `set a x` replaces it by `a`. The
laws the restriction needs (`HasRevFDerivUpdate.restrictLens`): `set (get x) x = x`, `get` and
`set` continuous linear (`set` jointly in the part and the whole), and `a ↦ set a 0` the adjoint
of `get`. The engine's lenses read several disjoint projection chains of its variable, in any
order, as a right-nested tuple (`x ↦ (x.2.2, x.1)`, `(a, x) ↦ (a.2, (x.2.1, a.1))`): the
arguments of a primitive with several named arguments, so that its accumulating pullback updates
those components of the cotangent in place (E17); `lens_prove` proves the laws of such a lens. -/
structure Lens {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
    (get : X → X₁) (set : X₁ → X → X) : Prop where
  set_get : ∀ x, set (get x) x = x
  get_clm : IsContinuousLinearMap K get
  set_clm : IsContinuousLinearMap K (fun ax : X₁ × X => set ax.1 ax.2)
  adj : HasAdjoint K get (fun a => set a 0)

/-- `set` is additive in the part and the whole together. -/
theorem Lens.set_add {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
    {get : X → X₁} {set : X₁ → X → X} (h : Lens K get set) (a a' : X₁) (x x' : X) :
    set (a + a') (x + x') = set a x + set a' x' :=
  h.set_clm.linear.map_add (a, x) (a', x')

namespace Lens

/-- The whole space as its own part. -/
theorem self (K : Type*) [RCLike K] (X : Type*) [NormedAddCommGroup X] [NormedSpace K X]
    [Inner K X] [AdjointSpace K X] : Lens K (fun x : X => x) (fun a _ => a) where
  set_get _ := rfl
  get_clm := by fun_prop
  set_clm := by fun_prop
  adj := ⟨fun _ _ => rfl⟩

/-- A part of the first component of a pair. -/
theorem fst {K : Type*} [RCLike K]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
    {g : X → X₁} {s : X₁ → X → X} (h : Lens K g s)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y] :
    Lens K (fun xy : X × Y => g xy.1) (fun a xy => (s a xy.1, xy.2)) where
  set_get xy := by simp only [h.set_get]
  get_clm := by have := h.get_clm; fun_prop
  set_clm := by
    have hs := h.set_clm
    exact IsContinuousLinearMap.prod_mk_rule _
      (IsContinuousLinearMap.comp_rule (fun ax : X₁ × (X × Y) => (ax.1, ax.2.1)) (by fun_prop)
        (fun ax : X₁ × X => s ax.1 ax.2) hs) _ (by fun_prop)
  adj := ⟨fun xy a => by
    show inner K (s a 0) xy.1 + inner K (0 : Y) xy.2 = inner K a (g xy.1)
    rw [h.adj.adjoint_inner_left, AdjointSpace.inner_zero_left, add_zero]⟩

/-- A part of the second component of a pair. -/
theorem snd {K : Type*} [RCLike K]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
    {g : X → X₁} {s : X₁ → X → X} (h : Lens K g s)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y] :
    Lens K (fun xy : Y × X => g xy.2) (fun a xy => (xy.1, s a xy.2)) where
  set_get xy := by simp only [h.set_get]
  get_clm := by have := h.get_clm; fun_prop
  set_clm := by
    have hs := h.set_clm
    exact IsContinuousLinearMap.prod_mk_rule _ (by fun_prop) _
      (IsContinuousLinearMap.comp_rule (fun ax : X₁ × (Y × X) => (ax.1, ax.2.2)) (by fun_prop)
        (fun ax : X₁ × X => s ax.1 ax.2) hs)
  adj := ⟨fun xy a => by
    show inner K (0 : Y) xy.1 + inner K (s a 0) xy.2 = inner K a (g xy.2)
    rw [h.adj.adjoint_inner_left, AdjointSpace.inner_zero_left, zero_add]⟩

/-- Two lenses with disjoint parts (`hd`: setting the second part leaves the first; `rfl` for two
disjoint projection chains) as one, their parts paired. -/
theorem pair {K : Type*} [RCLike K]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [Inner K X₂] [AdjointSpace K X₂]
    {g₁ : X → X₁} {s₁ : X₁ → X → X} {g₂ : X → X₂} {s₂ : X₂ → X → X}
    (h₁ : Lens K g₁ s₁) (h₂ : Lens K g₂ s₂) (hd : ∀ b x, g₁ (s₂ b x) = g₁ x) :
    Lens K (fun x => (g₁ x, g₂ x)) (fun ab x => s₁ ab.1 (s₂ ab.2 x)) where
  set_get x := by simp only [h₂.set_get, h₁.set_get]
  get_clm := by have := h₁.get_clm; have := h₂.get_clm; fun_prop
  set_clm := by
    have hs₁ := h₁.set_clm
    have hs₂ := h₂.set_clm
    exact IsContinuousLinearMap.comp_rule
      (fun ax : (X₁ × X₂) × X => (ax.1.1, s₂ ax.1.2 ax.2))
      (IsContinuousLinearMap.prod_mk_rule _ (by fun_prop) _
        (IsContinuousLinearMap.comp_rule (fun ax : (X₁ × X₂) × X => (ax.1.2, ax.2)) (by fun_prop)
          (fun ax : X₂ × X => s₂ ax.1 ax.2) hs₂))
      (fun ax : X₁ × X => s₁ ax.1 ax.2) hs₁
  adj := ⟨fun x ab => by
    -- `s₁ a (s₂ b 0) = s₁ a 0 + s₂ b 0`: `s₁ 0` fixes `s₂ b 0`, whose first part is `g₁ 0 = 0`
    have hz : s₁ 0 (s₂ ab.2 0) = s₂ ab.2 0 := by
      have e : g₁ (s₂ ab.2 0) = 0 := by
        rw [hd]; exact (h₁.get_clm.linear.mk' g₁).map_zero
      conv_rhs => rw [← h₁.set_get (s₂ ab.2 0), e]
    have hs : s₁ ab.1 (s₂ ab.2 0) = s₁ ab.1 0 + s₂ ab.2 0 :=
      calc s₁ ab.1 (s₂ ab.2 0) = s₁ (ab.1 + 0) (0 + s₂ ab.2 0) := by rw [add_zero, zero_add]
        _ = s₁ ab.1 0 + s₁ 0 (s₂ ab.2 0) := h₁.set_add _ _ _ _
        _ = s₁ ab.1 0 + s₂ ab.2 0 := by rw [hz]
    show inner K (s₁ ab.1 (s₂ ab.2 0)) x = inner K ab.1 (g₁ x) + inner K ab.2 (g₂ x)
    rw [hs, AdjointSpace.inner_add_left, h₁.adj.adjoint_inner_left, h₂.adj.adjoint_inner_left]⟩

end Lens

variable (K) in
/-- `X` decomposed as `X₁ × X₂` by the projections `p₁`, `p₂` and the pairing `q`, orthogonally:
the three laws of the pairing, the three maps continuous linear, and `fun a => q a 0` the adjoint
of `p₁`, so that the adjoint of `g ∘ p₁` is `dy ↦ q (g† dy) 0` (the pullback the `proj_rule`s
state; the laws alone do not give it: `p₁ x = x.1`, `p₂ x = x.2 - x.1`, `q a b = (a, a + b)` on
`ℝ × ℝ` satisfy them with `q dy 0 = (dy, dy) ≠ (dy, 0)`). The engine's instances are the
projection chains of a tuple bracketed as a tree and their reassembly (`Rev.nextLayout`): a pair
with one component live and one dead (`fst`, `snd`), with one component whole and the other
decomposed (`consLive`, `consDead`, `snocLive`, `snocDead`), with both decomposed (`prod`), the
live part re-bracketed (`mapLive`), and nothing dead (`id`, the dead part `PUnit`). -/
structure Decomposition {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [Inner K X₂] [AdjointSpace K X₂]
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
  {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
  {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [Inner K X₂] [AdjointSpace K X₂]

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

/-- One more entry behind a decomposed tuple, live: it joins the live part. -/
theorem snocLive {p₁ : X → X₁} {p₂ : X → X₂} {q : X₁ → X₂ → X} (h : Decomposition K p₁ p₂ q) :
    Decomposition K (fun xy : X × Y => (p₁ xy.1, xy.2)) (fun xy => p₂ xy.1)
      (fun a b => (q a.1 b, a.2)) where
  mk_proj xy := Prod.ext (h.mk_proj xy.1) rfl
  proj₁_mk a b := Prod.ext (h.proj₁_mk a.1 b) rfl
  proj₂_mk a b := h.proj₂_mk a.1 b
  p₁_clm := by have := h.p₁_clm; fun_prop
  p₂_clm := by have := h.p₂_clm; fun_prop
  q_clm :=
    IsContinuousLinearMap.prod_mk_rule (fun ab : (X₁ × Y) × X₂ => q ab.1.1 ab.2)
      (IsContinuousLinearMap.comp_rule (fun ab : (X₁ × Y) × X₂ => (ab.1.1, ab.2)) (by fun_prop)
        (fun ab : X₁ × X₂ => q ab.1 ab.2) h.q_clm)
      (fun ab : (X₁ × Y) × X₂ => ab.1.2) (by fun_prop)
  adj₁ := by
    refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.prodMk (HasAdjoint.comp h.adj₁ (HasAdjoint.fst hasAdjoint_id))
        (HasAdjoint.snd hasAdjoint_id)) ?_
    funext a
    exact Prod.ext (add_zero (q a.1 0)) (zero_add a.2)

/-- One more entry behind a decomposed tuple, dead: it joins the dead part. -/
theorem snocDead {p₁ : X → X₁} {p₂ : X → X₂} {q : X₁ → X₂ → X} (h : Decomposition K p₁ p₂ q) :
    Decomposition K (fun xy : X × Y => p₁ xy.1) (fun xy => (p₂ xy.1, xy.2))
      (fun a b => (q a b.1, b.2)) where
  mk_proj xy := Prod.ext (h.mk_proj xy.1) rfl
  proj₁_mk a b := h.proj₁_mk a b.1
  proj₂_mk a b := Prod.ext (h.proj₂_mk a b.1) rfl
  p₁_clm := by have := h.p₁_clm; fun_prop
  p₂_clm := by have := h.p₂_clm; fun_prop
  q_clm :=
    IsContinuousLinearMap.prod_mk_rule (fun ab : X₁ × (X₂ × Y) => q ab.1 ab.2.1)
      (IsContinuousLinearMap.comp_rule (fun ab : X₁ × (X₂ × Y) => (ab.1, ab.2.1)) (by fun_prop)
        (fun ab : X₁ × X₂ => q ab.1 ab.2) h.q_clm)
      (fun ab : X₁ × (X₂ × Y) => ab.2.2) (by fun_prop)
  adj₁ := by
    refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.comp h.adj₁ (HasAdjoint.fst hasAdjoint_id)) ?_
    funext a
    simp only [Prod.fst_zero, Prod.snd_zero]

/-- A pair of decomposed tuples: the live parts pair up, and the dead parts. -/
theorem prod
    {Y₁ : Type*} [NormedAddCommGroup Y₁] [NormedSpace K Y₁] [Inner K Y₁] [AdjointSpace K Y₁]
    {Y₂ : Type*} [NormedAddCommGroup Y₂] [NormedSpace K Y₂] [Inner K Y₂] [AdjointSpace K Y₂]
    {p₁ : X → X₁} {p₂ : X → X₂} {q : X₁ → X₂ → X} (h : Decomposition K p₁ p₂ q)
    {r₁ : Y → Y₁} {r₂ : Y → Y₂} {s : Y₁ → Y₂ → Y} (h' : Decomposition K r₁ r₂ s) :
    Decomposition K (fun xy : X × Y => (p₁ xy.1, r₁ xy.2)) (fun xy => (p₂ xy.1, r₂ xy.2))
      (fun a b => (q a.1 b.1, s a.2 b.2)) where
  mk_proj xy := Prod.ext (h.mk_proj xy.1) (h'.mk_proj xy.2)
  proj₁_mk a b := Prod.ext (h.proj₁_mk a.1 b.1) (h'.proj₁_mk a.2 b.2)
  proj₂_mk a b := Prod.ext (h.proj₂_mk a.1 b.1) (h'.proj₂_mk a.2 b.2)
  p₁_clm := by have := h.p₁_clm; have := h'.p₁_clm; fun_prop
  p₂_clm := by have := h.p₂_clm; have := h'.p₂_clm; fun_prop
  q_clm :=
    IsContinuousLinearMap.prod_mk_rule (fun ab : (X₁ × Y₁) × (X₂ × Y₂) => q ab.1.1 ab.2.1)
      (IsContinuousLinearMap.comp_rule (fun ab : (X₁ × Y₁) × (X₂ × Y₂) => (ab.1.1, ab.2.1))
        (by fun_prop) (fun ab : X₁ × X₂ => q ab.1 ab.2) h.q_clm)
      (fun ab : (X₁ × Y₁) × (X₂ × Y₂) => s ab.1.2 ab.2.2)
      (IsContinuousLinearMap.comp_rule (fun ab : (X₁ × Y₁) × (X₂ × Y₂) => (ab.1.2, ab.2.2))
        (by fun_prop) (fun ab : Y₁ × Y₂ => s ab.1 ab.2) h'.q_clm)
  adj₁ := by
    refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.prodMk (HasAdjoint.comp h.adj₁ (HasAdjoint.fst hasAdjoint_id))
        (HasAdjoint.comp h'.adj₁ (HasAdjoint.snd hasAdjoint_id))) ?_
    funext a
    exact Prod.ext (add_zero (q a.1 0)) (zero_add (s a.2 0))

/-- Nothing dead: the dead part is `PUnit`. The hypothesis of the `proj_rule`s for a context that
is only re-bracketed (`mapLive`). -/
theorem id : Decomposition K (fun x : X => x) (fun _ : X => PUnit.unit.{1}) (fun a _ => a) where
  mk_proj _ := rfl
  proj₁_mk _ _ := rfl
  proj₂_mk _ _ := rfl
  p₁_clm := by fun_prop
  p₂_clm := IsContinuousLinearMap.of_clm (0 : X →L[K] PUnit.{1})
  q_clm := by fun_prop
  adj₁ := hasAdjoint_id

end Decomposition

variable (K) in
/-- `r` re-brackets a tuple and `r'` puts the brackets back: inverse to each other, continuous
linear, and adjoint to each other (the inner product of a tuple is the sum over its entries, in
any bracketing). The context of a let level is kept balanced by pushing a new entry from the front
of the tuple down to a leaf (`Rev.letChain`): `pushL`/`pushR` one level, `mapL`/`mapR` inside a
component, `comp` in sequence; `Decomposition.mapLive` re-brackets the live part of a
decomposition. -/
structure Reassoc {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    {X' : Type*} [NormedAddCommGroup X'] [NormedSpace K X'] [Inner K X'] [AdjointSpace K X']
    (r : X → X') (r' : X' → X) : Prop where
  left_inv : ∀ x, r' (r x) = x
  right_inv : ∀ a, r (r' a) = a
  clm : IsContinuousLinearMap K r
  clm' : IsContinuousLinearMap K r'
  adj : HasAdjoint K r r'

namespace Reassoc

variable
  {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [Inner K A] [AdjointSpace K A]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace K B] [Inner K B] [AdjointSpace K B]
  {A' : Type*} [NormedAddCommGroup A'] [NormedSpace K A'] [Inner K A'] [AdjointSpace K A']
  {B' : Type*} [NormedAddCommGroup B'] [NormedSpace K B'] [Inner K B'] [AdjointSpace K B']

/-- The entry in front joins the first component: `(y, (a, b)) ↦ ((y, a), b)`. -/
theorem pushL : Reassoc K (fun yab : Y × (A × B) => ((yab.1, yab.2.1), yab.2.2))
    (fun yab : (Y × A) × B => (yab.1.1, (yab.1.2, yab.2))) where
  left_inv _ := rfl
  right_inv _ := rfl
  clm := by fun_prop
  clm' := by fun_prop
  adj := ⟨fun x z => (add_assoc (inner K z.1.1 x.1) (inner K z.1.2 x.2.1) (inner K z.2 x.2.2)).symm⟩

/-- The entry in front joins the second component: `(y, (a, b)) ↦ (a, (y, b))`. -/
theorem pushR : Reassoc K (fun yab : Y × (A × B) => (yab.2.1, (yab.1, yab.2.2)))
    (fun ayb : A × (Y × B) => (ayb.2.1, (ayb.1, ayb.2.2))) where
  left_inv _ := rfl
  right_inv _ := rfl
  clm := by fun_prop
  clm' := by fun_prop
  adj := ⟨fun x z =>
    add_left_comm (inner K z.2.1 x.1) (inner K z.1 x.2.1) (inner K z.2.2 x.2.2)⟩

/-- Inside the first component. -/
theorem mapL {r : A → A'} {r' : A' → A} (h : Reassoc K r r') :
    Reassoc K (fun ab : A × B => (r ab.1, ab.2)) (fun ab : A' × B => (r' ab.1, ab.2)) where
  left_inv ab := Prod.ext (h.left_inv ab.1) rfl
  right_inv ab := Prod.ext (h.right_inv ab.1) rfl
  clm := by have := h.clm; fun_prop
  clm' := by have := h.clm'; fun_prop
  adj := ⟨fun x z => congrArg (· + inner K z.2 x.2) (h.adj.adjoint_inner_left x.1 z.1)⟩

/-- Inside the second component. -/
theorem mapR {r : B → B'} {r' : B' → B} (h : Reassoc K r r') :
    Reassoc K (fun ab : A × B => (ab.1, r ab.2)) (fun ab : A × B' => (ab.1, r' ab.2)) where
  left_inv ab := Prod.ext rfl (h.left_inv ab.2)
  right_inv ab := Prod.ext rfl (h.right_inv ab.2)
  clm := by have := h.clm; fun_prop
  clm' := by have := h.clm'; fun_prop
  adj := ⟨fun x z => congrArg (inner K z.1 x.1 + ·) (h.adj.adjoint_inner_left x.2 z.2)⟩

/-- In sequence. -/
theorem comp {r : A → A'} {r' : A' → A} (h : Reassoc K r r') {t : A' → B} {t' : B → A'}
    (h' : Reassoc K t t') : Reassoc K (fun x => t (r x)) (fun z => r' (t' z)) where
  left_inv x := by rw [h'.left_inv, h.left_inv]
  right_inv z := by rw [h.right_inv, h'.right_inv]
  clm := IsContinuousLinearMap.comp_rule r h.clm t h'.clm
  clm' := IsContinuousLinearMap.comp_rule t' h'.clm' r' h.clm'
  adj := HasAdjoint.comp h'.adj h.adj

end Reassoc

namespace Decomposition

variable
  {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
  {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [Inner K X₂] [AdjointSpace K X₂]

/-- The live part of a decomposition re-bracketed. -/
theorem mapLive {X₁' : Type*} [NormedAddCommGroup X₁'] [NormedSpace K X₁'] [Inner K X₁'] [AdjointSpace K X₁']
    {p₁ : X → X₁} {p₂ : X → X₂} {q : X₁ → X₂ → X} (h : Decomposition K p₁ p₂ q)
    {r : X₁ → X₁'} {r' : X₁' → X₁} (hr : Reassoc K r r') :
    Decomposition K (fun x => r (p₁ x)) p₂ (fun a b => q (r' a) b) where
  mk_proj x := by rw [hr.left_inv, h.mk_proj]
  proj₁_mk a b := by rw [h.proj₁_mk, hr.right_inv]
  proj₂_mk a b := h.proj₂_mk (r' a) b
  p₁_clm := IsContinuousLinearMap.comp_rule p₁ h.p₁_clm r hr.clm
  p₂_clm := h.p₂_clm
  q_clm := by
    have := hr.clm'
    exact IsContinuousLinearMap.comp_rule (fun ab : X₁' × X₂ => (r' ab.1, ab.2)) (by fun_prop)
      (fun ab : X₁ × X₂ => q ab.1 ab.2) h.q_clm
  adj₁ := HasAdjoint.comp hr.adj h.adj₁

/-- A part of the live part of a decomposition is a part of the whole: the step of a lens along a
field of a structure (`Lens.step.<proj>`, `Fwd.lensOfChains`). -/
theorem _root_.NumLeanAD.Lens.comp
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [Inner K X₂] [AdjointSpace K X₂]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [Inner K W] [AdjointSpace K W]
    {p₁ : X → X₁} {p₂ : X → X₂} {q : X₁ → X₂ → X} (hD : Decomposition K p₁ p₂ q)
    {g : X₁ → W} {s : W → X₁ → X₁} (h : Lens K g s) :
    Lens K (fun x => g (p₁ x)) (fun a x => q (s a (p₁ x)) (p₂ x)) where
  set_get x := by simp only [h.set_get, hD.mk_proj]
  get_clm := IsContinuousLinearMap.comp_rule p₁ hD.p₁_clm g h.get_clm
  set_clm := by
    have hp₁ := hD.p₁_clm
    have hp₂ := hD.p₂_clm
    have hs := h.set_clm
    have hq := hD.q_clm
    exact IsContinuousLinearMap.comp_rule
      (fun ax : W × X => (s ax.1 (p₁ ax.2), p₂ ax.2))
      (IsContinuousLinearMap.prod_mk_rule _
        (IsContinuousLinearMap.comp_rule (fun ax : W × X => (ax.1, p₁ ax.2))
          (IsContinuousLinearMap.prod_mk_rule _ (by fun_prop) _
            (IsContinuousLinearMap.comp_rule (fun ax : W × X => ax.2) (by fun_prop) p₁ hp₁))
          (fun ax : W × X₁ => s ax.1 ax.2) hs)
        _ (IsContinuousLinearMap.comp_rule (fun ax : W × X => ax.2) (by fun_prop) p₂ hp₂))
      (fun ab : X₁ × X₂ => q ab.1 ab.2) hq
  adj := by
    have e₁ : p₁ 0 = 0 := (hD.p₁_clm.linear.mk' p₁).map_zero
    have e₂ : p₂ 0 = 0 := (hD.p₂_clm.linear.mk' p₂).map_zero
    refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.comp h.adj hD.adj₁) ?_
    funext a
    simp only [e₁, e₂]

end Decomposition

/-- A part of a part is a part: the step of a lens along a field whose own lens is `hO`
(`Lens.step.<proj>`, what `derive_ad_structure` generates). -/
theorem Lens.compose
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [Inner K W] [AdjointSpace K W]
    {G : X → X₁} {S : X₁ → X → X} (hO : Lens K G S)
    {g : X₁ → W} {s : W → X₁ → X₁} (h : Lens K g s) :
    Lens K (fun x => g (G x)) (fun a x => S (s a (G x)) x) where
  set_get x := by simp only [h.set_get, hO.set_get]
  get_clm := IsContinuousLinearMap.comp_rule G hO.get_clm g h.get_clm
  set_clm := by
    have hG := hO.get_clm
    have hs := h.set_clm
    have hS := hO.set_clm
    exact IsContinuousLinearMap.comp_rule
      (fun ax : W × X => (s ax.1 (G ax.2), ax.2))
      (IsContinuousLinearMap.prod_mk_rule _
        (IsContinuousLinearMap.comp_rule (fun ax : W × X => (ax.1, G ax.2))
          (IsContinuousLinearMap.prod_mk_rule _ (by fun_prop) _
            (IsContinuousLinearMap.comp_rule (fun ax : W × X => ax.2) (by fun_prop) G hG))
          (fun ax : W × X₁ => s ax.1 ax.2) hs)
        _ (by fun_prop))
      (fun ax : X₁ × X => S ax.1 ax.2) hS
  adj := by
    have e : G 0 = 0 := (hO.get_clm.linear.mk' G).map_zero
    refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.comp h.adj hO.adj) ?_
    funext a
    simp only [e]

alias Lens.step.Prod.fst := Lens.fst
alias Lens.step.Prod.snd := Lens.snd

end NumLeanAD

open NumLeanAD ComplexConjugate
open NumLean (AdjointSpace HasAdjoint hasAdjoint_id)

set_option linter.unusedVariables false

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [Inner K Z] [AdjointSpace K Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [Inner K W] [AdjointSpace K W]

/-- `g` on the live part `p₁ x` of an orthogonal split of the domain (`Decomposition K p₁ p₂ q`):
the update lands on that part of the cotangent, the dead part `p₂ dx` passes through, and `q`
reassembles them. The engine applies a `simple` rule whose argument is a projection chain of its
variable at the component and wraps it along the chain (`Fwd.restrictPieces`), so that a read of
one entry of a tensor in a pair writes one entry of its cotangent; `restrict.<proj>` (`restrict.Prod.fst`, …)
are the steps of a chain. -/
theorem NumLeanAD.HasRevFDerivUpdate.restrict
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [Inner K X₂] [AdjointSpace K X₂]
    {p₁ : X → X₁} {p₂ : X → X₂} {q : X₁ → X₂ → X}
    (hD : Decomposition K p₁ p₂ q) (g : X₁ → Z) {g'} (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => g (p₁ x))
      (fun x =>
        let' (z, dg) := g' (p₁ x)
        (z, fun dz dx => q (dg dz (p₁ dx)) (p₂ dx))) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  let P : X →L[K] X₁ := { toLinearMap := hD.p₁_clm.linear.mk' p₁, cont := hD.p₁_clm.cont }
  refine ⟨fun x => hgv (p₁ x), fun x => (dg (p₁ x)).comp P,
    fun x => (hgd (p₁ x)).comp x P.hasFDerivAt, fun x => ?_, fun x => ?_, fun x dz dx => ?_⟩
  · exact
      { toLinearMap :=
          { toFun := fun dz => q (dg' (p₁ x) dz) 0
            map_add' := fun a b => by
              rw [(dg' (p₁ x)).map_add, ← hD.q_add, add_zero]
            map_smul' := fun c a => by
              rw [(dg' (p₁ x)).map_smul]
              have := hD.q_clm.linear.map_smul c (dg' (p₁ x) a, 0)
              simpa using this }
        cont := hD.q_clm.cont.comp ((dg' (p₁ x)).continuous.prodMk continuous_const) }
  · exact HasAdjoint.comp (hga (p₁ x)) hD.adj₁
  · show q ((g' (p₁ x)).2 dz (p₁ dx)) (p₂ dx) = dx + q (dg' (p₁ x) dz) 0
    rw [hgu, ← add_zero (p₂ dx), hD.q_add, hD.mk_proj]

/-- `g` on the part `get x` of a lens: the accumulating pullback updates that part of the
cotangent, `set (dg dz (get dx)) dx` (the update bound once: `set` reads each entry), and the
rest passes through. With the lens of several
disjoint projection chains, a primitive with several named arguments accumulates into their
components in place (E17); `restrict` is the special case of one component. -/
theorem NumLeanAD.HasRevFDerivUpdate.restrictLens
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
    {get : X → X₁} {set : X₁ → X → X}
    (hL : Lens K get set) (g : X₁ → Z) {g'} (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => g (get x))
      (fun x =>
        let' (z, dg) := g' (get x)
        (z, fun dz dx =>
          let da := dg dz (get dx)
          set da dx)) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  let P : X →L[K] X₁ := { toLinearMap := hL.get_clm.linear.mk' get, cont := hL.get_clm.cont }
  refine ⟨fun x => hgv (get x), fun x => (dg (get x)).comp P,
    fun x => (hgd (get x)).comp x P.hasFDerivAt, fun x => ?_, fun x => ?_, fun x dz dx => ?_⟩
  · exact
      { toLinearMap :=
          { toFun := fun dz => set (dg' (get x) dz) 0
            map_add' := fun a b => by
              rw [(dg' (get x)).map_add, ← hL.set_add, add_zero]
            map_smul' := fun c a => by
              rw [(dg' (get x)).map_smul]
              have := hL.set_clm.linear.map_smul c (dg' (get x) a, 0)
              simpa using this }
        cont := hL.set_clm.cont.comp ((dg' (get x)).continuous.prodMk continuous_const) }
  · exact HasAdjoint.comp (hga (get x)) hL.adj
  · show set ((g' (get x)).2 dz (get dx)) dx = dx + set (dg' (get x) dz) 0
    rw [hgu, ← add_zero dx, hL.set_add, add_zero, hL.set_get]

/-- Proves `Lens K get set` for a lens of projection chains (`Lens`): `set_get` by `rfl`, the
linearity by `fun_prop`, the adjoint by unfolding the inner products of the pairs. -/
macro "lens_prove" : tactic => `(tactic| exact
  { set_get := fun _ => rfl
    get_clm := by fun_prop
    set_clm := by fun_prop
    adj := ⟨fun _ _ => by
      simp only [NumLean.inner_prod_def, Prod.fst_zero, Prod.snd_zero, AdjointSpace.inner_zero_left,
        AdjointSpace.inner_zero_right, add_zero, zero_add]
      try ac_rfl⟩ })

/-- `g` on the first component of a pair: `restrict` at `Decomposition.fst`. -/
theorem NumLeanAD.HasRevFDerivUpdate.restrict.Prod.fst (g : X → Z) {g'}
    (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K
      (fun xy : X×Y => g xy.1)
      (fun xy =>
        let' (z, dg) := g' xy.1
        (z, fun dz dxy => (dg dz dxy.1, dxy.2))) :=
  HasRevFDerivUpdate.restrict Decomposition.fst g hg

/-- `g` on the second component of a pair: `restrict` at `Decomposition.snd`. -/
theorem NumLeanAD.HasRevFDerivUpdate.restrict.Prod.snd (g : Y → Z) {g'}
    (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K
      (fun xy : X×Y => g xy.2)
      (fun xy =>
        let' (z, dg) := g' xy.2
        (z, fun dz dxy => (dxy.1, dg dz dxy.2))) :=
  HasRevFDerivUpdate.restrict Decomposition.snd g hg
