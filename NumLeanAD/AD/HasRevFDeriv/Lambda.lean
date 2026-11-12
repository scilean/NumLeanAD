module

public import NumLeanAD.AD.HasRevFDeriv.Basic
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The lambda-calculus rules of reverse mode

`id`, `const`, `comp`, `let`, `letIn`, `pi`, `proj` (with `Decomposition`, its hypothesis) for both
relations; `Prod.mk`, `Prod.fst`, `Prod.snd` and the restrictions to a component of a pair.
-/

@[expose] public section

namespace NumLeanAD

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [AdjointSpace K Z]

----------------------------------------------------------------------------------------------------
-- Decompositions: the hypothesis of the `proj_rule`s ---------------------------------------------
----------------------------------------------------------------------------------------------------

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
structure Lens {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    (get : X → X₁) (set : X₁ → X → X) : Prop where
  set_get : ∀ x, set (get x) x = x
  get_clm : IsContinuousLinearMap K get
  set_clm : IsContinuousLinearMap K (fun ax : X₁ × X => set ax.1 ax.2)
  adj : HasAdjoint K get (fun a => set a 0)

/-- `set` is additive in the part and the whole together. -/
theorem Lens.set_add {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    {get : X → X₁} {set : X₁ → X → X} (h : Lens K get set) (a a' : X₁) (x x' : X) :
    set (a + a') (x + x') = set a x + set a' x' :=
  h.set_clm.linear.map_add (a, x) (a', x')

/-- The inner product of a pair, componentwise (`rfl`; `prod_inner_apply'` is stated at a local
instance): what `lens_prove` unfolds. -/
theorem Lens.inner_prod_eq (x y : X × Y) : inner K x y = inner K x.1 y.1 + inner K x.2 y.2 := rfl

namespace Lens

/-- The whole space as its own part. -/
theorem self (K : Type*) [RCLike K] (X : Type*) [NormedAddCommGroup X] [NormedSpace K X]
    [AdjointSpace K X] : Lens K (fun x : X => x) (fun a _ => a) where
  set_get _ := rfl
  get_clm := by fun_prop
  set_clm := by fun_prop
  adj := ⟨fun _ _ => rfl⟩

/-- A part of the first component of a pair. -/
theorem fst {K : Type*} [RCLike K]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [AdjointSpace K X]
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    {g : X → X₁} {s : X₁ → X → X} (h : Lens K g s)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace K Y] [AdjointSpace K Y] :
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
    rw [h.adj.adjoint_inner_left, inner_zero_left', add_zero]⟩

/-- A part of the second component of a pair. -/
theorem snd {K : Type*} [RCLike K]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [AdjointSpace K X]
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    {g : X → X₁} {s : X₁ → X → X} (h : Lens K g s)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace K Y] [AdjointSpace K Y] :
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
    rw [h.adj.adjoint_inner_left, inner_zero_left', zero_add]⟩

/-- Two lenses with disjoint parts (`hd`: setting the second part leaves the first; `rfl` for two
disjoint projection chains) as one, their parts paired. -/
theorem pair {K : Type*} [RCLike K]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [AdjointSpace K X]
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [AdjointSpace K X₂]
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
    rw [hs, inner_add_left', h₁.adj.adjoint_inner_left, h₂.adj.adjoint_inner_left]⟩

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
    {Y₁ : Type*} [NormedAddCommGroup Y₁] [NormedSpace K Y₁] [AdjointSpace K Y₁]
    {Y₂ : Type*} [NormedAddCommGroup Y₂] [NormedSpace K Y₂] [AdjointSpace K Y₂]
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
structure Reassoc {X' : Type*} [NormedAddCommGroup X'] [NormedSpace K X'] [AdjointSpace K X']
    (r : X → X') (r' : X' → X) : Prop where
  left_inv : ∀ x, r' (r x) = x
  right_inv : ∀ a, r (r' a) = a
  clm : IsContinuousLinearMap K r
  clm' : IsContinuousLinearMap K r'
  adj : HasAdjoint K r r'

namespace Reassoc

variable
  {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [AdjointSpace K A]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace K B] [AdjointSpace K B]
  {A' : Type*} [NormedAddCommGroup A'] [NormedSpace K A'] [AdjointSpace K A']
  {B' : Type*} [NormedAddCommGroup B'] [NormedSpace K B'] [AdjointSpace K B']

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
  {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
  {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [AdjointSpace K X₂]

/-- The live part of a decomposition re-bracketed. -/
theorem mapLive {X₁' : Type*} [NormedAddCommGroup X₁'] [NormedSpace K X₁'] [AdjointSpace K X₁']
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
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [AdjointSpace K X₂]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [AdjointSpace K W]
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
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [AdjointSpace K W]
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

/-- `⟪x, y⟫[K]`: the inner product of `x` and `y` over the scalar `K`, `@inner K _ _ x y`. -/
macro "⟪" x:term ", " y:term "⟫[" K:term "]" : term => `(@Inner.inner $K _ _ $x $y)
open ComplexConjugate

set_option linter.unusedVariables false

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [AdjointSpace K Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [AdjointSpace K W]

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

/-- `g` on the live part `p₁ x` of an orthogonal split of the domain (`Decomposition K p₁ p₂ q`):
the update lands on that part of the cotangent, the dead part `p₂ dx` passes through, and `q`
reassembles them. The engine applies a `simple` rule whose argument is a projection chain of its
variable at the component and wraps it along the chain (`Fwd.restrictPieces`), so that a read of
one entry of a tensor in a pair writes one entry of its cotangent; `restrict.<proj>` (`restrict.Prod.fst`, …)
are the steps of a chain. -/
theorem NumLeanAD.HasRevFDerivUpdate.restrict
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [AdjointSpace K X₂]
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
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [AdjointSpace K X₁]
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
      simp only [NumLeanAD.Lens.inner_prod_eq, Prod.fst_zero, Prod.snd_zero, inner_zero_left',
        inner_zero_right', add_zero, zero_add]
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
