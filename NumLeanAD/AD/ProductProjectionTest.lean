import NumLeanAD.AD.ProductProjection

namespace NumLean.ProductProjectionTest

open FiberedAddTorsor

noncomputable section

abbrev R : ProductSpace ℝ := ProductSpace.of ℝ ℝ

example (x : ℝ) : (ProductProjection.id R).primal x = x := rfl
example (x : ℝ × ℝ) : (ProductProjection.fst R R).primal x = x.1 := rfl
example (x : ℝ × ℝ) : (ProductProjection.snd R R).primal x = x.2 := rfl

def sparse : ProductProjection ℝ (R.prod (R.prod R)) (R.prod R) :=
  .prodMk (.fst R (R.prod R)) (.comp (.snd R R) (.snd R (R.prod R)))

example (x : ℝ × (ℝ × ℝ)) : sparse.primal x = (x.1, x.2.2) := rfl
example (dx : ℝ × (ℝ × ℝ)) : sparse.tangent dx = (dx.1, dx.2.2) := rfl
example (x : ℝ × (ℝ × ℝ)) : HasTDerivAt sparse.primal sparse.tangent x :=
  sparse.hasTDerivAt x

abbrev DeepR : ProductSpace ℝ := R.prod (R.prod (R.prod (R.prod R)))

example (x : ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) :
    (ProductProjection.fst R (R.prod (R.prod (R.prod R)))).primal x = x.1 := rfl

example : DeepR.fiberedAddTorsor =
    @FiberedAddTorsor.instProd ℝ (ℝ × (ℝ × (ℝ × ℝ)))
      R.normedAddCommGroup.toAddGroup
      (R.prod (R.prod (R.prod R))).normedAddCommGroup.toAddGroup ℝ
      (ℝ × (ℝ × (ℝ × ℝ))) R.fiberedAddTorsor
      (R.prod (R.prod (R.prod R))).fiberedAddTorsor := rfl

theorem bridgeFst (a b da db : ℝ) :
    HasFwdDeriv ℝ (Prod.fst : ℝ × ℝ → ℝ) (a, b) a
      ((a, b), (da, db)) (a, da) :=
  hasFwdDeriv_productProjection (ProductProjection.fst R R)
    (hasFwdDeriv_id (𝕜 := ℝ) a (a, da)) rfl rfl

theorem bridgeSparse (a b c da db dc : ℝ) :
    HasFwdDeriv ℝ (fun x : ℝ × (ℝ × ℝ) => (x.1, x.2.2)) (a, b, c) (a, c)
      ((a, b, c), (da, db, dc)) ((a, c), (da, dc)) :=
  hasFwdDeriv_productProjection sparse
    (hasFwdDeriv_id (𝕜 := ℝ) (a, c) ((a, c), (da, dc))) rfl rfl

open Lean Meta in
run_meta do
  let value ← match ← getConstInfo ``bridgeFst with
    | .thmInfo info => pure info.value
    | _ => throwError "bridgeFst is not a theorem"
  let rec stripBinders : Expr → Expr
    | .lam _ _ body _ => stripBinders body
    | .letE _ _ _ body _ => stripBinders body
    | e => e
  let root := (stripBinders value).getAppFn
  unless root.isConstOf ``hasFwdDeriv_productProjection do
    throwError "bridgeFst proof is not rooted at the generic product-projection bridge"
  let nested ← match ← getConstInfo ``bridgeSparse with
    | .thmInfo info => pure info.value
    | _ => throwError "bridgeSparse is not a theorem"
  unless (stripBinders nested).getAppFn.isConstOf ``hasFwdDeriv_productProjection do
    throwError "nested bridge proof is not rooted at the generic product-projection bridge"

def leftAssociated : ProductProjection ℝ ((R.prod R).prod R) (R.prod R) :=
  .prodMk (.comp (.snd R R) (.fst (R.prod R) R)) (.snd (R.prod R) R)

example (x : (ℝ × ℝ) × ℝ) : leftAssociated.primal x = (x.1.2, x.2) := rfl

section ArbitraryScalar
universe w
variable {𝕜 : Type w} [NontriviallyNormedField 𝕜]
abbrev K : ProductSpace.{w, w, w} 𝕜 := ProductSpace.of 𝕜 𝕜

def generic : ProductProjection 𝕜 (K.prod (K.prod K)) (K.prod K) :=
  ProductProjection.prodMk
    (ProductProjection.fst (𝕜 := 𝕜) K (K.prod K))
    (ProductProjection.comp
      (ProductProjection.fst (𝕜 := 𝕜) K K)
      (ProductProjection.snd (𝕜 := 𝕜) K (K.prod K)))

example (x : 𝕜 × (𝕜 × 𝕜)) : generic.primal x = (x.1, x.2.1) := rfl
end ArbitraryScalar

section DistinctUniverses

abbrev HighPoint := ULift.{1, 0} ℝ

local instance : VAdd ℝ HighPoint := ⟨fun dx x => ⟨dx + x.down⟩⟩
local instance : VSub ℝ HighPoint := ⟨fun x y => x.down - y.down⟩
local instance : AddAction ℝ HighPoint where
  zero_vadd x := by
    cases x
    apply ULift.ext
    exact zero_add _
  add_vadd dx dy x := by
    cases x
    apply ULift.ext
    exact add_assoc dx dy _

local instance : FiberedAddTorsor ℝ HighPoint where
  fiber _ _ := True
  fiber_equiv := by constructor <;> simp
  vsub_vadd' x y _ := by
    cases x
    cases y
    apply ULift.ext
    exact sub_add_cancel _ _
  vadd_vsub' dx x := by
    cases x
    exact add_sub_cancel_right dx _
  vadd_fiber _ _ := trivial

local instance : TopologicalFiberedAddTorsor ℝ HighPoint where
  continuous_vadd := by
    exact continuous_uliftUp.comp
      (continuous_fst.add (continuous_uliftDown.comp continuous_snd))
  continuous_vsub := by
    exact (continuous_uliftDown.comp continuous_fst).sub
      (continuous_uliftDown.comp continuous_snd)
  eventually_fiber_nhds _ := by simp [FiberedAddTorsor.fiber]

abbrev High : ProductSpace.{0, 1, 0} ℝ := ProductSpace.of ℝ HighPoint

example : High.Point = HighPoint := rfl
example : High.Tangent = ℝ := rfl
example (x : HighPoint × HighPoint) :
    (ProductProjection.fst High High).primal x = x.1 := rfl
example (dx : ℝ × ℝ) :
    (ProductProjection.fst High High).tangent dx = dx.1 := rfl
example (x : HighPoint × HighPoint) :
    HasTDerivAt (ProductProjection.fst High High).primal
      (ProductProjection.fst High High).tangent x :=
  (ProductProjection.fst High High).hasTDerivAt x

example (x : HighPoint × ℝ) :
    (ProductProjection.snd High R).primal x = x.2 := rfl
example (x : HighPoint × ℝ) :
    HasTDerivAt (ProductProjection.snd High R).primal
      (ProductProjection.snd High R).tangent x :=
  (ProductProjection.snd High R).hasTDerivAt x

end DistinctUniverses

section AbstractLeaves
universe u v w
variable {𝕜 : Type u} {TA TB TC : Type w} {A B C : Type v}
variable [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup TA] [NormedSpace 𝕜 TA]
variable [NormedAddCommGroup TB] [NormedSpace 𝕜 TB]
variable [NormedAddCommGroup TC] [NormedSpace 𝕜 TC]
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
variable [TopologicalFiberedAddTorsor TA A] [TopologicalFiberedAddTorsor TB B]
variable [TopologicalFiberedAddTorsor TC C]

def abstractSnd : ProductProjection 𝕜
    ((ProductSpace.of (𝕜 := 𝕜) TA A).prod (ProductSpace.of (𝕜 := 𝕜) TB B))
    (ProductSpace.of (𝕜 := 𝕜) TB B) :=
  ProductProjection.snd (𝕜 := 𝕜)
    (ProductSpace.of (𝕜 := 𝕜) TA A) (ProductSpace.of (𝕜 := 𝕜) TB B)

example (x : A × B) : ProductProjection.primal (𝕜 := 𝕜)
    (abstractSnd (TA := TA) (TB := TB) (A := A) (B := B)) x = x.2 := rfl
example (dx : TA × TB) : ProductProjection.tangent (𝕜 := 𝕜)
    (abstractSnd (TA := TA) (TB := TB) (A := A) (B := B)) dx = dx.2 := rfl
example (x : A × B) :
    HasTDerivAt (ProductProjection.primal (𝕜 := 𝕜)
        (abstractSnd (TA := TA) (TB := TB) (A := A) (B := B)))
      (ProductProjection.tangent (𝕜 := 𝕜)
        (abstractSnd (TA := TA) (TB := TB) (A := A) (B := B))) x :=
  ProductProjection.hasTDerivAt (𝕜 := 𝕜)
    (abstractSnd (TA := TA) (TB := TB) (A := A) (B := B)) x

def abstractDeep : ProductProjection 𝕜
    (((ProductSpace.of (𝕜 := 𝕜) TA A).prod (ProductSpace.of (𝕜 := 𝕜) TB B)).prod
      (ProductSpace.of (𝕜 := 𝕜) TC C))
    ((ProductSpace.of (𝕜 := 𝕜) TB B).prod (ProductSpace.of (𝕜 := 𝕜) TC C)) :=
  .prodMk
    (.comp (.snd _ _) (.fst _ _))
    (.snd _ _)

example (x : (A × B) × C) : ProductProjection.primal (𝕜 := 𝕜)
    (abstractDeep (TA := TA) (TB := TB) (TC := TC) (A := A) (B := B) (C := C)) x =
      (x.1.2, x.2) := rfl
example (dx : (TA × TB) × TC) : ProductProjection.tangent (𝕜 := 𝕜)
    (abstractDeep (TA := TA) (TB := TB) (TC := TC) (A := A) (B := B) (C := C)) dx =
      (dx.1.2, dx.2) := rfl
end AbstractLeaves

section ExactInstances

private abbrev twistedVAdd : VAdd ℝ ℝ := ⟨fun dx x => x - dx⟩
private abbrev twistedVSub : VSub ℝ ℝ := ⟨fun x y => y - x⟩

private abbrev twistedAddSemigroupAction :
    @AddSemigroupAction ℝ ℝ Real.instAddSemigroup := by
  letI : VAdd ℝ ℝ := twistedVAdd
  exact { add_vadd := by intro dx dy x; change x - (dx + dy) = (x - dy) - dx; ring }

private abbrev twistedAddAction : @AddAction ℝ ℝ Real.instAddMonoid := by
  letI : VAdd ℝ ℝ := twistedVAdd
  letI : AddSemigroupAction ℝ ℝ := twistedAddSemigroupAction
  exact { zero_vadd := by intro x; change x - 0 = x; ring }

private abbrev twistedTorsor : @FiberedAddTorsor ℝ ℝ Real.instAddGroup := by
  letI : VAdd ℝ ℝ := twistedVAdd
  letI : AddAction ℝ ℝ := twistedAddAction
  letI : VSub ℝ ℝ := twistedVSub
  exact
    { fiber := fun _ _ => True
      fiber_equiv := by constructor <;> simp
      vsub_vadd' := by intros x y _; change y - (y - x) = x; ring
      vadd_vsub' := by intros dx x; change x - (x - dx) = dx; ring
      vadd_fiber := by intros; trivial }

private def twistedLaws : @TopologicalFiberedAddTorsorLaws ℝ ℝ Real.instAddGroup
    inferInstance inferInstance twistedTorsor := by
  letI : FiberedAddTorsor ℝ ℝ := twistedTorsor
  exact
    { continuous_vadd := by
        change Continuous fun gp : ℝ × ℝ => gp.2 - gp.1
        exact continuous_snd.sub continuous_fst
      continuous_vsub := by
        change Continuous fun pp : ℝ × ℝ => pp.2 - pp.1
        exact continuous_snd.sub continuous_fst
      eventually_fiber_nhds := by intro; simp [FiberedAddTorsor.fiber] }

private abbrev Twisted : ProductSpace ℝ :=
  ProductSpace.ofExact ℝ ℝ Real.normedAddCommGroup inferInstance inferInstance
    twistedTorsor twistedLaws

example : Twisted.fiberedAddTorsor = twistedTorsor := rfl
example : (Twisted.prod Twisted).fiberedAddTorsor =
    @FiberedAddTorsor.instProd ℝ ℝ Real.instAddGroup Real.instAddGroup ℝ ℝ
      twistedTorsor twistedTorsor := rfl
example : ((Twisted.prod Twisted).prod Twisted).fiberedAddTorsor =
    @FiberedAddTorsor.instProd (ℝ × ℝ) ℝ
      (Twisted.prod Twisted).normedAddCommGroup.toAddGroup Real.instAddGroup
      (ℝ × ℝ) ℝ (Twisted.prod Twisted).fiberedAddTorsor twistedTorsor := rfl

def twistedSwap : ProductProjection ℝ (Twisted.prod Twisted) (Twisted.prod Twisted) :=
  .prodMk (.snd Twisted Twisted) (.fst Twisted Twisted)

example (x : ℝ × ℝ) : twistedSwap.primal x = (x.2, x.1) := rfl
example (dx : ℝ × ℝ) : twistedSwap.tangent dx = (dx.2, dx.1) := rfl

-- A product formed from canonical leaves is not silently accepted as a product of twisted leaves.
#guard_msgs (drop error) in
#check (rfl : (R.prod R).fiberedAddTorsor =
  (Twisted.prod Twisted).fiberedAddTorsor)

-- Adaptation is explicit: use projections whose source contains the twisted leaves.
example : ProductProjection ℝ (Twisted.prod Twisted) Twisted :=
  ProductProjection.fst Twisted Twisted

private abbrev alternateTopology : TopologicalSpace ℝ :=
  TopologicalSpace.coinduced (fun x : ℝ => -x) inferInstance

private theorem alternateTopology_eq : alternateTopology = (inferInstance : TopologicalSpace ℝ) := by
  apply TopologicalSpace.ext
  funext s
  exact propext (Homeomorph.neg ℝ).isOpen_preimage

private def alternateLaws : @TopologicalFiberedAddTorsorLaws ℝ ℝ Real.instAddGroup
    Real.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
    alternateTopology (inferInstance : FiberedAddTorsor ℝ ℝ) := by
  rw [alternateTopology_eq]
  exact
    { continuous_vadd := FiberedAddTorsor.continuous_vadd
      continuous_vsub := FiberedAddTorsor.continuous_vsub
      eventually_fiber_nhds := FiberedAddTorsor.eventually_fiber_nhds }

private abbrev Alternate : ProductSpace ℝ :=
  ProductSpace.ofExact ℝ ℝ R.normedAddCommGroup R.normedSpace alternateTopology
    R.fiberedAddTorsor alternateLaws

example : Alternate.topologicalSpace = alternateTopology := rfl

private theorem exactOutputId (a da : ℝ) :
    R.HasFwdDeriv Alternate (fun x : ℝ => x) a a (a, da) (a, da) where
  deriv := (hasFwdDeriv_id (𝕜 := ℝ) a (a, da)).deriv

theorem bridgeExactOutput (a b da db : ℝ) :
    (R.prod R).HasFwdDeriv Alternate (Prod.fst : ℝ × ℝ → ℝ) (a, b) a
      ((a, b), (da, db)) (a, da) :=
  hasFwdDeriv_productProjection (TZ := ℝ) (Z := ℝ)
    (ngZ := Alternate.normedAddCommGroup) (nsZ := Alternate.normedSpace)
    (topZ := Alternate.topologicalSpace) (torsorZ := Alternate.fiberedAddTorsor)
    (f := Prod.fst)
    (g := fun x : ℝ => x) (ProductProjection.fst R R)
    (by simpa [ProductProjection.fst] using exactOutputId a da) rfl rfl

-- The bridge's source, projected source, and output structures are theorem arguments.
example (a b da db : ℝ) :
    @hasFwdDeriv_productProjection ℝ inferInstance (R.prod R) R ℝ ℝ
    Alternate.normedAddCommGroup Alternate.normedSpace Alternate.topologicalSpace
    Alternate.fiberedAddTorsor (ProductProjection.fst R R)
    (Prod.fst : ℝ × ℝ → ℝ) (fun x : ℝ => x)
    (a, b) a a ((a, b), (da, db)) (a, da)
    (by simpa [ProductProjection.fst] using exactOutputId a da)
    rfl rfl = bridgeExactOutput a b da db := rfl

end ExactInstances

end

end NumLean.ProductProjectionTest
