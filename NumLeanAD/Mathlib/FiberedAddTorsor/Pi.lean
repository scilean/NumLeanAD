import NumLean.Mathlib.FiberedAddTorsor.Topology


namespace NumLean

open Filter
open scoped Topology
open FiberedAddTorsor

instance {I G P : Type*} [AddGroup G] [FiberedAddTorsor G P] :
    FiberedAddTorsor (I → G) (I → P) where
  vsub p q i := p i -ᵥ q i
  fiber p q := ∀ i, FiberedAddTorsor.fiber (p i) (q i)
  fiber_equiv := by
    constructor
    · intro p i
      exact FiberedAddTorsor.fiber_refl (p i)
    · intro p q hpq i
      exact FiberedAddTorsor.fiber_symm (hpq i)
    · intro p q r hpq hqr i
      exact FiberedAddTorsor.fiber_trans (hpq i) (hqr i)
  vsub_vadd' := by
    intro p q hpq
    funext i
    exact FiberedAddTorsor.vsub_vadd_of_fiber (hpq i)
  vadd_vsub' := by
    intro g p
    funext i
    exact FiberedAddTorsor.vadd_vsub (g i) (p i)
  vadd_fiber := by
    intro g p i
    exact FiberedAddTorsor.fiber_vadd_left (g i) (p i)

@[simp]
theorem fiber_pi {I G P : Type*} [AddGroup G] [FiberedAddTorsor G P]
    (p q : I → P) : fiber p q ↔ ∀ i, fiber (p i) (q i) :=
  Iff.rfl

instance {I G P : Type*} [Finite I] [AddGroup G]
    [TopologicalSpace G] [TopologicalSpace P]
    [TopologicalFiberedAddTorsor G P] :
    TopologicalFiberedAddTorsor (I → G) (I → P) where
  continuous_vadd := by
    apply continuous_pi
    intro i
    exact FiberedAddTorsor.continuous_vadd.comp
      (((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd))
  continuous_vsub := by
    apply continuous_pi
    intro i
    exact FiberedAddTorsor.continuous_vsub.comp
      (((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd))
  eventually_fiber_nhds := by
    intro p
    exact eventually_all.2 fun i =>
      (continuousAt_apply i p).eventually
        (FiberedAddTorsor.eventually_fiber_nhds (G := G) (p i))

end NumLean
