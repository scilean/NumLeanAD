import NumLeanAD.AD.TorsorCompatibility

namespace NumLean.TorsorCompatibilityTest

open FiberedAddTorsor

section StandardProduct

variable {G H : Type*} [AddGroup G] [AddGroup H]

private abbrev selfTorsor : FiberedAddTorsor (G × H) (G × H) :=
  @NumLean.instFiberedAddTorsor (G × H) Prod.instAddGroup

private abbrev productTorsor : FiberedAddTorsor (G × H) (G × H) :=
  @FiberedAddTorsor.instProd G H _ _ G H
    (@NumLean.instFiberedAddTorsor G _) (@NumLean.instFiberedAddTorsor H _)

example (g p : G × H) :
    selfTorsor.toAddAction.toVAdd.vadd g p = productTorsor.toAddAction.toVAdd.vadd g p := rfl

example (p q : G × H) :
    selfTorsor.toVSub.vsub p q = productTorsor.toVSub.vsub p q := rfl

example (p q : G × H) : selfTorsor.fiber p q ↔ productTorsor.fiber p q :=
  compatible_standardSelf_prod.fiber_iff p q

-- The data records do not reduce to one another; compatibility is an explicit law.
#guard_msgs (drop error) in
#check (rfl : selfTorsor = productTorsor)

end StandardProduct

section DerivativeTransport

private abbrev selfR2 : FiberedAddTorsor (ℝ × ℝ) (ℝ × ℝ) :=
  @NumLean.instFiberedAddTorsor (ℝ × ℝ) Prod.instAddGroup

private abbrev productR2 : FiberedAddTorsor (ℝ × ℝ) (ℝ × ℝ) :=
  @FiberedAddTorsor.instProd ℝ ℝ _ _ ℝ ℝ
    (@NumLean.instFiberedAddTorsor ℝ _) (@NumLean.instFiberedAddTorsor ℝ _)

example (f : ℝ × ℝ → ℝ) (f' : (ℝ × ℝ) →L[ℝ] ℝ) (x : ℝ × ℝ) :
    @HasTDerivAt ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) ℝ _ _ _ _ _ _ selfR2 inferInstance f f' x ↔
      @HasTDerivAt ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) ℝ _ _ _ _ _ _ productR2 inferInstance f f' x :=
  hasTDerivAt_iff_of_compatible selfR2 productR2 inferInstance inferInstance
    compatible_standardSelf_prod (Compatible.refl inferInstance) f f' x

example (f : ℝ × ℝ → ℝ) (f' : (ℝ × ℝ) →L[ℝ] ℝ) (x : ℝ × ℝ) :
    @HasTDerivAt ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) ℝ _ _ _ _ _ _ selfR2 inferInstance f f' x ↔
      @HasTDerivAt ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) ℝ _ _ _ _ _ _ productR2 inferInstance f f' x :=
  hasTDerivAt_iff_of_vaddCompatible selfR2 productR2 inferInstance
    compatible_standardSelf_prod.toVAddCompatible f f' x

example (f : ℝ × ℝ → ℝ) (x dx : ℝ × ℝ) (y dy : ℝ) :
    @HasFwdDeriv ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) ℝ _ _ _ _ _ _ _ selfR2 inferInstance
        f x y (x, dx) (y, dy) ↔
      @HasFwdDeriv ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) ℝ _ _ _ _ _ _ _ productR2 inferInstance
        f x y (x, dx) (y, dy) :=
  hasFwdDeriv_iff_of_compatible selfR2 productR2 inferInstance inferInstance
    compatible_standardSelf_prod (Compatible.refl inferInstance) f x y (x, dx) (y, dy)

example (f : ℝ × ℝ → ℝ) (x dx : ℝ × ℝ) (y dy : ℝ) :
    @HasFwdDeriv ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) ℝ _ _ _ _ _ _ _ selfR2 inferInstance
        f x y (x, dx) (y, dy) ↔
      @HasFwdDeriv ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) ℝ _ _ _ _ _ _ _ productR2 inferInstance
        f x y (x, dx) (y, dy) :=
  hasFwdDeriv_iff_of_vaddCompatible selfR2 productR2 inferInstance
    compatible_standardSelf_prod.toVAddCompatible f x y (x, dx) (y, dy)

end DerivativeTransport

end NumLean.TorsorCompatibilityTest
