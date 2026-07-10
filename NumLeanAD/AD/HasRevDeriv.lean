import NumLean.Mathlib.Calculus.TDeriv
import NumLeanAD.Mathlib.FiberedAddTorsor.Pi
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace NumLean

open Filter
open FiberedAddTorsor
open scoped Topology

variable (𝕜 : Type*) in
structure HasRevDeriv
    {TX TY X Y : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup TX] [InnerProductSpace 𝕜 TX] [CompleteSpace TX]
    [NormedAddCommGroup TY] [InnerProductSpace 𝕜 TY] [CompleteSpace TY]
    [TopologicalSpace X] [TopologicalSpace Y]
    [FiberedAddTorsor TX X] [FiberedAddTorsor TY Y]
    (f : X → Y) (x : X) (y : Y) (x₀ : X) (ydf' : Y × (TY → TX → TX)) : Prop where
  deriv : ∃ f' : TX →L[𝕜] TY,
    HasTDerivAt f f' x₀ ∧
    y = f x ∧
    ydy = (f x₀, fun dy dx => dx + f'.adjoint dy)
