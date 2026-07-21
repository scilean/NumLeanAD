import NumLean.Mathlib.Calculus.TDeriv
import NumLeanAD.Mathlib.FiberedAddTorsor.Pi
import NumLeanAD.Mathlib.AdjointSpace.Adjoint
import NumLean.Data.Tensor

namespace NumLean

open Filter
open FiberedAddTorsor
open scoped Topology

variable (K I : Type) in
structure HasRevDeriv
    {TX TY X Y : Type*} {nI nTX nTY}
    [VectorType Ks K] [IndexType I nI]
    [HasFlatRepr TX Ks nTX] [HasDefaultFlatRepr TX Ks] [Inhabited TX]
    [HasFlatRepr TY Ks nTY] [HasDefaultFlatRepr TY Ks]
    [RCLike K] [TensorRingOps Ks K]
    [NormedAddCommGroup TX] [NormedSpace K TX] [AdjointSpace K TX] [CompleteSpace TX]
    [NormedAddCommGroup TY] [NormedSpace K TY] [AdjointSpace K TY] [CompleteSpace TY]
    [TopologicalSpace X] [TopologicalSpace Y]
    [FiberedAddTorsor TX X] [FiberedAddTorsor TY Y]
    (f : X → Y) (x : X) (y : Y) (x₀ : X) (ydf' : Y × (TY^[I] → TX^[I] → TX^[I])) : Prop where
  deriv : ∃ f' : TX →L[K] TY,
    HasTDerivAt f f' x₀ ∧
    y = f x ∧
    ydf' = (f x₀, fun (dy : TY^[I]) (dx : TX^[I]) =>
      (dx + ⊞ (i : I) => _root_.adjoint K f' dy[i]))
