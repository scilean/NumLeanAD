import NumLean.Mathlib.Calculus.TDeriv
import NumLeanAD.Mathlib.FiberedAddTorsor.Pi
import NumLean.Data.Tensor
import NumLean.Data.Scalars
import NumLean.Data.Scalars.Float64

namespace NumLean

open NumLean
open Filter
open FiberedAddTorsor
open scoped Topology

instance : HasDefaultFlatRepr Float Float64Vector where

#check ⊞ (i : Fin 2) => 1.0

variable (K I : Type*) in
structure HasVecFwdDeriv
    {TX TY X Y : Type*} {nI nTX nTY}
    [VectorType Ks K] [IndexType I nI]
    [HasFlatRepr TX Ks nTX] [HasDefaultFlatRepr TX Ks]
    [HasFlatRepr TY Ks nTY] [HasDefaultFlatRepr TY Ks]
    [NontriviallyNormedField K]
    [NormedAddCommGroup TX] [NormedSpace K TX]
    [NormedAddCommGroup TY] [NormedSpace K TY] [Inhabited TY]
    [TopologicalSpace X] [TopologicalSpace Y]
    [FiberedAddTorsor TX X] [FiberedAddTorsor TY Y]
    (f : X → Y) (x : X) (y : Y) (xdx : X × TX^[I]) (ydy : Y × TY^[I]) : Prop where
  deriv : ∃ f' : TX →L[K] TY,
    HasTDerivAt f f' xdx.1 ∧
    y = f x ∧
    ydy = (f xdx.1, (⊞ (i : I) => f' xdx.2[i]))
