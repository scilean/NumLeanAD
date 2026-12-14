/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasVecFwdFDeriv.Basic
public import NumLeanAD.AD.HasRevFDeriv.Basic

/-!
# Vectorized reverse mode, first form: one forward pass, the pullback per cotangent

`vecRevFDeriv K I f x = (f x, fun dY => ofCols fun i => (∂f x)† (col dY i))`: the value and the
pullback of a batch of cotangents. `vecRevFDeriv_eq_revFDeriv` (by `rfl`) states it through
`revFDeriv`, so `simp only [vecRevFDeriv_eq_revFDeriv, revFDeriv_simproc]` synthesizes it with the
reverse engine: the forward pass (and its closures or tape, `(rules := tape)`) runs once, the
backward pass once per cotangent column. A function with two cotangents per input (`ba`'s
observations) would run one forward pass instead of two; no benchmark uses it.

A batched backward pass (the batch flowing through the pullbacks, `A†` applied to the cotangent
matrix as one `matMul`) needs the reverse engine on a relation with batched cotangents, as the
forward engine runs `HasVecFwdFDeriv`; `docs/design/vectorized.md`.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace adjoint)

open VecTangent

variable
  {K : Type*} [RCLike K] {I : Type*}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {XI : Type*} [BatchOps XI] [SMul K XI] [VecTangent K I X XI]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
  {YI : Type*} [BatchOps YI] [SMul K YI] [VecTangent K I Y YI]

variable (K I) in
/-- The value and the pullback of a batch of cotangents: column `i` of the result the adjoint of
the derivative applied to column `i` of the batch. -/
noncomputable def vecRevFDeriv (f : X → Y) (x : X) : Y × (YI → XI) :=
  (f x, fun dY => ofCols (K := K) (X := X) fun i : I =>
    adjoint K (fun dx => fderiv K f x dx) (col (K := K) (X := Y) dY i))

/-- `vecRevFDeriv` through `revFDeriv`: the forward pass once, its pullback per column. -/
theorem vecRevFDeriv_eq_revFDeriv (f : X → Y) :
    vecRevFDeriv K I (XI := XI) (YI := YI) f =
      fun x =>
        let' (y, df) := revFDeriv K f x
        (y, fun dY => ofCols (K := K) (X := X) fun i : I => df (col (K := K) (X := Y) dY i)) := rfl

/-- The tape form of reverse mode gives a vectorized pullback the same way: the tape once, the
backward pass per column. -/
theorem vecRevFDeriv_of_tape {f : X → Y} {τ : Type*} {fP : X → Y × τ} {fB : τ → Y → X}
    (h : HasRevFDeriv K f (fun x => let' (y, t) := fP x; (y, fB t))) :
    vecRevFDeriv K I (XI := XI) (YI := YI) f =
      fun x =>
        let' (y, t) := fP x
        (y, fun dY => ofCols (K := K) (X := X) fun i : I => fB t (col (K := K) (X := Y) dY i)) := by
  rw [vecRevFDeriv_eq_revFDeriv, revFDeriv_from_hasRevFDeriv h]

end NumLeanAD
