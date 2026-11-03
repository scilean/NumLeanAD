module

import NumLeanADNumLean
meta import NumLean

/-!
# `matVecMul` end to end at `Float64`

`pullbackMatVecMul` is the engine's pullback of `x ↦ ⟪A *ᵥ x, y⟫` (the `dot` and `matVecMul` rules
in sequence), synthesized under the lawful assumptions and freed of them: a program over
`[RealModelOps R Rs]` only, which runs at `Float64`. `pullbackMatVecMulMat` is the pullback of
`A ↦ ⟪A *ᵥ x, y⟫`. The `#eval`s compare the gradients at `Float64` with the exact values
`y *ᵥ A` and `y ⊗ x` and with central finite differences.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal rclikeOfRCOps Float64)
open scoped NumLean
open NumLeanAD

set_option linter.unusedVariables false in
/-- The pullback of `x ↦ ⟪A *ᵥ x, y⟫` at `x`, applied to `dr`: an Ops-tier program. -/
def pullbackMatVecMul {R Rs : Type} [RealModelOps R Rs] {n m : ℕ} (A : R^[n, m]) (y : R^[n])
    (x : R^[m]) (dr : R) : R^[m] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfRCOps R) in
    (revFDeriv R (fun x => (A *ᵥ x).dot y) x).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: `(dr • y) *ᵥ A`. -/
example {R Rs : Type} [RealModelOps R Rs] {n m : ℕ} (A : R^[n, m]) (y : R^[n]) (x : R^[m])
    (dr : R) : pullbackMatVecMul A y x dr = (dr • y) *ᵥ A := rfl

set_option linter.unusedVariables false in
/-- The pullback of `A ↦ ⟪A *ᵥ x, y⟫` at `A`, applied to `dr`. -/
def pullbackMatVecMulMat {R Rs : Type} [RealModelOps R Rs] {n m : ℕ} (x : R^[m]) (y : R^[n])
    (A : R^[n, m]) (dr : R) : R^[n, m] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfRCOps R) in
    (revFDeriv R (fun A => (A *ᵥ x).dot y) A).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: the outer product `(dr • y) ⊗ x`. -/
example {R Rs : Type} [RealModelOps R Rs] {n m : ℕ} (x : R^[m]) (y : R^[n]) (A : R^[n, m])
    (dr : R) :
    pullbackMatVecMulMat x y A dr = Tensor.ofFn fun ij : Fin n × Fin m => (dr • y)[ij.1] * x[ij.2] :=
  rfl

/-- The programs are the pullbacks: the same synthesis as theorems at the lawful tier. -/
theorem pullbackMatVecMul_spec {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]
    {n m : ℕ} (A : R^[n, m]) (y : R^[n]) :
    letI := rclikeOfRCOps R
    HasRevFDeriv R (fun x : R^[m] => (A *ᵥ x).dot y)
      (fun x => ((A *ᵥ x).dot y, fun dr => pullbackMatVecMul A y x dr)) := by
  data_synth

theorem pullbackMatVecMulMat_spec {R Rs : Type} [RealModelOps R Rs] [ToReal R]
    [LawfulRealModelOps R] {n m : ℕ} (x : R^[m]) (y : R^[n]) :
    letI := rclikeOfRCOps R
    HasRevFDeriv R (fun A : R^[n, m] => (A *ᵥ x).dot y)
      (fun A => ((A *ᵥ x).dot y, fun dr => pullbackMatVecMulMat x y A dr)) := by
  data_synth

/-! ## At `Float64` -/

def A23 : Float64^[2, 3] := ⊞ (ij : Fin 2 × Fin 3) => (ij.1.val * 3 + ij.2.val + 1 : Float64) / 2
def y2 : Float64^[2] := ⊞[1.0, -2.0]
def x3 : Float64^[3] := ⊞[0.5, -1.0, 2.0]

/-- `⟪A *ᵥ x, y⟫`. -/
def objective (A : Float64^[2, 3]) (x : Float64^[3]) (y : Float64^[2]) : Float64 := (A *ᵥ x).dot y

/-- Central finite differences in `x` with the step `h`. -/
def fdGradX (A : Float64^[2, 3]) (y : Float64^[2]) (x : Float64^[3]) (h : Float64) :
    Float64^[3] :=
  Tensor.ofFn fun i =>
    let e : Float64^[3] := Tensor.ofFn fun j => if j = i then h else 0
    (objective A (x + e) y - objective A (x - e) y) / (2 * h)

/-- Central finite differences in `A` with the step `h`. -/
def fdGradA (x : Float64^[3]) (y : Float64^[2]) (A : Float64^[2, 3]) (h : Float64) :
    Float64^[2, 3] :=
  Tensor.ofFn fun ij =>
    let E : Float64^[2, 3] := Tensor.ofFn fun kl => if kl = ij then h else 0
    (objective (A + E) x y - objective (A - E) x y) / (2 * h)

/-- `max |aᵢ - bᵢ|` over the entries. -/
def maxAbsDiff {I : Type} {nI : ℕ} [NumLean.IndexType I nI] (a b : Float64^[I]) : Float64 :=
  Id.run do
    let mut m : Float64 := 0
    for k in List.finRange nI do
      let i := NumLean.IndexType.fromFin (I := I) k
      let d := Float.abs (a[i] - b[i])
      if d > m then m := d
    return m

/-- info: [-3.500000,-4.000000,-4.500000] -/
#guard_msgs in
#eval pullbackMatVecMul A23 y2 x3 1

/-- info: [0.500000,-1.000000,2.000000]
[-1.000000,2.000000,-4.000000] -/
#guard_msgs in
#eval pullbackMatVecMulMat x3 y2 A23 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackMatVecMul A23 y2 x3 1) (y2 *ᵥ A23) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackMatVecMul A23 y2 x3 1) (fdGradX A23 y2 x3 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackMatVecMulMat x3 y2 A23 1) (fdGradA x3 y2 A23 1e-6) ≤ 1e-6
