/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLean

/-!
# Small vectors end to end at `Float64`

Two pullbacks of functions of `x : SmallTensor R h(3)`, synthesized under the lawful assumptions
(`assuming … in … rewrite_by simp only [revFDeriv_simproc, ops_simp]`, `ops_simp` removing the
`conj` of the scalar products) and freed of them, so programs over
`[RealModelOps R Rs] [SmallTensorOps R Rs']` only, run at `Float64`:

* `f x = (x ⨯ c) · y + (x · x) x₂` (`cross₃`, `dot`, a read at a `Fin` index), whose gradient is
  `c ⨯ y + 2 x₂ x + (x · x) e₂`;
* `g x = (x · x) • (⊞ i => x_i x₂)` (`•` by a varying scalar, the builder `⊞`), pulled back at a
  cotangent `dy`.

Both are compared with central finite differences, and `f`'s with its exact gradient.
-/

open NumLean (SmallTensor SmallTensorOps RealModelOps LawfulRealModelOps ToReal Float64)
open NumLean.Tensor (Rank Shape)
open NumLeanAD

/-- The pullback of `f` at `x`, applied to `dr`: an Ops-tier program. -/
def pullbackF {R Rs : Type} [RealModelOps R Rs] {Rs' : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rs'] (c y x : SmallTensor R h(3)) (dr : R) : SmallTensor R h(3) :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : SmallTensor R h(3) =>
      (SmallTensor.cross₃ x c).dot y + (x.dot x) * x[(2 : Fin 3)]) x).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The pullback of `g` at `x`, applied to `dy`: an Ops-tier program. -/
def pullbackG {R Rs : Type} [RealModelOps R Rs] {Rs' : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rs'] (x dy : SmallTensor R h(3)) : SmallTensor R h(3) :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : SmallTensor R h(3) =>
      (x.dot x) • (⊞ (i : Fin 3) => x[i] * x[(2 : Fin 3)] : SmallTensor R h(3))) x).2 dy
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-! ## At `Float64` -/

def c3 : SmallTensor Float64 h(3) := ⊞ (i : Fin 3) => #[0.3, -1.2, 0.7][i.val]!
def y3 : SmallTensor Float64 h(3) := ⊞ (i : Fin 3) => #[1.1, 0.4, -0.5][i.val]!
def x3 : SmallTensor Float64 h(3) := ⊞ (i : Fin 3) => #[0.5, -1.0, 2.0][i.val]!
def dy3 : SmallTensor Float64 h(3) := ⊞ (i : Fin 3) => #[-0.2, 0.9, 0.4][i.val]!

def f (x : SmallTensor Float64 h(3)) : Float64 :=
  (SmallTensor.cross₃ x c3).dot y3 + (x.dot x) * x[(2 : Fin 3)]

def g (x : SmallTensor Float64 h(3)) : SmallTensor Float64 h(3) :=
  (x.dot x) • (⊞ (i : Fin 3) => x[i] * x[(2 : Fin 3)] : SmallTensor Float64 h(3))

/-- The unit vector `e_k`. -/
def e (k : Fin 3) : SmallTensor Float64 h(3) := ⊞ (i : Fin 3) => if i = k then 1.0 else 0.0

/-- Central differences of a scalar function of a small vector. -/
def fdGrad (φ : SmallTensor Float64 h(3) → Float64) (x : SmallTensor Float64 h(3)) (h : Float64) :
    SmallTensor Float64 h(3) :=
  ⊞ (k : Fin 3) => (φ (x + h • e k) - φ (x - h • e k)) / (2 * h)

/-- The largest entrywise difference. -/
def maxAbsDiff (a b : SmallTensor Float64 h(3)) : Float64 :=
  (List.finRange 3).foldl (fun m k => max m (a[k] - b[k]).abs) 0

/-- `∇f = c ⨯ y + 2 x₂ x + (x · x) e₂`. -/
def gradFExact (x : SmallTensor Float64 h(3)) : SmallTensor Float64 h(3) :=
  SmallTensor.cross₃ c3 y3 + (2 * x[(2 : Fin 3)]) • x + (x.dot x) • e 2

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackF c3 y3 x3 1) (gradFExact x3) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackF c3 y3 x3 1) (fdGrad f x3 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackG x3 dy3) (fdGrad (fun x => (g x).dot dy3) x3 1e-6) ≤ 1e-6
