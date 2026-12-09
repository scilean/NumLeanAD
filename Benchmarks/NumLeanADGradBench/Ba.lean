/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Common
public import NumLeanADGradBench.Kernel

@[expose] public section

/-!
# GradBench `ba`: bundle adjustment objective and its sparse Jacobian

`cpp/gradbench/evals/ba.hpp` (ADBench's `ba.h`). A camera is `R^[11]` = `[r₁ r₂ r₃ C₁ C₂ C₃ f u₀ v₀ k₁ k₂]`
(Rodrigues rotation, centre, focal length, principal point, radial distortion). For observation
`i` with camera `obs.cam i` and point `obs.pt i`:
`proj = radialDistort(k, π(R (X − C))) f + (u₀, v₀)`, `reprojErr_i = w_i (proj − feat_i)`, and
`wErr_i = 1 − w_i²`. The observation maps are NumLean's checked `Tensor.LookupMap` (functional
`get`). Rodrigues keeps the reference's branch `if ‖rot‖² ≠ 0`, written `0 < ‖rot‖²` (a generic `R` has
decidable `<` but no `DecidableEq`).

## The Jacobian and its hypotheses

The reprojection error of one observation is differentiated by `autodiff` through the chain
`invNorm`, `rodriguesRotatePoint`, `projectiveToEuclidean`, `radialDistort`, `project`, `reprojErrObs`; the
sparse Jacobian (`jacobian`) is assembled from the per-observation `2 × 15` blocks as the reference's
`SparseMat` does. Two steps of `project` are smooth only on part of their domain: the Rodrigues
rotation divides by `‖rot‖` inside the branch `0 < ‖rot‖²`, and the projection divides by the depth
`Xcam₂`. Their rules take these facts as hypotheses on the data (`(assuming := …)`,
`docs/design/tensor-rules.md`, "Open"): `hrot : ∀ rot : R^[3], 0 < rot.dot rot` (under which the
`conv` rewrites the branch to the smooth one, so the program is exactly that branch; it also
discharges `‖rot‖² ≠ 0` and `‖rot‖ ≠ 0` through `Scalar.ne_zero_of_pos`,
`Scalar.sqrt_ne_zero_of_pos`) and `hdepth : ∀ X : R^[3], X[2] ≠ 0`. As universal statements over
`R^[3]` the hypotheses are false: the quantifier is the packaging the global relation forces. The
proofs use them only at the arguments where each condition arises, never to derive a contradiction
(`Tests/NumLeanADGradBenchTests/HypothesesUseTest.lean` checks the proof terms), so each proof is pointwise
the right argument; the theorems say nothing about a degenerate input, and the tool asserts the
conditions on its data before it serves
the Jacobian (`domainCheck`, thrown in `prepare`): every camera's rotation vector is nonzero and
every observed point has nonzero depth in its camera (the ba1 reference input satisfies both).
-/

namespace NumLeanADGradBench.Ba

open NumLean NumLeanAD
open NumLean.Tensor (Rank Shape)

/-- The observations: camera and point of each. -/
structure Obs (n m p : Nat) where
  cam : Tensor.LookupMap p n
  pt : Tensor.LookupMap p m

/-- The next index modulo 3 (used by `Ht`). -/
def rot3 (i : Fin 3) (k : Nat) : Fin 3 := ⟨(i.val + k) % 3, Nat.mod_lt _ (by decide)⟩

/-! The vectors of one observation are NumLean's small tensors (`SmallTensor R h(3)`, unrolled
straight-line code at `Float64`, `docs/performance/primals.md`, 2026-11-17, E5/E6); the data stays in
`Tensor`s and each observation gathers its camera and point into small tensors. -/

variable {R Rs : Type} [RealModelOps R Rs] {Rs' : {r : Rank} → Shape r → Type}
  [SmallTensorOps R Rs']

/-- `1 / ‖rot‖`, its own primitive so that the division's side condition `‖rot‖ ≠ 0` is stated on
`rot` (E18, E16, E22, `docs/design/engine-limits.md`). -/
@[autodiff rot
  (disch := intros
            first
            | exact Scalar.ne_zero_of_pos (hrot _)
            | exact Scalar.sqrt_ne_zero_of_pos (hrot _))
  (assuming := (hrot : ∀ rot : SmallTensor R h(3), 0 < rot.dot rot))
  (rules := rev)]
def invNorm (rot : SmallTensor R h(3)) : R := 1 / ROps.sqrt (rot.dot rot)

/-- `rodrigues_rotate_point`. The branch is on the value `0 < rot.dot rot` (the reference's
`sqtheta != 0`); the divisor is the primitive `invNorm`. -/
@[autodiff rot pt
  (conv := simp -zeta only [rodriguesRotatePoint, hrot, ite_true]
           simp -zeta only [revFDeriv_simproc, ops_simp])
  (disch := intros
            first
            | exact Scalar.ne_zero_of_pos (hrot _)
            | exact Scalar.sqrt_ne_zero_of_pos (hrot _))
  (assuming := (hrot : ∀ rot : SmallTensor R h(3), 0 < rot.dot rot))
  (rules := rev)]
def rodriguesRotatePoint (rot pt : SmallTensor R h(3)) : SmallTensor R h(3) :=
  if 0 < rot.dot rot then
    let theta := ROps.sqrt (rot.dot rot)
    let costheta := ROps.cos theta
    let sintheta := ROps.sin theta
    let thetaInv := invNorm rot
    let w : SmallTensor R h(3) := thetaInv • rot
    let wxp := SmallTensor.cross₃ w pt
    let tmp := w.dot pt * (1 - costheta)
    costheta • pt + sintheta • wxp + tmp • w
  else
    let rxp := SmallTensor.cross₃ rot pt
    pt + rxp

/-- `projective2euclidean`: `(X₀ / X₂, X₁ / X₂)`; the depth `X₂ ≠ 0` is the hypothesis of its
rules. -/
@[autodiff Xcam
  (assuming := (hdepth : ∀ X : SmallTensor R h(3), X[(2 : Fin 3)] ≠ 0)) (rules := rev)]
def projectiveToEuclidean (Xcam : SmallTensor R h(3)) : SmallTensor R h(2) :=
  ⊞ (i : Fin 2) => Xcam[i.castSucc] / Xcam[(2 : Fin 3)]

/-- `radial_distort`: `proj (1 + k₁ r² + k₂ r⁴)`. -/
@[autodiff rad proj (rules := rev)]
def radialDistort (rad proj : SmallTensor R h(2)) : SmallTensor R h(2) :=
  let rsq := proj.dot proj
  let L := 1 + rad[(0 : Fin 2)] * rsq + rad[(1 : Fin 2)] * rsq * rsq
  L • proj

/-- `project`: the pixel position of `X` in camera `cam`. -/
@[autodiff cam X
  (assuming := (hrot : ∀ rot : SmallTensor R h(3), 0 < rot.dot rot)
    (hdepth : ∀ X : SmallTensor R h(3), X[(2 : Fin 3)] ≠ 0))
  (rules := rev)]
def project (cam : SmallTensor R h(11)) (X : SmallTensor R h(3)) : SmallTensor R h(2) :=
  let camC : SmallTensor R h(3) := ⊞ (i : Fin 3) => cam[(⟨3 + i.val, by omega⟩ : Fin 11)]
  let Xo := X - camC
  let rot : SmallTensor R h(3) := ⊞ (i : Fin 3) => cam[(⟨i.val, by omega⟩ : Fin 11)]
  let Xcam := rodriguesRotatePoint rot Xo
  let proj := projectiveToEuclidean Xcam
  let rad : SmallTensor R h(2) := ⊞ (i : Fin 2) => cam[(⟨9 + i.val, by omega⟩ : Fin 11)]
  let distorted := radialDistort rad proj
  let center : SmallTensor R h(2) := ⊞ (i : Fin 2) => cam[(⟨7 + i.val, by omega⟩ : Fin 11)]
  cam[(6 : Fin 11)] • distorted + center

/-- `computeReprojError` of one observation: `w (proj(cam, X) − feat)`; `feat` is data. -/
@[autodiff cam X w
  (assuming := (hrot : ∀ rot : SmallTensor R h(3), 0 < rot.dot rot)
    (hdepth : ∀ X : SmallTensor R h(3), X[(2 : Fin 3)] ≠ 0))
  (rules := rev)]
def reprojErrObs (cam : SmallTensor R h(11)) (X : SmallTensor R h(3)) (w : R)
    (feat : SmallTensor R h(2)) : SmallTensor R h(2) :=
  let proj := project cam X
  w • (proj - feat)

/-- `computeZachWeightError`: `1 − w²`. -/
@[autodiff w (rules := rev)]
def wErrObs (w : R) : R := 1 - w * w

-- the primal helpers inlined into their callers: a small tensor returned by an out-of-line call is a
-- heap object, inlined it is straight-line scalar code (`SmallTensor/Basic.lean`'s advice)
attribute [inline] invNorm rodriguesRotatePoint projectiveToEuclidean radialDistort project
  reprojErrObs wErrObs

/-- The camera and point of observation `i`, gathered into small tensors. -/
@[inline] def gather {n m p : Nat} (cams : R^[n, 11]) (X : R^[m, 3]) (obs : Obs n m p) (i : Fin p) :
    SmallTensor R h(11) × SmallTensor R h(3) :=
  (⊞ (k : Fin 11) => cams[obs.cam.get i, k], ⊞ (k : Fin 3) => X[obs.pt.get i, k])

/-- The reprojection error of observation `i`. -/
@[inline] def reprojErrAt {n m p : Nat} (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p])
    (feats : R^[p, 2]) (obs : Obs n m p) (i : Fin p) : SmallTensor R h(2) :=
  let cx := gather (Rs' := Rs') cams X obs i
  let feat : SmallTensor R h(2) := ⊞ (k : Fin 2) => feats[i, k]
  reprojErrObs cx.1 cx.2 w[i] feat

/-- The small tensors of the observations as the rows of `R^[p, 2]`: the same storage, no copy. -/
@[inline] def rowsOfSmall {p : Nat} (e : Tensor (SmallTensor R h(2)) (Fin p)) : R^[p, 2] :=
  e.flat.reindex (J := Fin p × Fin 2) (by simp)

/-- The reprojection errors `w_i (proj(cam_{obs.cam i}, X_{obs.pt i}) − feat_i)`, as `R^[p, 2]`: one
projection per observation. -/
def reprojErr {n m p : Nat} (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p]) (feats : R^[p, 2])
    (obs : Obs n m p) : R^[p, 2] :=
  rowsOfSmall (Tensor.ofFn fun i : Fin p => reprojErrAt (Rs' := Rs') cams X w feats obs i)

/-- The weight errors `1 − w_i²`. -/
def wErr {p : Nat} (w : R^[p]) : R^[p] :=
  Tensor.ofFn fun i => wErrObs w[i]

/-- GradBench `ba/objective`: `(reproj_err, w_err)`. The differentiated inputs are `cams`, `X`,
`w`; `feats` and `obs` are data. -/
def objective {n m p : Nat} (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p]) (feats : R^[p, 2])
    (obs : Obs n m p) : R^[p, 2] × R^[p] :=
  (reprojErr (Rs' := Rs') cams X w feats obs, wErr w)

/-! ### The Jacobian -/

/-- Entry `c` of the cotangent `g = (dcam, (dX, dw))` of `reprojErrObs` in the reference's column
order: camera `0 … 10`, point `11 … 13`, weight `14`. -/
def blockEntry (g : SmallTensor R h(11) × (SmallTensor R h(3) × R)) (c : Fin 15) : R :=
  if h : c.val < 11 then g.1[c.val]
  else if h' : c.val < 14 then g.2.1[c.val - 11]
  else g.2.2

/-- The `2 × 15` Jacobian block of one observation (rows the two error components, columns camera
11, point 3, weight 1): the pullback of `reprojErrObs` at the two unit cotangents. -/
def reprojErrJacObs (cam : SmallTensor R h(11)) (X : SmallTensor R h(3)) (w : R)
    (feat : SmallTensor R h(2)) : R^[2, 15] :=
  let r := reprojErrObs.revDeriv cam X w feat
  let g0 := r.2 (⊞ (i : Fin 2) => if i.val = 0 then 1 else 0)
  let g1 := r.2 (⊞ (i : Fin 2) => if i.val = 1 then 1 else 0)
  Tensor.ofFn fun rc => if rc.1.val = 0 then blockEntry g0 rc.2 else blockEntry g1 rc.2

/-- GradBench `ba/jacobian` as the reference's `SparseMat` holds it: per observation the `2 × 15`
block of `reprojErr_i` (`R^[p, 2, 15]`) and the derivative `−2 w_i` of `wErr_i` (`R^[p]`); the
sparse `rows`/`cols` are the layout of these blocks (`Json.lean`). The rules behind it take the
hypotheses `hrot` and `hdepth` on every camera and observation; `domainCheck` asserts them on the
data. -/
def jacobian {n m p : Nat} (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p]) (feats : R^[p, 2])
    (obs : Obs n m p) : R^[p, 2, 15] × R^[p] :=
  ((Tensor.ofFn fun i : Fin p =>
      let cx := gather (Rs' := Rs') cams X obs i
      let feat : SmallTensor R h(2) := ⊞ (k : Fin 2) => feats[i, k]
      reprojErrJacObs cx.1 cx.2 w[i] feat).uncurry,
   Tensor.ofFn fun i => (wErrObs.revDeriv w[i]).2 1)

/-- The hypotheses of the Jacobian's rules on the data: for every observation, the camera's
rotation vector satisfies `0 < rot.dot rot` and the point's depth `Xcam₂` in that camera is nonzero
(`Xcam₂ < 0 ∨ 0 < Xcam₂`, a generic `R` having no decidable `≠`). The first offending observation,
if any. -/
def domainCheck {n m p : Nat} (cams : R^[n, 11]) (X : R^[m, 3]) (obs : Obs n m p) :
    Option (Fin p) := Id.run do
  let mut bad : Option (Fin p) := none
  for_all_fast h : i in 0...p do
    let i := finOfMem i h
    let cx := gather (Rs' := Rs') cams X obs i
    let rot : SmallTensor R h(3) := ⊞ (k : Fin 3) => cx.1[k.val]
    let camC : SmallTensor R h(3) := ⊞ (k : Fin 3) => cx.1[3 + k.val]
    let depth := (rodriguesRotatePoint rot (cx.2 - camC))[2]
    if bad.isNone ∧ ¬ (0 < rot.dot rot ∧ (depth < 0 ∨ 0 < depth)) then
      bad := some i
  return bad

/-! ### At `Float64`: the objective as kernel launches

The objective is one projection per observation: `reprojErrK` and `wErrK` run the bodies of
`reprojErr` and `wErr` as one launch each of a kernel compiled to C (`Tensor.ofFnK`,
`NumLeanADGradBench/Kernel.lean`), so `objectiveK` is the generic program at `Float64`
(`objectiveK_eq`). The Jacobian is the engine's program. -/

set_option maxHeartbeats 4000000 in
/-- `reprojErr` at `Float64`: one launch over the observations. -/
def reprojErrK {n m p : Nat} (cams : Float64^[n, 11]) (X : Float64^[m, 3]) (w : Float64^[p])
    (feats : Float64^[p, 2]) (obs : Obs n m p) : Float64^[p, 2] :=
  rowsOfSmall (Tensor.ofFnK fun i => reprojErrAt cams X w feats obs i)

/-- `wErr` at `Float64`: one launch. -/
def wErrK {p : Nat} (w : Float64^[p]) : Float64^[p] :=
  Tensor.ofFnK fun i => wErrObs w[i]

/-- `objective` at `Float64` through `reprojErrK` and `wErrK`. -/
def objectiveK {n m p : Nat} (cams : Float64^[n, 11]) (X : Float64^[m, 3]) (w : Float64^[p])
    (feats : Float64^[p, 2]) (obs : Obs n m p) : Float64^[p, 2] × Float64^[p] :=
  (reprojErrK cams X w feats obs, wErrK w)

theorem objectiveK_eq {n m p : Nat} (cams : Float64^[n, 11]) (X : Float64^[m, 3])
    (w : Float64^[p]) (feats : Float64^[p, 2]) (obs : Obs n m p) :
    objectiveK cams X w feats obs = objective cams X w feats obs := by
  simp only [objectiveK, reprojErrK, wErrK, objective, reprojErr, wErr, Tensor.Lemmas.ofFnK_eq]

end NumLeanADGradBench.Ba
