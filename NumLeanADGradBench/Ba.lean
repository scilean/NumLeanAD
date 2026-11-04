module

public import NumLeanADGradBench.Common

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
`ai/notes/domain_restricted_ad.md`): `hrot : ∀ rot : R^[3], 0 < rot.dot rot` (under which the
`conv` rewrites the branch to the smooth one, so the program is exactly that branch; it also
discharges `‖rot‖² ≠ 0` and `‖rot‖ ≠ 0` through `Scalar.ne_zero_of_pos`,
`Scalar.sqrt_ne_zero_of_pos`) and `hdepth : ∀ X : R^[3], X[2] ≠ 0`. As universal statements over
`R^[3]` the hypotheses are false: the quantifier is the packaging the global relation forces. The
proofs use them only at the arguments where each condition arises, never to derive a contradiction
(`NumLeanADGradBenchTests/HypothesesUseTest.lean` checks the proof terms), so each proof is pointwise
the right argument; the theorems say nothing about a degenerate input, and the tool asserts the
conditions on its data before it serves
the Jacobian (`domainCheck`, thrown in `prepare`): every camera's rotation vector is nonzero and
every observed point has nonzero depth in its camera (the ba1 reference input satisfies both).
-/

namespace NumLeanADGradBench.Ba

open NumLean NumLeanAD

/-- The observations: camera and point of each. -/
structure Obs (n m p : Nat) where
  cam : Tensor.LookupMap p n
  pt : Tensor.LookupMap p m

variable {R Rs : Type} [RealModelOps R Rs]

/-- The next index modulo 3. -/
def rot3 (i : Fin 3) (k : Nat) : Fin 3 := ⟨(i.val + k) % 3, Nat.mod_lt _ (by decide)⟩

/-- `a × b` as `ofFn`: `(a × b)_i = a_{i+1} b_{i+2} − a_{i+2} b_{i+1}` (indices mod 3). -/
def cross (a b : R^[3]) : R^[3] :=
  Tensor.ofFn fun i => a[rot3 i 1] * b[rot3 i 2] - a[rot3 i 2] * b[rot3 i 1]

autodiff cross in a b (rules := rev)

/-- `1 / ‖rot‖`, its own primitive so that the division's side condition `‖rot‖ ≠ 0` is stated on
`rot`: on a `let` of the caller it would be over the `let` variable (E18), and written inline next
to `theta` the engine let-binds the repeated square root (E16) with the same result (E22,
`ai/notes/numlean_gaps.md`). -/
def invNorm (rot : R^[3]) : R := 1 / ROps.sqrt (rot.dot rot)

autodiff invNorm in rot
  (disch := intros
            first
            | exact Scalar.ne_zero_of_pos (hrot _)
            | exact Scalar.sqrt_ne_zero_of_pos (hrot _))
  (assuming := (hrot : ∀ rot : R^[3], 0 < rot.dot rot))
  (rules := rev)

/-- `rodrigues_rotate_point`. The branch is on the value `0 < rot.dot rot` (the reference's
`sqtheta != 0`); the divisor is the primitive `invNorm`. -/
def rodriguesRotatePoint (rot pt : R^[3]) : R^[3] :=
  if 0 < rot.dot rot then
    let theta := ROps.sqrt (rot.dot rot)
    let costheta := ROps.cos theta
    let sintheta := ROps.sin theta
    let thetaInv := invNorm rot
    let w : R^[3] := Tensor.ofFn fun i => rot[i] * thetaInv
    let wxp := cross w pt
    let tmp := w.dot pt * (1 - costheta)
    Tensor.ofFn fun i => pt[i] * costheta + wxp[i] * sintheta + w[i] * tmp
  else
    let rxp := cross rot pt
    Tensor.ofFn fun i => pt[i] + rxp[i]

-- Under `hrot` the branch is the smooth one (`simp` rewrites the condition to `True`); the side
-- conditions `‖rot‖² ≠ 0` (`sqrt`) and `‖rot‖ ≠ 0` (the division) follow from it (the engine's
-- own assumption stage runs before `tac`).
autodiff rodriguesRotatePoint in rot pt
  (conv := simp -zeta only [rodriguesRotatePoint, hrot, ite_true]
           simp -zeta only [revFDeriv_simproc, ops_simp])
  (disch := intros
            first
            | exact Scalar.ne_zero_of_pos (hrot _)
            | exact Scalar.sqrt_ne_zero_of_pos (hrot _))
  (assuming := (hrot : ∀ rot : R^[3], 0 < rot.dot rot))
  (rules := rev)

/-- `projective2euclidean`: `(X₀ / X₂, X₁ / X₂)`; the depth `X₂ ≠ 0` is the hypothesis of its
rules. -/
def projectiveToEuclidean (Xcam : R^[3]) : R^[2] :=
  Tensor.ofFn fun i => Xcam[i.castSucc] / Xcam[(2 : Fin 3)]

autodiff projectiveToEuclidean in Xcam
  (assuming := (hdepth : ∀ X : R^[3], X[(2 : Fin 3)] ≠ 0)) (rules := rev)

-- The rule takes the hypothesis; the program `projectiveToEuclidean.revDeriv` does not.
/--
info: @projectiveToEuclidean.arg_Xcam.HasRevFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] [inst_1 : ToReal R]
  [inst_2 : LawfulROps R] [inst_3 : LawfulTensorRingOps Rs R],
  (∀ (X : R^[3]), X[2] ≠ 0) →
    ∀ {V : Type} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace R V] [inst_6 : _root_.AdjointSpace R V]
      (f : V → R^[3]) {f' : V → R^[3] × (R^[3] → V)},
      HasRevFDeriv R f f' →
        HasRevFDeriv R (fun v => projectiveToEuclidean (f v)) fun v =>
          let x := f' v;
          let a := x.1;
          let df := x.2;
          let x := projectiveToEuclidean.revDeriv a;
          let w := x.1;
          let dF := x.2;
          (w, fun dw =>
            let da := dF dw;
            let dv := df da;
            dv)
-/
#guard_msgs in
#check @projectiveToEuclidean.arg_Xcam.HasRevFDeriv_rule

/-- `radial_distort`: `proj (1 + k₁ r² + k₂ r⁴)`. -/
def radialDistort (rad proj : R^[2]) : R^[2] :=
  let rsq := proj.dot proj
  let L := 1 + rad[(0 : Fin 2)] * rsq + rad[(1 : Fin 2)] * rsq * rsq
  Tensor.ofFn fun i => proj[i] * L

autodiff radialDistort in rad proj (rules := rev)

/-- `project`: the pixel position of `X` in camera `cam`. -/
def project (cam : R^[11]) (X : R^[3]) : R^[2] :=
  let Xo : R^[3] := Tensor.ofFn fun i => X[i] - cam[(⟨3 + i.val, by omega⟩ : Fin 11)]
  let Xcam := rodriguesRotatePoint (Tensor.ofFn fun i : Fin 3 => cam[(⟨i.val, by omega⟩ : Fin 11)]) Xo
  let proj := projectiveToEuclidean Xcam
  let distorted := radialDistort (Tensor.ofFn fun i : Fin 2 => cam[(⟨9 + i.val, by omega⟩ : Fin 11)]) proj
  Tensor.ofFn fun i => distorted[i] * cam[(6 : Fin 11)] + cam[(⟨7 + i.val, by omega⟩ : Fin 11)]

-- The hypotheses of the nested primitives' rules are closed side conditions, found by assumption.
autodiff project in cam X
  (assuming := (hrot : ∀ rot : R^[3], 0 < rot.dot rot) (hdepth : ∀ X : R^[3], X[(2 : Fin 3)] ≠ 0))
  (rules := rev)

/-- `computeReprojError` of one observation: `w (proj(cam, X) − feat)`; `feat` is data. -/
def reprojErrObs (cam : R^[11]) (X : R^[3]) (w : R) (feat : R^[2]) : R^[2] :=
  let proj := project cam X
  Tensor.ofFn fun i => w * (proj[i] - feat[i])

autodiff reprojErrObs in cam X w
  (assuming := (hrot : ∀ rot : R^[3], 0 < rot.dot rot) (hdepth : ∀ X : R^[3], X[(2 : Fin 3)] ≠ 0))
  (rules := rev)

/-- `computeZachWeightError`: `1 − w²`. -/
def wErrObs (w : R) : R := 1 - w * w

autodiff wErrObs in w (rules := rev)

/-- The reprojection errors `w_i (proj(cam_{obs.cam i}, X_{obs.pt i}) − feat_i)`, as `R^[p, 2]`. -/
def reprojErr {n m p : Nat} (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p]) (feats : R^[p, 2])
    (obs : Obs n m p) : R^[p, 2] :=
  Tensor.ofFn fun ij =>
    let i := ij.1
    let cam : R^[11] := Tensor.ofFn fun k => cams[obs.cam.get i, k]
    let x : R^[3] := Tensor.ofFn fun k => X[obs.pt.get i, k]
    let proj := project cam x
    w[i] * (proj[ij.2] - feats[ij])

/-- The weight errors `1 − w_i²`. -/
def wErr {p : Nat} (w : R^[p]) : R^[p] :=
  Tensor.ofFn fun i => wErrObs w[i]

/-- GradBench `ba/objective`: `(reproj_err, w_err)`. The differentiated inputs are `cams`, `X`,
`w`; `feats` and `obs` are data. -/
def objective {n m p : Nat} (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p]) (feats : R^[p, 2])
    (obs : Obs n m p) : R^[p, 2] × R^[p] :=
  (reprojErr cams X w feats obs, wErr w)

/-! ### The Jacobian -/

/-- Entry `c` of the cotangent `g = (dcam, (dX, dw))` of `reprojErrObs` in the reference's column
order: camera `0 … 10`, point `11 … 13`, weight `14`. -/
def blockEntry (g : R^[11] × (R^[3] × R)) (c : Fin 15) : R :=
  if h : c.val < 11 then g.1[(⟨c.val, h⟩ : Fin 11)]
  else if h' : c.val < 14 then g.2.1[(⟨c.val - 11, by omega⟩ : Fin 3)]
  else g.2.2

/-- The `2 × 15` Jacobian block of one observation (rows the two error components, columns camera
11, point 3, weight 1): the pullback of `reprojErrObs` at the two unit cotangents. -/
def reprojErrJacObs (cam : R^[11]) (X : R^[3]) (w : R) (feat : R^[2]) : R^[2, 15] :=
  let r := reprojErrObs.revDeriv cam X w feat
  let g0 := r.2 (Tensor.ofFn fun i => if i.val = 0 then 1 else 0)
  let g1 := r.2 (Tensor.ofFn fun i => if i.val = 1 then 1 else 0)
  Tensor.ofFn fun rc => if rc.1.val = 0 then blockEntry g0 rc.2 else blockEntry g1 rc.2

/-- GradBench `ba/jacobian` as the reference's `SparseMat` holds it: per observation the `2 × 15`
block of `reprojErr_i` (`R^[p, 2, 15]`) and the derivative `−2 w_i` of `wErr_i` (`R^[p]`); the
sparse `rows`/`cols` are the layout of these blocks (`Json.lean`). The rules behind it take the
hypotheses `hrot` and `hdepth` on every camera and observation; `domainCheck` asserts them on the
data. -/
def jacobian {n m p : Nat} (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p]) (feats : R^[p, 2])
    (obs : Obs n m p) : R^[p, 2, 15] × R^[p] :=
  ((Tensor.ofFn fun i : Fin p =>
      let cam : R^[11] := Tensor.ofFn fun k => cams[obs.cam.get i, k]
      let x : R^[3] := Tensor.ofFn fun k => X[obs.pt.get i, k]
      let feat : R^[2] := Tensor.ofFn fun k => feats[i, k]
      reprojErrJacObs cam x w[i] feat).uncurry,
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
    let cam : R^[11] := Tensor.ofFn fun k => cams[obs.cam.get i, k]
    let x : R^[3] := Tensor.ofFn fun k => X[obs.pt.get i, k]
    let rot : R^[3] := Tensor.ofFn fun k : Fin 3 => cam[(⟨k.val, by omega⟩ : Fin 11)]
    let Xo : R^[3] := Tensor.ofFn fun k => x[k] - cam[(⟨3 + k.val, by omega⟩ : Fin 11)]
    let depth := (rodriguesRotatePoint rot Xo)[(2 : Fin 3)]
    if bad.isNone ∧ ¬ (0 < rot.dot rot ∧ (depth < 0 ∨ 0 < depth)) then
      bad := some i
  return bad

-- AD rules the Jacobian needs, all through `autodiff` primitives: `cross`, `rodriguesRotatePoint`
-- (`Tensor.dot`, `ROps.sqrt`, `ROps.cos`, `ROps.sin`, division under `hrot`, `ofFn`, `getElem`),
-- `projectiveToEuclidean` (division under `hdepth`), `radialDistort`, `project`, `reprojErrObs`,
-- `wErrObs`; the assembly is a plain program.

end NumLeanADGradBench.Ba
