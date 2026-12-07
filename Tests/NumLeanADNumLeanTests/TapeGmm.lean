/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Gmm

@[expose] public section

/-!
# Hand-written tape-form gradient: `gmm`

`Gmm.jacobian` in the shape of the tape rules, to be measured against the closure form in
`tapebench`. The closure form's algorithm is kept operation by operation (`#print jacobian` and
the `revDeriv` programs of its primitives); only the closures become tapes:

* `expEntries`: the backward pass multiplies by `exp q[i]`, which the closure form recomputes; the
  tape is the output `qdiag` itself, by reference (no copy).
* `rowSums`: tape `Unit` (the backward pass writes `dy[i]` into every entry of row `i`).
* `sumPoints`: a loop over the `n` points. The step is `pointTerm`: an `ofFn` over the `k + 1`
  components of `compTerm`, then `logSumExp`. `logSumExp`'s backward pass reads its input (the
  component values, `ys : R^[k+1]`); `compTerm`'s reads `qx = Q (x − μ)` (the `sqnorm` operand) and,
  through `qTimesX`, the difference `xc = x − μ` and the parameters `ql` (an input of the whole
  function, a loop constant: hoisted, not taped). So the step's tape is
  `R^[k+1] × (Tensor (R^[d]) (Fin (k+1)) × Tensor (R^[d]) (Fin (k+1)))` (`PointTape`) and the
  loop's stack its structure of arrays over `n` (`TapeStack.instProd`, `instTensor`). The closure
  form's `ofFn` pullback re-evaluates `compTerm.revDeriv` (the whole forward pass of the component)
  at every component in the backward pass; the tape form reads the stack instead.
* `logWishartPrior`: a loop over the components whose step reads the two `sqnorm` operands, the
  rows of `qdiag` and `l` (`ofFn` copies): the tape `R^[d] × R^[triSize d]`, stacked over `k + 1`.
* `Lse.primal alpha`: the tape is `alpha`, by reference.

The backward passes build the same cotangents in the same order as the closure form: a component's
contribution assembled from zero tensors and added to the point's total, the point's total added to
the loop's accumulator, last point first; so the result is identical to the last bit.
-/

namespace NumLeanADNumLeanTests.Tape.Gmm

open NumLean NumLeanAD
open NumLeanADGradBench.Gmm (triSize triIdx qTimesX expEntries rowSums logGammaDistrib Params)

variable {R Rs : Type} [RealModelOps R Rs]

/-! ### `qTimesX` and `compTerm` -/

/-- The backward pass of `qTimesX ql ik xc` from its tape (`xc`; `ql` hoisted): the `ofFn`'s fold
over the output index `i`, the two products of the diagonal term, then the inner loop over `i₁ < i`
reversed; the cotangents `((dqdiag, dl), dxc)` from zero, as the closure form builds them. -/
def qTimesXB {k d : Nat} (ql : R^[k, d] × R^[k, triSize d]) (ik : Fin k) (xc : R^[d])
    (dqx : R^[d]) : (R^[k, d] × R^[k, triSize d]) × R^[d] :=
  Fin.foldl d (fun (dx : (R^[k, d] × R^[k, triSize d]) × R^[d]) i => Id.run do
    let x₁ := ql.1[(ik, i)]
    let x₁₁ := xc[i]
    let dyi := dqx[i]
    let dy₁ := x₁ * dyi
    let dy₂ := x₁₁ * dyi
    let mut dxc := dx.2.set i (dx.2[i] + dy₁)
    let mut dqd := dx.1.1.set (ik, i) (dx.1.1[(ik, i)] + dy₂)
    let mut dl := dx.1.2
    for_all_fast h : kk in 0...i.val do
      let i₁ : Fin i.val := (finOfMem kk h).rev
      let i₁' : Fin d := ⟨i₁.val, Nat.lt_trans i₁.isLt i.isLt⟩
      let p := triIdx i₁' i i₁.isLt
      let lv := ql.2[(ik, p)]
      let xv := xc[i₁']
      let dy₁ := lv * dyi
      let dy₂ := xv * dyi
      dxc := dxc.set i₁' (dxc[i₁'] + dy₁)
      dl := dl.set (ik, p) (dl[(ik, p)] + dy₂)
    return ((dqd, dl), dxc)) ((0, 0), 0)

/-- The tape of `compTerm` for one component: the difference `xc = x − μ` and `qx = Q xc`. -/
abbrev CompTape (R : Type) {Rs : Type} [RealModelOps R Rs] (d : Nat) : Type := R^[d] × R^[d]

/-- The forward pass of `compTerm am ql x ix ik`: the value and the tape. -/
def compTermP {k d n : Nat} (am : R^[k] × R^[k, d]) (ql : R^[k, d] × R^[k, triSize d])
    (x : R^[n, d]) (ix : Fin n) (ik : Fin k) : R × CompTape R d :=
  let xc := Tensor.ofFn fun i => x[(ix, i)] - am.2[(ik, i)]
  let qx := qTimesX (Tensor.ofFn fun j => ql.1[(ik, j)]) (Tensor.ofFn fun t => ql.2[(ik, t)]) xc
  let w := qx.dot qx
  (am.1[ik] - w / 2, (xc, qx))

/-- The backward pass of `compTerm` from its tape: the cotangent of `α + Σ q` as a one-hot, the
`sqnorm` pullback `dw • qx + dw • qx`, `qTimesXB`, and the `ofFn`'s fold writing `−dxc` into
`dμ`'s row. -/
def compTermB {k d : Nat} (ql : R^[k, d] × R^[k, triSize d]) (ik : Fin k) (t : CompTape R d)
    (dy : R) : (R^[k] × R^[k, d]) × (R^[k, d] × R^[k, triSize d]) :=
  let dam1 := (0 : R^[k]).set ik dy
  let dy := -dy
  let dw := dy * (1 / 2)
  let dqx := dw • t.2 + dw • t.2
  let (dql, dxc) := qTimesXB ql ik t.1 dqx
  let dmu := Fin.foldl d (fun (dmu : R^[k, d]) i =>
    let dyi := dxc[i]
    let dz := -dyi
    dmu.set (ik, i) (dmu[(ik, i)] + dz)) 0
  ((dam1, dmu), dql)

/-! ### `pointTerm` and `sumPoints` -/

/-- The tape of `pointTerm` for one point: the component values (the input of `logSumExp`) and the
components' tapes. -/
abbrev PointTape (R : Type) {Rs : Type} [RealModelOps R Rs] (d K : Nat) : Type :=
  R^[K] × (Tensor (R^[d]) (Fin K) × Tensor (R^[d]) (Fin K))

/-- The forward pass of `pointTerm am ql x ix`: the components' forward passes in one loop writing
the value and the tape at `ik`, then `logSumExp`. -/
def pointTermP {k d n : Nat} (am : R^[k + 1] × R^[k + 1, d])
    (ql : R^[k + 1, d] × R^[k + 1, triSize d]) (x : R^[n, d]) (ix : Fin n) :
    R × PointTape R d (k + 1) := Id.run do
  let mut ys : R^[k + 1] := 0
  let mut ts := TapeStack.empty (CompTape R d) (k + 1)
  for_all_fast h : ik in 0...(k + 1) do
    let fik := finOfMem ik h
    let (y, t) := compTermP am ql x ix fik
    ys := ys.set fik y
    ts := TapeStack.set ts fik t
  return (ys.logSumExp, (ys, ts))

/-- The backward pass of `pointTerm` from its tape: `dy • softmax`, then the components in order,
each contribution added to the point's total from zero. -/
def pointTermB {k d : Nat} (ql : R^[k + 1, d] × R^[k + 1, triSize d]) (t : PointTape R d (k + 1))
    (dy : R) : (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, triSize d]) :=
  let dys := dy • t.1.softmax
  Fin.foldl (k + 1) (fun (dx : (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, triSize d]))
      ik =>
    let (da, db) := compTermB ql ik (TapeStack.get t.2 ik) dys[ik]
    (dx.1 + da, dx.2 + db)) 0

/-- The forward pass of `sumPoints` with the points' tapes in the stack `S`: the value is dead in
the gradient and dropped. -/
def sumPointsP {k d n : Nat} {S : Type} [TapeStack (PointTape R d (k + 1)) n S]
    (am : R^[k + 1] × R^[k + 1, d]) (ql : R^[k + 1, d] × R^[k + 1, triSize d]) (x : R^[n, d]) :
    S := Id.run do
  let mut tape : S := TapeStack.empty (PointTape R d (k + 1)) n
  for_all_fast h : ix in 0...n do
    let fix := finOfMem ix h
    let (_, t) := pointTermP am ql x fix
    tape := TapeStack.set tape fix t
  return tape

/-- The backward pass of `sumPoints` from the stack: the points reversed, each total added to the
accumulator from zero. -/
def sumPointsB {k d n : Nat} {S : Type} [TapeStack (PointTape R d (k + 1)) n S]
    (ql : R^[k + 1, d] × R^[k + 1, triSize d]) (tape : S) (dy : R) :
    (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, triSize d]) := Id.run do
  let mut dx : (R^[k + 1] × R^[k + 1, d]) × (R^[k + 1, d] × R^[k + 1, triSize d]) := 0
  for_all_fast h : kk in 0...n do
    let ix := (finOfMem kk h).rev
    let (da, db) := pointTermB ql (TapeStack.get tape ix) dy
    dx := (dx.1 + da, dx.2 + db)
  return dx

/-! ### `logWishartPrior`, `expEntries`, `rowSums` -/

/-- The tape of the prior's step: the rows of `qdiag` and `l` of the component. -/
abbrev WishartTape (R : Type) {Rs : Type} [RealModelOps R Rs] (d : Nat) : Type :=
  R^[d] × R^[triSize d]

/-- The forward pass of `logWishartPrior`'s loop: the rows of every component, stacked. -/
def wishartP {k d : Nat} (qdiag : R^[k, d]) (l : R^[k, triSize d]) :
    Tensor (R^[d]) (Fin k) × Tensor (R^[triSize d]) (Fin k) := Id.run do
  let mut tape := TapeStack.empty (WishartTape R d) k
  for_all_fast h : ik in 0...k do
    let fik := finOfMem ik h
    let rq : R^[d] := Tensor.ofFn fun j => qdiag[(fik, j)]
    let rl : R^[triSize d] := Tensor.ofFn fun p => l[(fik, p)]
    tape := TapeStack.set tape fik (rq, rl)
  return tape

/-- The backward pass of `logWishartPrior` from the stack at the seed `dy`: `−dy` into the loop,
the components reversed, each writing into `(dsumQs, dqdiag, dl)` in place. -/
def wishartB {k d : Nat} (m : Nat) (gamma : R)
    (tape : Tensor (R^[d]) (Fin k) × Tensor (R^[triSize d]) (Fin k)) (dy : R) :
    R^[k] × R^[k, d] × R^[k, triSize d] := Id.run do
  let da := -dy
  let y₁ := gamma * gamma / 2
  let y₅ : R := (m : R)
  let mut dx : R^[k] × R^[k, d] × R^[k, triSize d] := 0
  for_all_fast h : kk in 0...k do
    let ik := (finOfMem kk h).rev
    let t : WishartTape R d := TapeStack.get tape ik
    let rq := t.1
    let rl := t.2
    let dy₁ := y₁ * da
    let da₁ := dy₁ • rq + dy₁ • rq
    let mut dqd := dx.2.1
    for_all_fast hj : j in 0...d do
      let fj := finOfMem j hj
      dqd := dqd.set (ik, fj) (dqd[(ik, fj)] + da₁[fj])
    let da₂ := dy₁ • rl + dy₁ • rl
    let mut dl := dx.2.2
    for_all_fast hp : p in 0...(triSize d) do
      let fp := finOfMem p hp
      dl := dl.set (ik, fp) (dl[(ik, fp)] + da₂[fp])
    let dy' := -da
    let dy₁' := y₅ * dy'
    let ds := dx.1.set ik (dx.1[ik] + dy₁')
    dx := (ds, dqd, dl)
  return dx

/-- The backward pass of `expEntries` from its tape, the output `qdiag` by reference:
`dq[i] += dy[i] * qdiag[i]` from zero. -/
def expEntriesB {k d : Nat} (qdiag : R^[k, d]) (dy : R^[k, d]) : R^[k, d] :=
  Fin.foldl (k * d) (fun (dx : R^[k, d]) j =>
    let i : Fin k × Fin d := IndexType.fromFin j
    dx.set i (dx[i] + dy[i] * qdiag[i])) 0

/-- The backward pass of `rowSums` (tape `Unit`): `dy[i]` into every entry of row `i` from zero. -/
def rowSumsB {k d : Nat} (dy : R^[k]) : R^[k, d] := Id.run do
  let mut dx : R^[k, d] := 0
  for_all_fast h : i in 0...k do
    let fi := finOfMem i h
    let dyi := dy[fi]
    for_all_fast hj : kk in 0...d do
      let j := (finOfMem kk hj).rev
      dx := dx.set (fi, j) (dx[(fi, j)] + dyi)
  return dx

/-! ### The jacobian -/

/-- `gmm/jacobian` in tape form with the points' stack `S`: the four `let` values' forward passes
with their tapes, then the closure form's backward pass in its order (the log-sum-exp of `α`, the
prior, the points, the row sums, the exponentials). -/
def jacobianTapeWith {d k n : Nat} {S : Type} [TapeStack (PointTape R d (k + 1)) n S]
    (alpha : R^[k + 1]) (mu q : R^[k + 1, d]) (l : R^[k + 1, triSize d]) (x : R^[n, d]) (m : Nat)
    (gamma : R) : Params (Rs := Rs) R d k :=
  let qdiag := expEntries q
  let sumQs := rowSums q
  let as := alpha + sumQs
  let points : S := sumPointsP (as, mu) (qdiag, l) x
  let prior := wishartP qdiag l
  -- backward from the seed `1`
  let dy₁ : R := -1
  let dy₂ := (n : R) * dy₁
  let dz := dy₂ • alpha.softmax
  let (daW, dbW, dcW) := wishartB (k := k + 1) m gamma prior 1
  let ((das, dmu), (dqdP, dlP)) := sumPointsB (n := n) (qdiag, l) points 1
  let dalpha := dz + das
  let dsumQs := daW + das
  let dqdiag := dbW + dqdP
  let dl := dcW + dlP
  let dqRows := rowSumsB (d := d) dsumQs
  let dqExp := expEntriesB qdiag dqdiag
  let dq := dqRows + dqExp
  ((dalpha, dmu), (dq, dl))

/-- `gmm/jacobian` in tape form, the points' tapes copied into the dense stacks. -/
def jacobianTape {d k n : Nat} (alpha : R^[k + 1]) (mu q : R^[k + 1, d]) (l : R^[k + 1, triSize d])
    (x : R^[n, d]) (m : Nat) (gamma : R) : Params (Rs := Rs) R d k :=
  jacobianTapeWith (S := Tensor (R^[k + 1]) (Fin n) ×
    (Tensor (Tensor (R^[d]) (Fin (k + 1))) (Fin n) × Tensor (Tensor (R^[d]) (Fin (k + 1))) (Fin n)))
    alpha mu q l x m gamma

/-- `gmm/jacobian` in tape form, the points' tapes by reference in a `Vector`. -/
def jacobianTapeRef {d k n : Nat} (alpha : R^[k + 1]) (mu q : R^[k + 1, d])
    (l : R^[k + 1, triSize d]) (x : R^[n, d]) (m : Nat) (gamma : R) : Params (Rs := Rs) R d k :=
  letI : TapeStack (PointTape R d (k + 1)) n (Vector (PointTape R d (k + 1)) n) :=
    TapeStack.vector
  jacobianTapeWith (S := Vector (PointTape R d (k + 1)) n) alpha mu q l x m gamma

end NumLeanADNumLeanTests.Tape.Gmm
