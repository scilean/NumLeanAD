/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Llsq
public import NumLeanADGradBench.Ode

@[expose] public section

/-!
# Hand-written tape-form gradients: `llsq` and the RK4 step of `ode`

The programs the tape rules (`NumLeanAD/AD/Tape/*.lean`, `NumLeanAD/Rules/NumLean/Tape/*.lean`) would
produce for two GradBench gradients, written by hand in the shape of the rules so that their run
time can be measured against the closure form the engine emits today (`Llsq.gradient`,
`Ode.gradient`; `Benchmarks/NumLeanADTapeBench.lean`). Over `[RealModelOps R Rs]`, run at `Float64`.

`llsq`: `y = ½ Σ_i (sign t_i − horner x t_i)²`. The outer sum's step tapes `t_i` and the residual
`r_i` (the operands of `r * r` and of Horner's backward pass): a `TapeStack (R × R) n`, that is
`R^[n] × R^[n]`. Horner's step `acc * t + x[j]` is a `*` with one operand the loop constant `t`
and a `getElem`, so its tape is `Unit` once the dead operand `acc` (its cotangent would flow into
`t`, a constant of the step) is dropped and `t` is read from the enclosing step's tape:
`gradientTape`. `gradientTapeAcc` is the same program with the mechanical tape of `*`, the
operand `acc` stored per Horner step in an `R^[m]` stack and read back (`dt` accumulated and
dropped, as the `const` rule drops it), the cost of a tape an emitter does not prune.

`ode`: `rk4StepP`/`rk4StepB`, the step's tape its five tensor operands (`x` and the four stage
inputs, what `odeFun`'s backward pass reads); `odeGradientTape` folds the steps with the tape in
a `TapeStack` (five stacked `Tensor (R^[n]) (Fin s)`), the backward pass the loop over the
reversed range, as `forAllInAcc.arg_initf.HasRevFDerivTape_rule` states.
-/

namespace NumLeanADNumLeanTests.Tape

open NumLean NumLeanAD
open NumLeanADGradBench.Llsq (node sign horner)
open NumLeanADGradBench.Ode (odeFun)

variable {R Rs : Type} [RealModelOps R Rs]

/-! ### `llsq` -/

/-- `llsq/gradient` in tape form: the forward pass tapes `(t_i, r_i)`, the backward pass runs the
outer loop reversed and, for each `i`, Horner's backward pass with the tape `Unit` and the
constant `t_i`. -/
def gradientTape {m : Nat} (x : R^[m]) (n : Nat) : R^[m] := Id.run do
  -- forward: the sum (dropped: only its tape is read) and the step tapes
  let mut ts : R^[n] := 0
  let mut rs : R^[n] := 0
  for_all_fast h : i in 0...n do
    let fi := finOfMem i h
    let t := node (R := R) n fi
    let r := sign t - horner x t
    ts := ts.set fi t
    rs := rs.set fi r
  -- backward: `d(acc / 2) = 1` seeds `dacc = 1 / 2`
  let dacc : R := 1 / 2
  let mut dx : R^[m] := 0
  for_all_fast h : k in 0...n do
    let i := (finOfMem k h).rev
    let t := ts[i]
    let r := rs[i]
    -- `r * r`: both operands `r`; `sign t - horner`: the second operand negated
    let dr := r * dacc + r * dacc
    let mut da := -dr
    -- Horner's steps `acc * t + x[j]` reversed: the step read `x[j]` at `j = k'`, so the
    -- cotangent `da` lands at `x[k']` and `da * t` is passed to the previous step
    for_all_fast h' : k' in 0...m do
      let j := finOfMem k' h'
      dx := dx.set j (dx[j] + da)
      da := da * t
  return dx

/-- `gradientTape` with the mechanical tape of `*` in Horner's step: the operand `acc` stored in
an `R^[m]` stack per outer step and read back by the backward pass (its product with `da` is the
cotangent of `t`, which the `const` rule drops). -/
def gradientTapeAcc {m : Nat} (x : R^[m]) (n : Nat) : R^[m] := Id.run do
  let mut ts : R^[n] := 0
  let mut rs : R^[n] := 0
  let mut accs : Tensor (R^[m]) (Fin n) := 0
  for_all_fast h : i in 0...n do
    let fi := finOfMem i h
    let t := node (R := R) n fi
    let mut acc : R := 0
    let mut st : R^[m] := 0
    for_all_fast h' : j in 0...m do
      let fj := finOfMem j h'
      st := st.set fj acc
      acc := acc * t + x[fj.rev]
    let r := sign t - acc
    ts := ts.set fi t
    rs := rs.set fi r
    accs := accs.set fi st
  let dacc : R := 1 / 2
  let mut dx : R^[m] := 0
  let mut dt : R := 0
  for_all_fast h : k in 0...n do
    let i := (finOfMem k h).rev
    let t := ts[i]
    let r := rs[i]
    let st := accs[i]
    let dr := r * dacc + r * dacc
    let mut da := -dr
    for_all_fast h' : k' in 0...m do
      let j := finOfMem k' h'
      dx := dx.set j (dx[j] + da)
      dt := dt + da * st[j.rev]
      da := da * t
  return dx

/-! ### The RK4 step of `ode` -/

/-- The tape of one RK4 step: `x` and the four stage inputs `y`, `y₂`, `y₃`, `y₄`, the operands of
the four `odeFun` calls. -/
abbrev Rk4Tape (R : Type) {Rs : Type} [RealModelOps R Rs] (n : Nat) : Type :=
  R^[n] × R^[n] × R^[n] × R^[n] × R^[n]

/-- The forward pass of `rk4Step`: the new `y` and the tape. -/
def rk4StepP {n : Nat} (x : R^[n]) (h : R) (y : R^[n]) : R^[n] × Rk4Tape R n :=
  let k1 := odeFun x y
  let y2 := y + (h / 2) • k1
  let k2 := odeFun x y2
  let y3 := y + (h / 2) • k2
  let k3 := odeFun x y3
  let y4 := y + h • k3
  let k4 := odeFun x y4
  (y + (h / 6) • (k1 + (2 : R) • k2 + (2 : R) • k3 + k4), (x, y, y2, y3, y4))

/-- The backward pass of `odeFun x y` (`z₀ = x₀`, `zᵢ = xᵢ y_{i−1}`), accumulating: `dxᵢ += dzᵢ
y_{i−1}` (`dx₀ += dz₀`), `dy_{i−1} += dzᵢ xᵢ`. -/
def odeFunB {n : Nat} (x y dz dx dy : R^[n]) : R^[n] × R^[n] :=
  let dx := dx + Tensor.ofFn fun i : Fin n =>
    if i.val = 0 then dz[i] else dz[i] * y[(⟨i.val - 1, by omega⟩ : Fin n)]
  let dy := dy + Tensor.ofFn fun i : Fin n =>
    if hi : i.val + 1 < n then dz[(⟨i.val + 1, hi⟩ : Fin n)] * x[(⟨i.val + 1, hi⟩ : Fin n)] else 0
  (dx, dy)

/-- The backward pass of `rk4Step` from its tape, accumulating into `(dx, dy)`: the stages in
reverse, each `odeFun` pulled back through `odeFunB` at its taped operands. -/
def rk4StepB {n : Nat} (h : R) (t : Rk4Tape R n) (dout dx dy : R^[n]) : R^[n] × R^[n] :=
  match t with
  | (x, y, y2, y3, y4) =>
    let dy := dy + dout
    let c6 := h / 6
    let c3 := h / 3
    let (dx, dy4) := odeFunB x y4 (c6 • dout) dx 0
    let dy := dy + dy4
    let dk3 := c3 • dout + h • dy4
    let (dx, dy3) := odeFunB x y3 dk3 dx 0
    let dy := dy + dy3
    let dk2 := c3 • dout + (h / 2) • dy3
    let (dx, dy2) := odeFunB x y2 dk2 dx 0
    let dy := dy + dy2
    let dk1 := c6 • dout + (h / 2) • dy2
    odeFunB x y dk1 dx dy

/-- `ode/gradient` in tape form: `s` steps forward with the tapes in a `TapeStack` (five stacked
`Tensor (R^[n+1]) (Fin s)`), the seed the last component, `s` steps of `rk4StepB` backward. -/
def odeGradientTape {n : Nat} (x : R^[n + 1]) (s : Nat) : R^[n + 1] := Id.run do
  let h : R := 2 / (s : R)
  let mut y : R^[n + 1] := Tensor.replicate 0
  let mut tape := TapeStack.empty (Rk4Tape R (n + 1)) s
  for_all_fast hi : i in 0...s do
    let (y', t) := rk4StepP x h y
    y := y'
    tape := TapeStack.set tape (finOfMem i hi) t
  let mut dx : R^[n + 1] := 0
  let mut dy : R^[n + 1] := (0 : R^[n + 1]).set ⟨n, by omega⟩ 1
  for_all_fast hk : k in 0...s do
    let i := (finOfMem k hk).rev
    let (dx', dy') := rk4StepB h (TapeStack.get tape i) dy dx 0
    dx := dx'
    dy := dy'
  return dx

end NumLeanADNumLeanTests.Tape
