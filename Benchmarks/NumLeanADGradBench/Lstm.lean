/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `lstm`: the LSTM language-model loss

`cpp/gradbench/evals/lstm.hpp` (ADBench's `lstm.h`). Shapes follow the flat layout of the
reference: `W : R^[l, 2, 4, b]` is `main_params` as
`[layer, weight|bias, forget|ingate|outgate|change, j]`,
`E : R^[3, b]` is `extra_params` as `[in_weight|out_weight|out_bias, j]`, the state is
`R^[l, 2, b]` as `[layer, hidden|cell, j]`, and the sequence is `R^[c + 1, b]` (`c + 1` characters,
`c` prediction steps). Per step `t`: `ypred = predict(seq[t])`, `lse = log(Tensor.sumExp ypred + 2)`
(the reference's unshifted form, with its `+ 2`), `total −= Σ_j seq[t+1]_j (ypred_j − lse)` (the
sign folded into the accumulation); `loss = total / (b c)`.

Every piece is an AD primitive (`autodiff`, reverse rules only): the gates of a layer
(`cellStep`, `hiddenStep`, with `sigmoid` unfolded), the state's row read and write (`readLayer`, `writeLayer`), one layer
on the loop state `(input, state)` (`layerBody`), the affine input and output maps (`inScale`,
`outAffine`), the loss of a step (`stepLoss`) and one step of `lstm_predict` plus loss on the loop
state `(total, state)` (`stepBody`, with the layer loop `runLayers` unfolded into it); the step
loop is the objective's own `for_all_fast`. A primitive with one argument, a pair, accumulates its
pullback in place at a projection chain of the loop's variable (E17, not yet for several arguments):
hence `stepBody`'s `Ps`. The row read and write are primitives until tensors
have views (a NumLean gap). The jacobian is the gradient with respect to `(W, E)`.
-/

namespace NumLeanADGradBench.Lstm

open NumLean NumLeanAD

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R


/-! Index constants of the layouts (typed, so that `W[i, weight, forget, j]` is a `Fin` tuple). -/
abbrev weight : Fin 2 := 0
abbrev bias : Fin 2 := 1
abbrev forget : Fin 4 := 0
abbrev ingate : Fin 4 := 1
abbrev outgate : Fin 4 := 2
abbrev change : Fin 4 := 3
abbrev hiddenIx : Fin 2 := 0
abbrev cellIx : Fin 2 := 1
abbrev inWeight : Fin 3 := 0
abbrev outWeight : Fin 3 := 1
abbrev outBias : Fin 3 := 2

/-- The parameters `(main_params, extra_params)`, the differentiated input. -/
abbrev Params (R : Type) [RealModelOps R Rs] (l b : Nat) : Type := R^[l, 2, 4, b] × R^[3, b]

/-- `1 / (1 + exp(−x))`; unfolded into the gates (one level less in the chain of primitives, E13),
where the division's side condition `1 + exp(−x) ≠ 0` holds by positivity (`scalar_ne_zero`). -/
@[ad_inline] def sigmoid (x : R) : R := 1 / (1 + ROps.exp (-x))

/-- The new cell of layer `i` (`lstm_model`). -/
@[autodiff W hidden cell input (rules := rev)]
def cellStep {l b : Nat} (W : R^[l, 2, 4, b]) (i : Fin l) (hidden cell input : R^[b]) : R^[b] :=
  Tensor.ofFn fun j =>
    let f := sigmoid (input[j] * W[i, weight, forget, j] + W[i, bias, forget, j])
    let g := sigmoid (hidden[j] * W[i, weight, ingate, j] + W[i, bias, ingate, j])
    let u := ROps.tanh (hidden[j] * W[i, weight, change, j] + W[i, bias, change, j])
    cell[j] * f + g * u

/-- The new hidden state of layer `i`. -/
@[autodiff W input cell (rules := rev)]
def hiddenStep {l b : Nat} (W : R^[l, 2, 4, b]) (i : Fin l) (input cell : R^[b]) : R^[b] :=
  Tensor.ofFn fun j =>
    sigmoid (input[j] * W[i, weight, outgate, j] + W[i, bias, outgate, j]) * ROps.tanh cell[j]

/-- The `(hidden, cell)` of layer `i` of the state. -/
@[autodiff st (rules := rev)]
def readLayer {l b : Nat} (st : R^[l, 2, b]) (i : Fin l) : R^[b] × R^[b] :=
  (Tensor.ofFn fun j => st[i, hiddenIx, j], Tensor.ofFn fun j => st[i, cellIx, j])

/-- The state with layer `i` replaced by `hc`: its `2 b` entries written in place (`Tensor.set`,
the state unshared in the loop), not the whole state rebuilt (`l · 2 b` entries per layer and step);
the pullback reads and clears the same entries of the cotangent (`Rules/NumLean/Set.lean`). -/
@[autodiff st hc (rules := rev)]
def writeLayer {l b : Nat} (st : R^[l, 2, b]) (hc : R^[b] × R^[b]) (i : Fin l) : R^[l, 2, b] :=
  Id.run do
    let mut s := st
    for_all_fast h : j in 0...b do
      let j := finOfMem j h
      s := s.set (i, hiddenIx, j) hc.1[j]
      s := s.set (i, cellIx, j) hc.2[j]
    return s

/-- One layer of `lstm_predict` (`lstm_model`) on the loop state `(input, state)`: the gate
equations of layer `i` on `((hidden, cell), input)`, the state row rewritten, the new hidden state
as the next input. -/
@[autodiff W s (rules := rev)]
def layerBody {l b : Nat} (W : R^[l, 2, 4, b]) (s : R^[b] × R^[l, 2, b]) (i : Fin l) :
    R^[b] × R^[l, 2, b] :=
  let hc := readLayer s.2 i
  let cell' := cellStep W i hc.1 hc.2 s.1
  let hidden' := hiddenStep W i s.1 cell'
  (hidden', writeLayer s.2 (hidden', cell') i)

/-- The `l` layers of `lstm_predict` from `(x0, state)`; unfolded into `stepBody`. -/
@[ad_inline] def runLayers {l b : Nat} (W : R^[l, 2, 4, b]) (s0 : R^[b] × R^[l, 2, b]) :
    R^[b] × R^[l, 2, b] := Id.run do
  let mut s := s0
  for_all_fast h : i in 0...l do
    s := layerBody W s (finOfMem i h)
  return s


/-- `input ⊙ in_weight`; `input` is data. -/
@[autodiff E (rules := rev)]
def inScale {b : Nat} (E : R^[3, b]) (input : R^[b]) : R^[b] :=
  Tensor.ofFn fun j => input[j] * E[inWeight, j]

/-- `h ⊙ out_weight + out_bias`. -/
@[autodiff E h (rules := rev)]
def outAffine {b : Nat} (E : R^[3, b]) (h : R^[b]) : R^[b] :=
  Tensor.ofFn fun j => h[j] * E[outWeight, j] + E[outBias, j]

/-- The reference's loss term of one step, `Σ_j gold_j (ypred_j − lse)` with
`lse = log (Σ_j exp ypred_j + 2)` (the unshifted form with its `+ 2`); `gold` is data. The `log`'s
side condition holds by positivity. -/
@[autodiff ypred (rules := rev)]
def stepLoss {b : Nat} (ypred gold : R^[b]) : R :=
  gold.dot (ypred - Tensor.replicate (ROps.log (Tensor.sumExp ypred + 2)))

/-- One step `t` on the loop state `(total, state)`: `lstm_predict` from `seq[t]` (scale the
input, run the layers, apply the output affine map), then subtract the loss against `seq[t + 1]`.
One argument `Ps = (P, s)`, so that the pullback accumulates in place in the loop (E17). -/
@[autodiff Ps (rules := rev)]
def stepBody {l b c : Nat} (Ps : (R^[l, 2, 4, b] × R^[3, b]) × (R × R^[l, 2, b])) (seq : R^[c + 1, b])
    (t : Fin c) : R × R^[l, 2, b] :=
  let r := runLayers Ps.1.1 (inScale Ps.1.2 (Tensor.ofFn fun j => seq[t.castSucc, j]), Ps.2.2)
  let ypred := outAffine Ps.1.2 r.1
  (Ps.2.1 - stepLoss ypred (Tensor.ofFn fun j => seq[t.succ, j]), r.2)

/-- GradBench `lstm/objective`: the mean negative log-likelihood of the next character over `c`
steps. The differentiated inputs are `W` and `E`; `state0` and `seq` are data. -/
@[autodiff W E (rules := rev)]
def objective {l b c : Nat} (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b])
    (seq : R^[c + 1, b]) : R :=
  let r := Id.run do
    let mut s : R × R^[l, 2, b] := (0, state0)
    for_all_fast h : t in 0...c do
      s := stepBody ((W, E), s) seq (finOfMem t h)
    return s
  r.1 / ((b * c : Nat) : R)

/-- GradBench `lstm/jacobian`: the gradient of `objective` with respect to `(W, E)`. -/
def jacobian {l b c : Nat} (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b])
    (seq : R^[c + 1, b]) : Params R l b :=
  ∇! (W' := W) (E' := E), objective W' E' state0 seq

end NumLeanADGradBench.Lstm
