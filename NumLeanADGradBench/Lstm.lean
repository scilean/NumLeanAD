module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `lstm`: the LSTM language-model loss

`cpp/gradbench/evals/lstm.hpp` (ADBench's `lstm.h`). Shapes follow the flat layout of the
reference: `W : R^[l, 2, 4, b]` is `main_params` as `[layer, weight|bias, forget|ingate|outgate|change, j]`,
`E : R^[3, b]` is `extra_params` as `[in_weight|out_weight|out_bias, j]`, the state is
`R^[l, 2, b]` as `[layer, hidden|cell, j]`, and the sequence is `R^[c + 1, b]` (`c + 1` characters,
`c` prediction steps). Per step `t`: `ypred = predict(seq[t])`, `lse = log(Tensor.sumExp ypred + 2)`
(the reference's unshifted form, with its `+ 2`), `total −= Σ_j seq[t+1]_j (ypred_j − lse)` (the sign folded into the
accumulation); `loss = total / (b c)`. The `c` steps are a `for_all_fast` loop with the mutable
variables `total` and `state`; the `l` layers are a `for_all_fast` loop with the mutable variables
`input` (the layer input) and `st` (the state); the state tensor of a layer is rebuilt by
`Tensor.ofFn` with a branch on the index only.
-/

namespace NumLeanADGradBench.Lstm

open NumLean
open NumLeanAD (finOfMem)

variable {R Rs : Type} [RealModelOps R Rs]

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

/-- `1 / (1 + exp(−x))`. -/
def sigmoid (x : R) : R := 1 / (1 + ROps.exp (-x))

/-- `lstm_model`: the gate equations of layer `i` at every coordinate; `(hidden', cell')`. -/
def layerStep {l b : Nat} (W : R^[l, 2, 4, b]) (i : Fin l) (hidden cell input : R^[b]) :
    R^[b] × R^[b] :=
  let cell' : R^[b] := Tensor.ofFn fun j =>
    let f := sigmoid (input[j] * W[i, weight, forget, j] + W[i, bias, forget, j])
    let g := sigmoid (hidden[j] * W[i, weight, ingate, j] + W[i, bias, ingate, j])
    let u := ROps.tanh (hidden[j] * W[i, weight, change, j] + W[i, bias, change, j])
    cell[j] * f + g * u
  let hidden' : R^[b] := Tensor.ofFn fun j =>
    let o := sigmoid (input[j] * W[i, weight, outgate, j] + W[i, bias, outgate, j])
    o * ROps.tanh cell'[j]
  (hidden', cell')

/-- `lstm_predict`: scale the input, run the layers, apply the output affine map;
`(ypred, state')`. -/
def predict {l b : Nat} (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state : R^[l, 2, b])
    (input : R^[b]) : R^[b] × R^[l, 2, b] :=
  let x0 : R^[b] := Tensor.ofFn fun j => input[j] * E[inWeight, j]
  let r := Id.run do
    let mut input : R^[b] := x0
    let mut st : R^[l, 2, b] := state
    for_all_fast h : i in 0...l do
      let i := finOfMem i h
      let hidden : R^[b] := Tensor.ofFn fun j => st[i, hiddenIx, j]
      let cell : R^[b] := Tensor.ofFn fun j => st[i, cellIx, j]
      let hc := layerStep W i hidden cell input
      let st' : R^[l, 2, b] := Tensor.ofFn fun idx =>
        if idx.1 = i then (if idx.2.1 = hiddenIx then hc.1[idx.2.2] else hc.2[idx.2.2]) else st[idx]
      input := hc.1
      st := st'
    return (input, st)
  (Tensor.ofFn fun j => r.1[j] * E[outWeight, j] + E[outBias, j], r.2)

/-- GradBench `lstm/objective`: the mean negative log-likelihood of the next character over `c`
steps. The differentiated inputs are `W` and `E`; `state0` and `seq` are data. -/
def objective {l b c : Nat} (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b])
    (seq : R^[c + 1, b]) : R :=
  let r := Id.run do
    let mut total : R := 0
    let mut state := state0
    for_all_fast h : t in 0...c do
      let t := finOfMem t h
      let p := predict W E state (Tensor.ofFn fun j => seq[t.castSucc, j])
      let ypred := p.1
      let lse := ROps.log (Tensor.sumExp ypred + 2)
      let ynorm : R^[b] := Tensor.ofFn fun j => ypred[j] - lse
      let gold : R^[b] := Tensor.ofFn fun j => seq[t.succ, j]
      total := total - gold.dot ynorm
      state := p.2
    return (total, state)
  r.1 / ((b * c : Nat) : R)

-- AD rules the jacobian (w.r.t. `W`, `E`) needs: `for_all_fast` loops with two mutable variables
-- (the `MProd` states `MProd R (R^[l, 2, b])`, the tape of `c` steps, and `MProd (R^[b])
-- (R^[l, 2, b])`, the layers), `Tensor.ofFn`
-- (with an `ite` on the index), `getElem` with 2-, 3- and 4-component indices, `Tensor.sumExp`,
-- `Tensor.dot`, `ROps.exp`,
-- `ROps.log`, `ROps.tanh`, `sigmoid` (division, `exp`, `Neg.neg`), `HMul.hMul`, `HAdd.hAdd`,
-- `HSub.hSub`, `Prod.fst`/`Prod.snd`/`Prod.mk`.

end NumLeanADGradBench.Lstm
