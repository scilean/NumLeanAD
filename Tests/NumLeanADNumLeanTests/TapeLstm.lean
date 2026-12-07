/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Lstm

@[expose] public section

/-!
# Hand-written tape-form gradient: `lstm`

`Lstm.jacobian` in the shape of the tape rules, to be measured against the closure form in
`tapebench`. The step loop is the `ode` case: one primitive call (`stepBody`) per step on the loop
state `(total, state)`, with tensors `R^[l, 2, b]` and `R^[b]` per step.

The tape of a step, what the primitives' backward passes read (`#print` of their `revDeriv`s):

* per layer `i` (`layerBody`, stacked over `l`): the layer's inputs `h`, `c` (the rows of the state,
  `readLayer`'s `ofFn` copies) and `input`; `cellStep`'s intermediates `exp(−pre_f)`, `1 + exp`, the
  forget gate `f`, the same three for the input gate `g`, and `u = tanh pre_u`; the new cell;
  `hiddenStep`'s `exp(−pre_o)`, `1 + exp`, the output gate `o` and `tanh cell'`. `W` is a loop
  constant (hoisted), `readLayer` and `writeLayer` tape nothing. The fifteen `R^[b]` are laid out
  as the rules' four groups, each a slab `Tensor (R^[b]) (Fin k)` (`LayerTape`): a product of
  fifteen tensors is beyond what the `TapeStack` instance search resolves, a product of four slabs
  is not.
* the step: the scaled input's source `inp` (`inScale`), the last hidden state `hL` (`outAffine`),
  `ypred` and `gold` (`stepLoss`), one slab of four, and the scalar `Σ exp ypred + 2` (`exp ypred`
  is recomputed by the `sumExp` rule, whose tape is its input).

The closure form recomputes every gate (`exp`, `tanh`, the divisions) in the backward pass, once
per element; the tape form reads them from the stack. Two backward passes of a step are given:
`stepB` pulls the cotangents of the hidden output and of the state through the layers together
(one pass, the `let` rule's shape, within rounding of the closure form), and `stepB2` mirrors the
closure form exactly, which pulls `(dh, 0)` and then `(0, dstate)` through the layer loop in two
passes because the loop's result is consumed through two projections (`a.1` by `outAffine`,
`a.2` as the new state); `stepB2` is identical to the last bit. The stacks are parameters: the
dense `Tensor` storage copies the layer slabs per layer and the step's tapes per step, `Vector`
(`TapeStack.vector`) keeps references.
-/

namespace NumLeanADNumLeanTests.Tape.Lstm

open NumLean NumLeanAD
open NumLeanADGradBench.Lstm (Params writeLayer inScale outAffine weight bias forget ingate
  outgate change hiddenIx cellIx inWeight outWeight outBias)

variable {R Rs : Type} [RealModelOps R Rs]

/-! ### One layer -/

/-- The tape of one layer: the slabs `(h, c, input)`, `(ef, onef, f, eg, oneg, g, u)`, the new
cell, `(eo, oneo, o, tc)`. -/
abbrev LayerTape (R : Type) {Rs : Type} [RealModelOps R Rs] (b : Nat) : Type :=
  Tensor (R^[b]) (Fin 3) × Tensor (R^[b]) (Fin 7) × R^[b] × Tensor (R^[b]) (Fin 4)

/-- The forward pass of `cellStep W i ((h, c), input)` with its intermediates, one loop over `j`:
the new cell and the slab `(ef, onef, f, eg, oneg, g, u)`. -/
def cellStepP {l b : Nat} (W : R^[l, 2, 4, b]) (i : Fin l) (hid cel input : R^[b]) :
    R^[b] × Tensor (R^[b]) (Fin 7) := Id.run do
  let mut cell : R^[b] := 0
  let mut efs : R^[b] := 0
  let mut onefs : R^[b] := 0
  let mut fs : R^[b] := 0
  let mut egs : R^[b] := 0
  let mut onegs : R^[b] := 0
  let mut gs : R^[b] := 0
  let mut us : R^[b] := 0
  for_all_fast hj : j in 0...b do
    let fj := finOfMem j hj
    let pf := input[fj] * W[(i, weight, forget, fj)] + W[(i, bias, forget, fj)]
    let ef := ROps.exp (-pf)
    let onef := 1 + ef
    let f := 1 / onef
    let part := cel[fj] * f
    let pg := hid[fj] * W[(i, weight, ingate, fj)] + W[(i, bias, ingate, fj)]
    let eg := ROps.exp (-pg)
    let oneg := 1 + eg
    let g := 1 / oneg
    let pu := hid[fj] * W[(i, weight, change, fj)] + W[(i, bias, change, fj)]
    let u := ROps.tanh pu
    cell := cell.set fj (part + g * u)
    efs := efs.set fj ef
    onefs := onefs.set fj onef
    fs := fs.set fj f
    egs := egs.set fj eg
    onegs := onegs.set fj oneg
    gs := gs.set fj g
    us := us.set fj u
  let slab : Tensor (R^[b]) (Fin 7) := 0
  let slab := slab.set 0 efs |>.set 1 onefs |>.set 2 fs |>.set 3 egs |>.set 4 onegs |>.set 5 gs
    |>.set 6 us
  return (cell, slab)

/-- The backward pass of `cellStep` from its tape, `(dW, ((dh, dc), dinput))` from zero, the
closure form's operations in its order. -/
def cellStepB {l b : Nat} (W : R^[l, 2, 4, b]) (i : Fin l) (hid cel input : R^[b])
    (t : Tensor (R^[b]) (Fin 7)) (dy : R^[b]) : R^[l, 2, 4, b] × (R^[b] × R^[b]) × R^[b] :=
  Id.run do
  let efs := t[(0 : Fin 7)]
  let onefs := t[(1 : Fin 7)]
  let fs := t[(2 : Fin 7)]
  let egs := t[(3 : Fin 7)]
  let onegs := t[(4 : Fin 7)]
  let gs := t[(5 : Fin 7)]
  let us := t[(6 : Fin 7)]
  let mut dW : R^[l, 2, 4, b] := 0
  let mut dh : R^[b] := 0
  let mut dc : R^[b] := 0
  let mut dinput : R^[b] := 0
  for_all_fast hj : j in 0...b do
    let fj := finOfMem j hj
    let dyi := dy[fj]
    let dy₁ := cel[fj] * dyi
    let dy₂ := fs[fj] * dyi
    let s := (onefs[fj] ^ 2)⁻¹
    let dy₁ := -s * dy₁
    let dy' := dy₁ * efs[fj]
    let dy' := -dy'
    let dy₁ := input[fj] * dy'
    let dy₂₁ := W[(i, weight, forget, fj)] * dy'
    dW := dW.set (i, weight, forget, fj) (dW[(i, weight, forget, fj)] + dy₁)
    dinput := dinput.set fj (dinput[fj] + dy₂₁)
    dW := dW.set (i, bias, forget, fj) (dW[(i, bias, forget, fj)] + dy')
    dc := dc.set fj (dc[fj] + dy₂)
    let dy₁ := gs[fj] * dyi
    let dy₂ := us[fj] * dyi
    let dy' := dy₁ * (1 - us[fj] * us[fj])
    let dy₁ := hid[fj] * dy'
    let dy₂₂ := W[(i, weight, change, fj)] * dy'
    dW := dW.set (i, weight, change, fj) (dW[(i, weight, change, fj)] + dy₁)
    dh := dh.set fj (dh[fj] + dy₂₂)
    dW := dW.set (i, bias, change, fj) (dW[(i, bias, change, fj)] + dy')
    let s := (onegs[fj] ^ 2)⁻¹
    let dy₁ := -s * dy₂
    let dy' := dy₁ * egs[fj]
    let dy' := -dy'
    let dy₁ := hid[fj] * dy'
    let dy₂ := W[(i, weight, ingate, fj)] * dy'
    dW := dW.set (i, weight, ingate, fj) (dW[(i, weight, ingate, fj)] + dy₁)
    dh := dh.set fj (dh[fj] + dy₂)
    dW := dW.set (i, bias, ingate, fj) (dW[(i, bias, ingate, fj)] + dy')
  return (dW, (dh, dc), dinput)

/-- The forward pass of `hiddenStep W i (input, cell')` with its intermediates: the new hidden
state and the slab `(eo, oneo, o, tc)`. -/
def hiddenStepP {l b : Nat} (W : R^[l, 2, 4, b]) (i : Fin l) (input cell : R^[b]) :
    R^[b] × Tensor (R^[b]) (Fin 4) := Id.run do
  let mut hidn : R^[b] := 0
  let mut eos : R^[b] := 0
  let mut oneos : R^[b] := 0
  let mut os : R^[b] := 0
  let mut tcs : R^[b] := 0
  for_all_fast hj : j in 0...b do
    let fj := finOfMem j hj
    let po := input[fj] * W[(i, weight, outgate, fj)] + W[(i, bias, outgate, fj)]
    let eo := ROps.exp (-po)
    let oneo := 1 + eo
    let o := 1 / oneo
    let tc := ROps.tanh cell[fj]
    hidn := hidn.set fj (o * tc)
    eos := eos.set fj eo
    oneos := oneos.set fj oneo
    os := os.set fj o
    tcs := tcs.set fj tc
  let slab : Tensor (R^[b]) (Fin 4) := 0
  let slab := slab.set 0 eos |>.set 1 oneos |>.set 2 os |>.set 3 tcs
  return (hidn, slab)

/-- The backward pass of `hiddenStep` from its tape, `(dW, (dinput, dcell'))` from zero. -/
def hiddenStepB {l b : Nat} (W : R^[l, 2, 4, b]) (i : Fin l) (input : R^[b])
    (t : Tensor (R^[b]) (Fin 4)) (dy : R^[b]) : R^[l, 2, 4, b] × R^[b] × R^[b] := Id.run do
  let eos := t[(0 : Fin 4)]
  let oneos := t[(1 : Fin 4)]
  let os := t[(2 : Fin 4)]
  let tcs := t[(3 : Fin 4)]
  let mut dW : R^[l, 2, 4, b] := 0
  let mut dinput : R^[b] := 0
  let mut dcell : R^[b] := 0
  for_all_fast hj : j in 0...b do
    let fj := finOfMem j hj
    let dyi := dy[fj]
    let dy₁ := os[fj] * dyi
    let dy₂ := tcs[fj] * dyi
    let dy' := dy₁ * (1 - tcs[fj] * tcs[fj])
    dcell := dcell.set fj (dcell[fj] + dy')
    let s := (oneos[fj] ^ 2)⁻¹
    let dy₁ := -s * dy₂
    let dy' := dy₁ * eos[fj]
    let dy' := -dy'
    let dy₁ := input[fj] * dy'
    let dy₂ := W[(i, weight, outgate, fj)] * dy'
    dW := dW.set (i, weight, outgate, fj) (dW[(i, weight, outgate, fj)] + dy₁)
    dinput := dinput.set fj (dinput[fj] + dy₂)
    dW := dW.set (i, bias, outgate, fj) (dW[(i, bias, outgate, fj)] + dy')
  return (dW, dinput, dcell)

/-- The backward pass of `readLayer st i` (tape `Unit`): the two rows written into the zero
cotangent of the state. -/
def readLayerB {l b : Nat} (i : Fin l) (dh dc : R^[b]) : R^[l, 2, b] := Id.run do
  let mut dst : R^[l, 2, b] := 0
  for_all_fast hj : j in 0...b do
    let fj := finOfMem j hj
    dst := dst.set (i, hiddenIx, fj) (dst[(i, hiddenIx, fj)] + dh[fj])
  for_all_fast hj : j in 0...b do
    let fj := finOfMem j hj
    dst := dst.set (i, cellIx, fj) (dst[(i, cellIx, fj)] + dc[fj])
  return dst

/-- The backward pass of `writeLayer st hc i` (tape `Unit`): the cotangent routed by index into
`(dst, (dhidden, dcell))` from zero, over the flat index as the closure form does. -/
def writeLayerB {l b : Nat} (i : Fin l) (dy : R^[l, 2, b]) : R^[l, 2, b] × R^[b] × R^[b] :=
  Fin.foldl (l * (2 * b)) (fun (dx : R^[l, 2, b] × R^[b] × R^[b]) j =>
    let idx : Fin l × Fin 2 × Fin b := IndexType.fromFin j
    let dyi := dy[idx]
    if idx.1 = i then
      if idx.2.1 = hiddenIx then (dx.1, dx.2.1.set idx.2.2 (dx.2.1[idx.2.2] + dyi), dx.2.2)
      else (dx.1, dx.2.1, dx.2.2.set idx.2.2 (dx.2.2[idx.2.2] + dyi))
    else (dx.1.set idx (dx.1[idx] + dyi), dx.2)) 0

/-- The forward pass of `layerBody W (input, st) i`: the new `(hidden', state')` and the layer's
tape. -/
def layerP {l b : Nat} (W : R^[l, 2, 4, b]) (input : R^[b]) (st : R^[l, 2, b]) (i : Fin l) :
    (R^[b] × R^[l, 2, b]) × LayerTape R b :=
  let hid : R^[b] := Tensor.ofFn fun j => st[(i, hiddenIx, j)]
  let cel : R^[b] := Tensor.ofFn fun j => st[(i, cellIx, j)]
  let (cell, tc) := cellStepP W i hid cel input
  let (hidn, th) := hiddenStepP W i input cell
  let st' := writeLayer st (hidn, cell) i
  let ins : Tensor (R^[b]) (Fin 3) := 0
  let ins := ins.set 0 hid |>.set 1 cel |>.set 2 input
  ((hidn, st'), (ins, tc, cell, th))

/-- The backward pass of `layerBody` from its tape at the cotangent `(dhidden', dstate')`:
`(dW, (dinput, dstate))`, the closure form's order (`writeLayer`, `hiddenStep`, `cellStep`,
`readLayer`, the two `dW`s added). -/
def layerB {l b : Nat} (W : R^[l, 2, 4, b]) (i : Fin l) (t : LayerTape R b) (dhidden : R^[b])
    (dstate : R^[l, 2, b]) : R^[l, 2, 4, b] × R^[b] × R^[l, 2, b] :=
  let (ins, tc, _cell, th) := t
  let hid := ins[(0 : Fin 3)]
  let cel := ins[(1 : Fin 3)]
  let input := ins[(2 : Fin 3)]
  let (dstO, dhW, dcW) := writeLayerB i dstate
  let dh' := dhidden + dhW
  let (dW₂, dinp₂, dcell₂) := hiddenStepB W i input th dh'
  let dc' := dcW + dcell₂
  let (dW₁, (dh, dc), dinp₁) := cellStepB W i hid cel input tc dc'
  let dW := dW₂ + dW₁
  let dstR := readLayerB i dh dc
  let dst := dstO + dstR
  let dinp := dinp₂ + dinp₁
  (dW, dinp, dst)

/-! ### One step -/

/-- The tape of a step: the layers' stack, the slab `(inp, hL, ypred, gold)`, `Σ exp ypred + 2`. -/
abbrev StepTape (R : Type) {Rs : Type} [RealModelOps R Rs] (b : Nat) (Sl : Type) : Type :=
  Sl × Tensor (R^[b]) (Fin 4) × R

/-- The forward pass of `stepBody (W, E) (total, st) seq t` with the layers' tapes in `Sl`: the new
state (the total is dead in the gradient and dropped) and the step's tape. -/
def stepP {l b c : Nat} {Sl : Type} [TapeStack (LayerTape R b) l Sl] (W : R^[l, 2, 4, b])
    (E : R^[3, b]) (st : R^[l, 2, b]) (seq : R^[c + 1, b]) (t : Fin c) :
    R^[l, 2, b] × StepTape R b Sl := Id.run do
  let inp : R^[b] := Tensor.ofFn fun j => seq[(t.castSucc, j)]
  let mut input := inScale E inp
  let mut state := st
  let mut layers : Sl := TapeStack.empty (LayerTape R b) l
  for_all_fast hi : i in 0...l do
    let fi := finOfMem i hi
    let ((hidn, st'), tape) := layerP W input state fi
    input := hidn
    state := st'
    layers := TapeStack.set layers fi tape
  let ypred := outAffine E input
  let gold : R^[b] := Tensor.ofFn fun j => seq[(t.succ, j)]
  let se := ypred.sumExp + 2
  let slab : Tensor (R^[b]) (Fin 4) := 0
  let slab := slab.set 0 inp |>.set 1 input |>.set 2 ypred |>.set 3 gold
  return (state, (layers, slab, se))

/-- The backward pass of `stepLoss ypred gold` from its tape at the seed `dy`. -/
def stepLossB {b : Nat} (ypred gold : R^[b]) (se : R) (dy : R) : R^[b] :=
  let dz := dy • gold
  let dz₁ := -dz
  let dy := dz₁.dot (Tensor.replicate 1)
  let dy := dy * se⁻¹
  let dx := dy • (Tensor.ofFn fun i => ROps.exp ypred[i])
  dz + dx

/-- The backward pass of `outAffine E h` from its tape `h`: `(dE, dh)` from zero. -/
def outAffineB {b : Nat} (E : R^[3, b]) (hL : R^[b]) (dy : R^[b]) : R^[3, b] × R^[b] := Id.run do
  let mut dE : R^[3, b] := 0
  let mut dh : R^[b] := 0
  for_all_fast hj : j in 0...b do
    let fj := finOfMem j hj
    let dyi := dy[fj]
    let dy₁ := hL[fj] * dyi
    let dy₂ := E[(outWeight, fj)] * dyi
    dE := dE.set (outWeight, fj) (dE[(outWeight, fj)] + dy₁)
    dh := dh.set fj (dh[fj] + dy₂)
    dE := dE.set (outBias, fj) (dE[(outBias, fj)] + dyi)
  return (dE, dh)

/-- The backward pass of `inScale E inp` from its tape `inp`: `dE` from zero. -/
def inScaleB {b : Nat} (inp : R^[b]) (dy : R^[b]) : R^[3, b] := Id.run do
  let mut dE : R^[3, b] := 0
  for_all_fast hj : j in 0...b do
    let fj := finOfMem j hj
    dE := dE.set (inWeight, fj) (dE[(inWeight, fj)] + inp[fj] * dy[fj])
  return dE

/-- The layers' backward pass from the stack at the cotangent `(dinput, dstate)`, accumulating
`dW` as the closure form does (`dW := dW + dW_i`, last layer first). -/
def layersB {l b : Nat} {Sl : Type} [TapeStack (LayerTape R b) l Sl] (W : R^[l, 2, 4, b])
    (layers : Sl) (dW : R^[l, 2, 4, b]) (dinput : R^[b]) (dstate : R^[l, 2, b]) :
    R^[l, 2, 4, b] × R^[b] × R^[l, 2, b] := Id.run do
  let mut dW := dW
  let mut dinput := dinput
  let mut dstate := dstate
  for_all_fast hk : kk in 0...l do
    let i := (finOfMem kk hk).rev
    let (dWi, dinp, dst) := layerB W i (TapeStack.get layers i) dinput dstate
    dW := dW + dWi
    dinput := dinp
    dstate := dst
  return (dW, dinput, dstate)

/-- The backward pass of a step from its tape at the cotangent `(dtotal, dstate)`: the loss, the
output map, the layers in one pass with `(dh, dstate)`, the input scaling; `((dW, dE), (dtotal,
dstate))`. -/
def stepB {l b : Nat} {Sl : Type} [TapeStack (LayerTape R b) l Sl] (W : R^[l, 2, 4, b])
    (E : R^[3, b]) (t : StepTape R b Sl) (dtotal : R) (dstate : R^[l, 2, b]) :
    (R^[l, 2, 4, b] × R^[3, b]) × R × R^[l, 2, b] :=
  let (layers, slab, se) := t
  let inp := slab[(0 : Fin 4)]
  let hL := slab[(1 : Fin 4)]
  let ypred := slab[(2 : Fin 4)]
  let gold := slab[(3 : Fin 4)]
  let dw := -dtotal
  let dypred := stepLossB ypred gold se dw
  let (dE, dhL) := outAffineB E hL dypred
  let (dW, dinput, dst) := layersB W layers 0 dhL dstate
  let dE := dE + inScaleB inp dinput
  let dst := (0 : R^[l, 2, b]) + dst
  ((dW, dE), dtotal, dst)

/-- The backward pass of a step mirroring the closure form: the layers pulled back twice, with
`(dh, 0)` and then with `(0, dstate)`, the cotangents added as `stepBody.revDeriv` adds them. -/
def stepB2 {l b : Nat} {Sl : Type} [TapeStack (LayerTape R b) l Sl] (W : R^[l, 2, 4, b])
    (E : R^[3, b]) (t : StepTape R b Sl) (dtotal : R) (dstate : R^[l, 2, b]) :
    (R^[l, 2, 4, b] × R^[3, b]) × R × R^[l, 2, b] :=
  let (layers, slab, se) := t
  let inp := slab[(0 : Fin 4)]
  let hL := slab[(1 : Fin 4)]
  let ypred := slab[(2 : Fin 4)]
  let gold := slab[(3 : Fin 4)]
  let dw := -dtotal
  let dypred := stepLossB ypred gold se dw
  let (dE, dhL) := outAffineB E hL dypred
  let (dW, dinput₁, dst₁) := layersB W layers 0 dhL 0
  let dE := dE + inScaleB inp dinput₁
  let dst := (0 : R^[l, 2, b]) + dst₁
  let (dW, dinput₂, dst₂) := layersB W layers dW 0 dstate
  let dE := dE + inScaleB inp dinput₂
  let dst := dst + dst₂
  ((dW, dE), dtotal, dst)

/-! ### The jacobian -/

/-- `lstm/jacobian` in tape form with the layers' stack `Sl`, the steps' stack `Sc` and the step's
backward pass `stepBack`: `c` steps forward writing the tapes, the seed `1 / (b c)` on the total,
`c` steps backward adding `(dW, dE)` into the accumulator. -/
def jacobianTapeWith {l b c : Nat} {Sl Sc : Type} [TapeStack (LayerTape R b) l Sl]
    [TapeStack (StepTape R b Sl) c Sc]
    (stepBack : R^[l, 2, 4, b] → R^[3, b] → StepTape R b Sl → R → R^[l, 2, b] →
      (R^[l, 2, 4, b] × R^[3, b]) × R × R^[l, 2, b])
    (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b]) (seq : R^[c + 1, b]) :
    Params (Rs := Rs) R l b := Id.run do
  let mut state := state0
  let mut tapes : Sc := TapeStack.empty (StepTape R b Sl) c
  for_all_fast ht : t in 0...c do
    let ft := finOfMem t ht
    let (st', tape) := stepP W E state seq ft
    state := st'
    tapes := TapeStack.set tapes ft tape
  let dz : R := 1 * (1 / ((b * c : Nat) : R))
  let mut dtotal := dz
  let mut dstate : R^[l, 2, b] := 0
  let mut dx : R^[l, 2, 4, b] × R^[3, b] := 0
  for_all_fast hk : kk in 0...c do
    let t := (finOfMem kk hk).rev
    let (dP, dt, ds) := stepBack W E (TapeStack.get tapes t) dtotal dstate
    dx := (dx.1 + dP.1, dx.2 + dP.2)
    dtotal := dt
    dstate := ds
  return dx

/-- The dense stack of the layers' tapes. -/
abbrev LayerStack (R : Type) {Rs : Type} [RealModelOps R Rs] (b l : Nat) : Type :=
  Tensor (Tensor (R^[b]) (Fin 3)) (Fin l) × Tensor (Tensor (R^[b]) (Fin 7)) (Fin l) ×
    Tensor (R^[b]) (Fin l) × Tensor (Tensor (R^[b]) (Fin 4)) (Fin l)

/-- The dense stack of the steps' tapes over the dense layer stacks. -/
abbrev StepStack (R : Type) {Rs : Type} [RealModelOps R Rs] (b l c : Nat) : Type :=
  (Tensor (Tensor (Tensor (R^[b]) (Fin 3)) (Fin l)) (Fin c) ×
    Tensor (Tensor (Tensor (R^[b]) (Fin 7)) (Fin l)) (Fin c) ×
    Tensor (Tensor (R^[b]) (Fin l)) (Fin c) ×
    Tensor (Tensor (Tensor (R^[b]) (Fin 4)) (Fin l)) (Fin c)) ×
    Tensor (Tensor (R^[b]) (Fin 4)) (Fin c) × R^[c]

/-- `lstm/jacobian` in tape form, the tapes copied into the dense stacks, one backward pass
through the layers per step. -/
def jacobianTape {l b c : Nat} (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b])
    (seq : R^[c + 1, b]) : Params (Rs := Rs) R l b :=
  jacobianTapeWith (Sl := LayerStack R b l) (Sc := StepStack R b l c) stepB W E state0 seq

/-- `jacobianTape` with the closure form's two passes through the layers (`stepB2`). -/
def jacobianTape2 {l b c : Nat} (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b])
    (seq : R^[c + 1, b]) : Params (Rs := Rs) R l b :=
  jacobianTapeWith (Sl := LayerStack R b l) (Sc := StepStack R b l c) stepB2 W E state0 seq

/-- `lstm/jacobian` in tape form, the layers' and the steps' tapes by reference in `Vector`s, one
backward pass through the layers per step. -/
def jacobianTapeRef {l b c : Nat} (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b])
    (seq : R^[c + 1, b]) : Params (Rs := Rs) R l b :=
  letI : TapeStack (LayerTape R b) l (Vector (LayerTape R b) l) := TapeStack.vector
  letI : TapeStack (StepTape R b (Vector (LayerTape R b) l)) c
    (Vector (StepTape R b (Vector (LayerTape R b) l)) c) := TapeStack.vector
  jacobianTapeWith (Sl := Vector (LayerTape R b) l)
    (Sc := Vector (StepTape R b (Vector (LayerTape R b) l)) c) stepB W E state0 seq

end NumLeanADNumLeanTests.Tape.Lstm
