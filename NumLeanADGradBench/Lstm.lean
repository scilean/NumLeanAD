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
loop is the objective's own `for_all_fast`. The loops have one mutable variable of product type, and a
primitive per loop body: the engine takes no `let` under a loop's binder, and a `let` whose
continuation holds a loop or an `ofFn` reading the variable is E10 (`ai/notes/numlean_gaps.md`),
so a body with `let`s is a primitive, whose rule the loop applies (`autodiff` makes each program
irreducible once its rules are proved, so the next level's proofs compare its calls by their
arguments, E13). The jacobian is the gradient with respect to `(W, E)`.
-/

namespace NumLeanADGradBench.Lstm

open NumLean NumLeanAD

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

/-- The parameters `(main_params, extra_params)`, the differentiated input. -/
abbrev Params (R : Type) [RealModelOps R Rs] (l b : Nat) : Type := R^[l, 2, 4, b] × R^[3, b]

/-- `1 / (1 + exp(−x))`; unfolded into the gates (one level less in the chain of primitives, E13),
where the division's side condition `1 + exp(−x) ≠ 0` holds by positivity (`scalar_ne_zero`). -/
def sigmoid (x : R) : R := 1 / (1 + ROps.exp (-x))

/-- The new cell of layer `i` (`lstm_model`): `hci = ((hidden, cell), input)`. -/
def cellStep {l b : Nat} (W : R^[l, 2, 4, b]) (i : Fin l) (hci : (R^[b] × R^[b]) × R^[b]) :
    R^[b] :=
  Tensor.ofFn fun j =>
    let f := sigmoid (hci.2[j] * W[i, weight, forget, j] + W[i, bias, forget, j])
    let g := sigmoid (hci.1.1[j] * W[i, weight, ingate, j] + W[i, bias, ingate, j])
    let u := ROps.tanh (hci.1.1[j] * W[i, weight, change, j] + W[i, bias, change, j])
    hci.1.2[j] * f + g * u

-- The `let`s are under the `ofFn` binder (each used once): zeta-reduced before the engine.
autodiff cellStep in W hci
  (conv := simp -zeta only [cellStep, sigmoid]; simp -zeta only [revFDeriv_simproc, ops_simp])
  (disch := scalar_ne_zero) (rules := rev)

/-- The new hidden state of layer `i`: `ic = (input, cell')`. -/
def hiddenStep {l b : Nat} (W : R^[l, 2, 4, b]) (i : Fin l) (ic : R^[b] × R^[b]) : R^[b] :=
  Tensor.ofFn fun j =>
    sigmoid (ic.1[j] * W[i, weight, outgate, j] + W[i, bias, outgate, j]) * ROps.tanh ic.2[j]

autodiff hiddenStep in W ic
  (conv := simp -zeta only [hiddenStep, sigmoid]; simp -zeta only [revFDeriv_simproc, ops_simp])
  (disch := scalar_ne_zero) (rules := rev)

/-- The `(hidden, cell)` of layer `i` of the state. -/
def readLayer {l b : Nat} (st : R^[l, 2, b]) (i : Fin l) : R^[b] × R^[b] :=
  (Tensor.ofFn fun j => st[i, hiddenIx, j], Tensor.ofFn fun j => st[i, cellIx, j])

autodiff readLayer in st (rules := rev)

/-- The state with layer `i` replaced by `hc` (a branch on the index only). -/
def writeLayer {l b : Nat} (st : R^[l, 2, b]) (hc : R^[b] × R^[b]) (i : Fin l) : R^[l, 2, b] :=
  Tensor.ofFn fun idx =>
    if idx.1 = i then (if idx.2.1 = hiddenIx then hc.1[idx.2.2] else hc.2[idx.2.2]) else st[idx]

autodiff writeLayer in st hc (rules := rev)

/-- One layer of `lstm_predict` (`lstm_model`) on the loop state `(input, state)`: the gate
equations of layer `i` on `((hidden, cell), input)`, the state row rewritten, the new hidden state
as the next input. -/
def layerBody {l b : Nat} (W : R^[l, 2, 4, b]) (s : R^[b] × R^[l, 2, b]) (i : Fin l) :
    R^[b] × R^[l, 2, b] :=
  let cell' := cellStep W i (readLayer s.2 i, s.1)
  let hidden' := hiddenStep W i (s.1, cell')
  (hidden', writeLayer s.2 (hidden', cell') i)

autodiff layerBody in W s (rules := rev)

/-- The `l` layers of `lstm_predict` from `(x0, state)`; unfolded into `stepBody`. -/
def runLayers {l b : Nat} (W : R^[l, 2, 4, b]) (s0 : R^[b] × R^[l, 2, b]) :
    R^[b] × R^[l, 2, b] := Id.run do
  let mut s := s0
  for_all_fast h : i in 0...l do
    s := layerBody W s (finOfMem i h)
  return s


/-- `input ⊙ in_weight`; `input` is data. -/
def inScale {b : Nat} (E : R^[3, b]) (input : R^[b]) : R^[b] :=
  Tensor.ofFn fun j => input[j] * E[inWeight, j]

autodiff inScale in E (rules := rev)

/-- `h ⊙ out_weight + out_bias`. -/
def outAffine {b : Nat} (E : R^[3, b]) (h : R^[b]) : R^[b] :=
  Tensor.ofFn fun j => h[j] * E[outWeight, j] + E[outBias, j]

autodiff outAffine in E h (rules := rev)

/-- The reference's loss term of one step, `Σ_j gold_j (ypred_j − lse)` with
`lse = log (Σ_j exp ypred_j + 2)` (the unshifted form with its `+ 2`); `gold` is data. The `log`'s
side condition holds by positivity. -/
def stepLoss {b : Nat} (ypred gold : R^[b]) : R :=
  gold.dot (ypred - Tensor.replicate (ROps.log (Tensor.sumExp ypred + 2)))

autodiff stepLoss in ypred (disch := scalar_ne_zero) (rules := rev)

/-- One step `t` on the loop state `(total, state)`: `lstm_predict` from `seq[t]` (scale the
input, run the layers, apply the output affine map), then subtract the loss against `seq[t + 1]`. -/
def stepBody {l b c : Nat} (P : Params (Rs := Rs) R l b) (s : R × R^[l, 2, b]) (seq : R^[c + 1, b])
    (t : Fin c) : R × R^[l, 2, b] :=
  let r := runLayers P.1 (inScale P.2 (Tensor.ofFn fun j => seq[t.castSucc, j]), s.2)
  let ypred := outAffine P.2 r.1
  (s.1 - stepLoss ypred (Tensor.ofFn fun j => seq[t.succ, j]), r.2)

autodiff stepBody in P s
  (conv := simp -zeta only [stepBody, runLayers, for_all_simp]
           simp -zeta only [revFDeriv_simproc, ops_simp])
  (rules := rev)

-- The synthesized step: `simp only [stepBody, runLayers]` inlines `let r`, so the layer loop
-- appears under `r.1` and `r.2`; the engine let-binds the shared loop (E16) and its pullback `df`
-- runs once per step, on the cotangent `(db, dz)` of both uses; `inScale` (one argument, at the
-- chain `P.2`) accumulates into `E`'s cotangent in place through `inScale.revDerivUpdate` (E17).
/--
info: @[irreducible] def NumLeanADGradBench.Lstm.stepBody.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {l b c : ℕ} →
      Params R l b →
        R × R^[l, 2, b] →
          R^[c + 1, b] →
            Fin c → (R × R^[l, 2, b]) × (R × R^[l, 2, b] → (R^[l, 2, 4, b] × R^[3, b]) × R × R^[l, 2, b]) :=
fun {R Rs} [RealModelOps R Rs] {l b c} P s seq t =>
  let y₁ := P;
  let x₁ := y₁.2;
  let x := inScale.revDerivUpdate x₁ ⊞ j => seq[(t.castSucc, j)];
  let w := x.1;
  let dF := x.2;
  let y₁ := s;
  let x₁ := y₁.2;
  let x :=
    forAllInAcc (0...l) ((w, x₁), fun da dx => (da, dx)) fun adf i h =>
      let a := adf.1;
      let df := adf.2;
      let x₁ := P;
      let x₁ := x₁.1;
      let x := layerBody.revDeriv x₁ a (finOfMem i h);
      let w := x.1;
      let dF := x.2;
      (w, fun da dx =>
        let x := dF da;
        let da := x.1;
        let db := x.2;
        let dxy := dx.1;
        let dxy_1 := dxy.1;
        let dx' := dxy_1.1;
        let dy' := dxy_1.2;
        let dv₁₁₁₁ := dx' + da;
        have dv₁₁₂ := dxy.2;
        have dv₁₂ := dx.2;
        have dv₂ := db;
        have x := df dv₂ (((dv₁₁₁₁, dy'), dv₁₁₂), dv₁₂);
        have da := x.1;
        have dx := x.2;
        (da, dx));
  let a := x.1;
  let df := x.2;
  let x₁ := P;
  let x₁ := x₁.2;
  let x₁_1 := a.1;
  let x := outAffine.revDeriv x₁ x₁_1;
  let w := x.1;
  let dF_1 := x.2;
  let x₁ := s;
  let x₁ := x₁.1;
  let x := stepLoss.revDerivUpdate w ⊞ j => seq[(t.succ, j)];
  let w := x.1;
  let dF_2 := x.2;
  let y₁ := x₁ - w;
  let x₁ := a.2;
  ((y₁, x₁), fun dy =>
    let dy_1 := dy.1;
    let dz := dy.2;
    let dz_1 := -dy_1;
    let dx₁ := dF_2 dz_1 0;
    let x := dF_1 dx₁;
    let da := x.1;
    let db := x.2;
    let x := df (db, dz) (((0, da), dy_1, 0), 0);
    let da := x.1;
    let dx := x.2;
    let dx' := dx.1;
    let dy' := dx.2;
    let dx₂ := dy' + da;
    let dy := dx₂.1;
    let dz := dx₂.2;
    let dxy := dx'.1;
    let dx₁₁ := dxy.1;
    let dv := dxy.2;
    let dx₁₂ := dF dy dv;
    let dx₂ := dx'.2;
    let dx' := dx₂.1;
    let dy' := dx₂.2;
    let dx₂₂ := dy' + dz;
    ((dx₁₁, dx₁₂), dx', dx₂₂))
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print stepBody.revDeriv

/-- GradBench `lstm/objective`: the mean negative log-likelihood of the next character over `c`
steps. The differentiated inputs are `W` and `E`; `state0` and `seq` are data. -/
def objective {l b c : Nat} (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b])
    (seq : R^[c + 1, b]) : R :=
  let r := Id.run do
    let mut s : R × R^[l, 2, b] := (0, state0)
    for_all_fast h : t in 0...c do
      s := stepBody (W, E) s seq (finOfMem t h)
    return s
  r.1 / ((b * c : Nat) : R)

-- AD rules the jacobian (w.r.t. `W`, `E`) needs: a `for_all_fast` loop over `stepBody` (its
-- `autodiff` rule; inside the primitives: `for_all_fast` loops with a product state, `Tensor.ofFn` at one and three indices
-- with an `ite` on the index, `getElem` with 2-, 3- and 4-component indices, `Tensor.sumExp`,
-- `Tensor.dot`, `Tensor.replicate`, `ROps.exp`, `ROps.log`, `ROps.tanh`, division with a
-- positivity side condition, `HMul.hMul`, `HAdd.hAdd`, `HSub.hSub`, `Neg.neg`, `Prod`), division
-- by the constant `b c`, `Prod.mk`, `Prod.fst`.

/-- GradBench `lstm/jacobian`: the gradient of `objective` with respect to `(W, E)`, synthesized
through the `stepBody` rule (one call per step on the tape). -/
def jacobian {l b c : Nat} (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b])
    (seq : R^[c + 1, b]) : Params (Rs := Rs) R l b :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun P : Params (Rs := Rs) R l b => objective (Rs := Rs) P.1 P.2 state0 seq)
      (W, E)).2 1
  rewrite_by
    simp -zeta only [objective, for_all_simp]
    simp -zeta only [revFDeriv_simproc, ops_simp]

-- The synthesized program: the step loop calls `stepBody.revDeriv` once per step and pulls back
-- through its tape into the `(W, E)` cotangent; the division by `b c` scales the seed.
/--
info: @[expose] def NumLeanADGradBench.Lstm.jacobian : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {l b c : ℕ} → R^[l, 2, 4, b] → R^[3, b] → R^[l, 2, b] → R^[c + 1, b] → Params R l b :=
fun {R Rs} [RealModelOps R Rs] {l b c} W E state0 seq =>
  (have x :=
        forAllInAcc (0...c) ((0, state0), fun da dx => (da, dx)) fun adf i h =>
          have a := adf.1;
          have df := adf.2;
          have x₁ := W;
          have x₁_1 := E;
          have x := stepBody.revDeriv (x₁, x₁_1) a seq (finOfMem i h);
          have w := x.1;
          have dF := x.2;
          (w, fun da dx =>
            have x := dF da;
            have da := x.1;
            have db := x.2;
            have dy := da.1;
            have dz := da.2;
            have dx' := dx.1;
            have dy' := dx.2;
            have dx₁₁ := dx' + dy;
            have dx₁₂ := dy' + dz;
            have dv₂ := db;
            have x := df dv₂ (dx₁₁, dx₁₂);
            have da := x.1;
            have dx := x.2;
            (da, dx));
      have a := x.1;
      have df := x.2;
      have y₁ := a.1;
      have y₁ := y₁ / ↑(b * c);
      (y₁, fun dy =>
        have dx := dy * (1 / ↑(b * c));
        have x := df (dx, 0) 0;
        have dx := x.2;
        dx)).2
    1
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print jacobian

end NumLeanADGradBench.Lstm
