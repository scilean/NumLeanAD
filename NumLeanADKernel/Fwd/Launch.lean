/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.Tensor
public import NumLeanADKernel.Fwd.Independent

/-!
# Forward mode of a launch

The theorem of forward mode on the launch of every backend (`[KernelOps R]`: the interpreter, a device, compiled
code): the launch of a program as a function of a variable has the forward derivative that is **one launch of
the derivative program**, `(k.fwd …).runAll`, which returns the value and the tangent.

* `Kernel.Lemmas.fwd_independentAll`: the launch of `k.fwd` is independent for both outputs when the launch of
  `k` is; in every model and for every input (`Fwd/Independent.lean`), so the launch of `k.fwd` is a function of
  its inputs;
* `Kernel.Lemmas.fwd_runAll_fst`: the first output of the launch of `k.fwd` is the launch of `k`, in every
  model;
* `Kernel.Lemmas.runAll_two_snd`: the second output of a launch of two outputs is the launch of the program of
  that output (`Kernel.selectOut`), a launch of one output; with `fwd_runAll_fst`, the compiled code of the
  derivative launch (`foo.fwdDerivImpl` of `kernel_fwd`);
* `Kernel.Lemmas.hasFwdFDeriv_run`: `HasFwdFDeriv R` of `fun x => k.run …`, with the derivative
  `fun x dx => (k.fwd …).runAll …`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor NumLeanAD

attribute [local instance] nnfOfOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

omit [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- Along a family of environments that the environment of the derivative program follows, it has the values at
the point. -/
theorem VMap.Rel.primEq {P : Type} [NormedAddCommGroup P] [NormedSpace R P] {p₀ dp : P} {Γ Γ' : List Ty}
    {m : VMap Γ Γ'} {ρ : P → Env R Γ} {ρ' : Env R Γ'} (h : m.Rel p₀ dp ρ ρ') : m.PrimEq (ρ p₀) ρ' :=
  ⟨fun v => h.prim v⟩

omit [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- The same for buffers. -/
theorem VMap.BufsRel.bufsSh {P : Type} [NormedAddCommGroup P] [NormedSpace R P] {p₀ dp : P} {Γ Γ' : List Ty}
    {m : VMap Γ Γ'} {B : P → Bufs R Γ} {B' : Bufs R Γ'} (h : m.BufsRel p₀ dp B B') : m.BufsSh (B p₀) B' where
  size b := ((h.size b).self_of_nhds).symm
  dims b := ((h.dims b).self_of_nhds).symm
  prim b j hj := h.prim b j (by rw [← (h.size b).self_of_nhds]; exact hj)
  tsize b db hdb := (h.tsize b db hdb).trans ((h.size b).self_of_nhds).symm

/-- The first output and its tangent output are the outputs number `0` and `1` of the derivative program. -/
theorem VMap.ofMask_allActive_first : ∀ {O : List Ty} (b : Var O .real), b.idx = 0 →
    ((VMap.ofMask allActive O).prim b).idx = 0 ∧
      ∀ db, (VMap.ofMask allActive O).tan b = some db → db.idx = 1
  | _ :: _, .here, _ => ⟨rfl, fun db h => by
      have : db = .there .here := (Option.some.inj h).symm
      rw [this]; rfl⟩
  | _ :: _, .there _, h => by simp [Var.idx] at h

namespace Kernel.Lemmas

omit [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- The launch of the program of the output `j` is the output number `j` of the launch. -/
theorem evalTensor_selectOut (k : Kernel) (j : Var k.sig.outs .real) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat} (init : R^[m]) :
    (k.selectOut j).evalTensor params ins gdims init = k.evalTensorAt params ins gdims j.idx init := by
  unfold Kernel.evalTensor
  refine (evalTensorAt_eq (k.selectOut j) params ins gdims 0 init).trans (Eq.trans ?_
    (evalTensorAt_eq k params ins gdims j.idx init).symm)
  exact congrArg (fun l => (Tensor.ofFn fun i : Fin m => Stores.run m l (initFn init) i.val : R^[m]))
    (outStores_selectOut k j params (Ins.views k.sig.bufs ins) gdims)

variable (k : Kernel) (pa ba : List Bool) (rules : List PrimRule) (acts : Nat → Bool)

omit [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R] [LawfulROps R] [TensorRingOps Rs R]
  [LawfulTensorRingOps Rs R] in
/-- **The launch of the derivative program is independent, for the output and for its tangent output, when the
launch of the program is**: in every model (floats included) and for every input whose values are the inputs of
the program. `b` is the output of the launch (the first one), `db` its tangent output. -/
theorem fwd_independentAll {params : Env R k.sig.params} {bufs : Bufs R k.sig.bufs}
    {params' : Env R (k.fwd pa ba rules acts).sig.params} {bufs' : Bufs R (k.fwd pa ba rules acts).sig.bufs}
    (hp : (VMap.ofMask (maskOf pa) k.sig.params).PrimEq params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsSh bufs bufs') (gdims : List Nat) (b : Var k.sig.outs .real)
    (hb0 : b.idx = 0) (db : Var (k.fwd pa ba rules acts).sig.outs .real)
    (hdb : (VMap.ofMask allActive k.sig.outs).tan b = some db) (m : Nat)
    (hI : k.Independent params bufs gdims m) :
    (k.fwd pa ba rules acts).IndependentAll params' bufs' gdims [m, m] := by
  have ho := fwd_outStores_independent k pa ba rules acts hp hb gdims b db hdb m (by rw [hb0]; exact independent_out hI)
  have e := VMap.ofMask_allActive_first b hb0
  have e2 : db.idx = 1 := e.2 db hdb
  rw [e.1, e2] at ho
  refine ⟨fun g hg => fwd_raceFree k pa ba rules acts hp hb gdims g (hI.1 g hg), fun j hj => ?_⟩
  match j, hj with
  | 0, _ => exact ho.1
  | 1, _ => exact ho.2
  | j + 2, h => exact absurd h (by simp)

variable [KernelOps R]

omit [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- The outputs number `0` and `1` of a launch that returns two outputs. -/
theorem runAll_two (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    {m₀ m₁ : Nat} (t₀ : R^[m₀]) (t₁ : R^[m₁])
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims [m₀, m₁]) :
    k.runAll params ins gdims (ms := [m₀, m₁]) (t₀, t₁, ()) h =
      (k.evalTensorAt params ins gdims 0 t₀, k.evalTensorAt params ins gdims 1 t₁, ()) := by
  rw [runAll_eq]
  rfl

omit [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R] [LawfulROps R] [TensorRingOps Rs R]
  [LawfulTensorRingOps Rs R] [KernelOps R] in
/-- **The launch of the program of the second output is independent** when the launch of the two outputs is. -/
theorem independent_selectOut_snd (k : Kernel) {params : Env R k.sig.params} {bufs : Bufs R k.sig.bufs}
    {gdims : List Nat} {m₀ m₁ : Nat} (h : k.IndependentAll params bufs gdims [m₀, m₁]) (j : Var k.sig.outs .real)
    (hj : j.idx = 1) : (k.selectOut j).Independent params bufs gdims m₁ :=
  independent_selectOut k j params bufs gdims m₁ h.1 (by rw [hj]; exact h.2 1 (by simp))

omit [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- **The second output of a launch that returns two outputs is the launch of the program of that output**
(`Kernel.selectOut`), a launch of one output. A backend that compiles the launches of one output only (the
host, `NumLean/Kernel/Host/Jit/KernelOps.lean`) runs the right-hand side compiled and the left-hand side by the
interpreter. -/
theorem runAll_two_snd (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    {m₀ m₁ : Nat} (t₀ : R^[m₀]) (t₁ : R^[m₁])
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims [m₀, m₁]) (j : Var k.sig.outs .real)
    (hj : j.idx = 1) :
    (k.runAll params ins gdims (ms := [m₀, m₁]) (t₀, t₁, ()) h).2.1 =
      (k.selectOut j).run params ins gdims t₁ (independent_selectOut_snd k h j hj) := by
  rw [runAll_two]
  refine Eq.trans ?_ (Kernel.Lemmas.run_eq (k.selectOut j) params ins gdims t₁ _).symm
  rw [evalTensor_selectOut, hj]

omit [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- **The first output of the launch of the derivative program is the launch of the program**, in every model
(floats included): the value costs no launch of its own. -/
theorem fwd_runAll_fst {params : Env R k.sig.params} {ins : Ins R k.sig.bufs}
    {params' : Env R (k.fwd pa ba rules acts).sig.params} {ins' : Ins R (k.fwd pa ba rules acts).sig.bufs}
    (hp : (VMap.ofMask (maskOf pa) k.sig.params).PrimEq params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsSh (Ins.views _ ins) (Ins.views _ ins')) (gdims : List Nat)
    (b : Var k.sig.outs .real) (hb0 : b.idx = 0) {m : Nat} (init dinit : R^[m])
    (hI : k.Independent params (Ins.views _ ins) gdims m)
    (hI' : (k.fwd pa ba rules acts).IndependentAll params' (Ins.views _ ins') gdims [m, m]) :
    ((k.fwd pa ba rules acts).runAll params' ins' gdims (ms := [m, m]) (init, dinit, ()) hI').1 =
      k.run params ins gdims init hI := by
  have e := fwd_outStores_prim k pa ba rules acts hp hb gdims b
  rw [(VMap.ofMask_allActive_first b hb0).1, hb0] at e
  rw [runAll_two]
  refine Eq.trans ?_ (Kernel.Lemmas.run_eq k params ins gdims init hI).symm
  refine (evalTensorAt_eq (k.fwd pa ba rules acts) params' ins' gdims 0 init).trans (Eq.trans ?_
    (evalTensorAt_eq k params ins gdims 0 init).symm)
  exact congrArg (fun l => (Tensor.ofFn fun i : Fin m => Stores.run m l (initFn init) i.val : R^[m])) e

variable {X : Type} [NormedAddCommGroup X] [NormedSpace R X]

/-- **The launch of a program as a function of a variable has the forward derivative that is one launch of the
derivative program**, which returns the value and the tangent. `b` is the output of the launch (the first one),
`db` its tangent output. The launches take their proofs of independence; for the derivative program it is
`fwd_independentAll`. -/
theorem hasFwdFDeriv_run (hr : ∀ r ∈ rules, r.Correct) (hcl : k.Closed pa ba rules acts = true)
    {params : X → Env R k.sig.params} {ins : X → Ins R k.sig.bufs}
    {params' : X → X → Env R (k.fwd pa ba rules acts).sig.params}
    {ins' : X → X → Ins R (k.fwd pa ba rules acts).sig.bufs}
    (hp : ∀ x dx, (VMap.ofMask (maskOf pa) k.sig.params).Rel x dx params (params' x dx))
    (hb : ∀ x dx, (VMap.ofMask (maskOf ba) k.sig.bufs).BufsRel x dx (fun q => Ins.views _ (ins q))
      (Ins.views _ (ins' x dx)))
    (gdims : List Nat) (hs : ∀ x, k.Smooth (params x) (Ins.views _ (ins x)) gdims pa ba rules acts)
    (b : Var k.sig.outs .real) (hb0 : b.idx = 0) (db : Var (k.fwd pa ba rules acts).sig.outs .real)
    (hdb : (VMap.ofMask allActive k.sig.outs).tan b = some db) {m : Nat} {init : X → R^[m]}
    {init' : X → X → R^[m] × R^[m]} (hinit : letI := rclikeOfOps R; HasFwdFDeriv R init init')
    (hI : ∀ x, k.Independent (params x) (Ins.views _ (ins x)) gdims m)
    (hI' : ∀ x dx, (k.fwd pa ba rules acts).IndependentAll (params' x dx) (Ins.views _ (ins' x dx)) gdims [m, m]) :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun x => k.run (params x) (ins x) gdims (init x) (hI x))
      (fun x dx =>
        let r := (k.fwd pa ba rules acts).runAll (params' x dx) (ins' x dx) gdims (ms := [m, m])
          ((init' x dx).1, (init' x dx).2, ()) (hI' x dx)
        (r.1, r.2.1)) := by
  let := rclikeOfOps R
  have h := hasFwdFDeriv_evalTensorAt k pa ba rules acts hr hcl hp hb gdims hs b db hdb hinit
  have e1 : ∀ x, k.run (params x) (ins x) gdims (init x) (hI x) =
      k.evalTensorAt (params x) (ins x) gdims b.idx (init x) := fun x =>
    (Kernel.Lemmas.run_eq k _ _ gdims _ (hI x)).trans (by
      rw [hb0]
      rfl)
  simp only [e1]
  refine hasFwdFDeriv_from_hasFwdFDeriv h ?_
  funext x dx
  have ei : (init' x dx).1 = init x := (HasTan.of_hasFwdFDeriv_tensor hinit x dx).1
  have e0 := fwd_runAll_fst k pa ba rules acts (hp x dx).primEq (hb x dx).bufsSh gdims b hb0 (init' x dx).1
    (init' x dx).2 (hI x) (hI' x dx)
  have e2 := runAll_two (k.fwd pa ba rules acts) (params' x dx) (ins' x dx) gdims (init' x dx).1 (init' x dx).2
    (hI' x dx)
  have ed : db.idx = 1 := (VMap.ofMask_allActive_first b hb0).2 db hdb
  refine Prod.ext ?_ ?_
  · exact e0.trans ((congrArg (fun t => k.run (params x) (ins x) gdims t (hI x)) ei).trans (e1 x))
  · show ((k.fwd pa ba rules acts).runAll (params' x dx) (ins' x dx) gdims (ms := [m, m])
      ((init' x dx).1, (init' x dx).2, ()) (hI' x dx)).2.1 = _
    rw [e2, ed]

end Kernel.Lemmas

end NumLean.KernelLang
