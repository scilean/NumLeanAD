import NumLeanADKernel.Rev.Local
import NumLeanADKernel.Rev.Diagonal
import NumLeanADKernel.Fwd.Launch
import NumLean.Kernel.Run.StoresLemmas

/-!
# Reverse mode of a launch whose differentiated input is read at the work item's own index

The first access pattern of reverse mode. For a launch `x ↦ k.run …` with one differentiated tensor `x`, when
the derivative program reads its tangent buffers at the index of the work item only (`gid * l + lid`) and stores
at it (`Kernel.localAt`, a check of the program):

* `Kernel.Lemmas.run_outStores_localAt`: an entry of an output depends on the marked buffers at that entry only
  (in every model);
* `Kernel.Lemmas.fwd_tangent_local`: so does the entry of the tangent output of the launch of `k.fwd`;
* `Kernel.Lemmas.hasRevFDeriv_run_local`: **the launch has the reverse derivative whose pullback is
  `w ↦ (the tangent of the launch in the direction of all ones) ⊙ w`**, from the theorem of forward mode and
  `NumLeanAD.hasRevFDeriv_of_local`. Nothing accumulates into a shared location: the pullback is a map.

This pullback costs a launch of the derivative program and a product of tensors. A single adjoint launch that
computes the same is the next step; this theorem is what it will be proved equal to.
-/

namespace NumLean.KernelLang

open NumLean NumLean.Tensor NumLeanAD

section Stores

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

omit [ROps R] [SmallTensorOps R Rt] in
/-- The type of a variable is the entry of the context at its position. -/
theorem Var.getElem?_idx : ∀ {Γ : List Ty} {τ : Ty} (v : Var Γ τ), Γ[v.idx]? = some τ
  | _, _, .here => rfl
  | _, _, .there v => Var.getElem?_idx v

omit [ROps R] in
/-- The destination of a store of scalars to an output of reals is the index of the store. (A store of a small
array to an output of small arrays goes to several scalars, at other indices.) -/
theorem Write.idx_of_mem_scalarsAt {O : List Ty} (j : Nat) (hj : O[j]? = some .real) (x : Write R O) (w : Int × R)
    (h : w ∈ Write.scalarsAt j x) : x.idx = w.1 := by
  obtain ⟨t, i, v⟩ := x
  rename_i τ
  by_cases hb : t.idx = j
  · have hτ : τ = .real := Option.some.inj ((Var.getElem?_idx t).symm.trans (hb ▸ hj))
    subst hτ
    rw [Write.Lemmas.scalarsAt_real, ite_eq_left hb, List.mem_singleton] at h
    rw [h]
  · rw [Write.Lemmas.scalarsAt_of_idx_ne _ _ hb] at h
    exact absurd h List.not_mem_nil

/-- The second output of the derivative program of a program whose first output is an output of reals is an
output of reals: its tangent. -/
theorem Lemmas.dualList_allActive_one {O : List Ty} (b : Var O .real) (hb0 : b.idx = 0) :
    (dualList allActive O)[1]? = some .real := by
  cases b with
  | here => rfl
  | there b => simp [Var.idx] at hb0

/-- A store to the destination `i₀` of an output of reals, in two launches whose marked buffers agree at `i₀`. -/
theorem Kernel.Lemmas.mem_outStores_localAt (k : Kernel) (act : Nat → Bool) (hl : k.localAt act = true)
    (params : Env R k.sig.params) (B₁ B₂ : Bufs R k.sig.bufs) (gdims : List Nat) (i₀ j : Nat)
    (hj : k.sig.outs[j]? = some .real)
    (hsize : ∀ {τ : Ty} (b : Var k.sig.bufs τ), (B₁.get b).size = (B₂.get b).size)
    (hdims : ∀ {τ : Ty} (b : Var k.sig.bufs τ), (B₁.get b).dims = (B₂.get b).dims)
    (hin : ∀ {τ : Ty} (b : Var k.sig.bufs τ), act b.idx = false →
      ∀ i : Int, (B₁.get b).read i = (B₂.get b).read i)
    (hown : ∀ {τ : Ty} (b : Var k.sig.bufs τ), (B₁.get b).read (i₀ : Int) = (B₂.get b).read (i₀ : Int))
    (w : Int × R) (hw : w ∈ k.outStores params B₁ gdims j) (hi : w.1 = (i₀ : Int)) :
    w ∈ k.outStores params B₂ gdims j := by
  unfold Kernel.outStores at hw ⊢
  obtain ⟨x, hx, e⟩ := List.mem_flatMap.mp hw
  refine List.mem_flatMap.mpr ⟨x, ?_, e⟩
  exact mem_stores_localAt k act hl params B₁ B₂ gdims i₀ hsize hdims hin hown x hx
    ((Write.idx_of_mem_scalarsAt j hj x w e).trans hi)

/-- **An entry of an output of reals depends on the marked buffers at that entry only**: in two independent
launches whose marked buffers agree at `i₀` and whose other inputs are the same, the output `j` has the same entry
`i₀`. -/
theorem Kernel.Lemmas.run_outStores_localAt (k : Kernel) (act : Nat → Bool) (hl : k.localAt act = true)
    (params : Env R k.sig.params) (B₁ B₂ : Bufs R k.sig.bufs) (gdims : List Nat) (i₀ j m : Nat)
    (hj : k.sig.outs[j]? = some .real) (hm : i₀ < m)
    (hsize : ∀ {τ : Ty} (b : Var k.sig.bufs τ), (B₁.get b).size = (B₂.get b).size)
    (hdims : ∀ {τ : Ty} (b : Var k.sig.bufs τ), (B₁.get b).dims = (B₂.get b).dims)
    (hin : ∀ {τ : Ty} (b : Var k.sig.bufs τ), act b.idx = false →
      ∀ i : Int, (B₁.get b).read i = (B₂.get b).read i)
    (hown : ∀ {τ : Ty} (b : Var k.sig.bufs τ), (B₁.get b).read (i₀ : Int) = (B₂.get b).read (i₀ : Int))
    (hI₁ : Stores.Independent m (k.outStores params B₁ gdims j))
    (hI₂ : Stores.Independent m (k.outStores params B₂ gdims j)) (f₁ f₂ : Nat → R) (hf : f₁ i₀ = f₂ i₀) :
    Stores.run m (k.outStores params B₁ gdims j) f₁ i₀ = Stores.run m (k.outStores params B₂ gdims j) f₂ i₀ := by
  have hinB : Stores.InB m (i₀ : Int) := ⟨Int.natCast_nonneg _, by exact_mod_cast hm⟩
  by_cases h : ∃ w ∈ k.outStores params B₁ gdims j, w.1 = (i₀ : Int)
  · obtain ⟨w, hw, hwi⟩ := h
    have hw2 := mem_outStores_localAt k act hl params B₁ B₂ gdims i₀ j hj hsize hdims hin hown w hw hwi
    have e1 := Stores.Lemmas.run_eq_writer hI₁ f₁ hw (by rw [hwi]; exact hinB)
    have e2 := Stores.Lemmas.run_eq_writer hI₂ f₂ hw2 (by rw [hwi]; exact hinB)
    rw [hwi, Int.toNat_natCast] at e1 e2
    rw [e1, e2]
  · have h1 : ∀ w ∈ k.outStores params B₁ gdims j, w.1 ≠ (i₀ : Int) := fun w hw e => h ⟨w, hw, e⟩
    have h2 : ∀ w ∈ k.outStores params B₂ gdims j, w.1 ≠ (i₀ : Int) := fun w hw e =>
      h ⟨w, mem_outStores_localAt k act hl params B₂ B₁ gdims i₀ j hj (fun b => (hsize b).symm)
        (fun b => (hdims b).symm) (fun b hb i => (hin b hb i).symm) (fun b => (hown b).symm) w hw e, e⟩
    rw [Stores.Lemmas.run_of_not_dest m _ f₁ i₀ h1, Stores.Lemmas.run_of_not_dest m _ f₂ i₀ h2, hf]

end Stores

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [KernelOps R]

omit [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] [KernelOps R] in
/-- A read of the buffer of a tensor inside it: the entry. -/
theorem AnyBuf.Lemmas.view_ofTensor_read {n : Nat} (t : R^[n]) (i : Fin n) :
    (AnyBuf.ofTensor t).view.read (i.val : Int) = t[i] := by
  unfold BufView.read
  split
  · rw [Int.toNat_natCast]
    exact AnyBuf.Lemmas.view_ofTensor_get t i
  · rename_i h
    exact absurd ⟨Int.natCast_nonneg _, by rw [Int.toNat_natCast]; exact i.isLt⟩ h

namespace Kernel.Lemmas

omit [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- **The entry `i` of the second output of a launch with two outputs depends on the marked buffers at `i`
only** (and on the entry `i` of its initial contents), when it is an output of reals. For the derivative program:
its tangent output. -/
theorem runAll_snd_local (k : Kernel) (act : Nat → Bool) (hl : k.localAt act = true)
    (hj : k.sig.outs[1]? = some .real)
    (params : Env R k.sig.params) (ins₁ ins₂ : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat}
    (t₁ t₂ d₁ d₂ : R^[m])
    (hI₁ : k.IndependentAll params (Ins.views _ ins₁) gdims [m, m])
    (hI₂ : k.IndependentAll params (Ins.views _ ins₂) gdims [m, m]) (i : Fin m)
    (hsize : ∀ {τ : Ty} (b : Var k.sig.bufs τ),
      ((Ins.views _ ins₁).get b).size = ((Ins.views _ ins₂).get b).size)
    (hdims : ∀ {τ : Ty} (b : Var k.sig.bufs τ),
      ((Ins.views _ ins₁).get b).dims = ((Ins.views _ ins₂).get b).dims)
    (hin : ∀ {τ : Ty} (b : Var k.sig.bufs τ), act b.idx = false →
      ∀ j : Int, ((Ins.views _ ins₁).get b).read j = ((Ins.views _ ins₂).get b).read j)
    (hown : ∀ {τ : Ty} (b : Var k.sig.bufs τ),
      ((Ins.views _ ins₁).get b).read (i.val : Int) = ((Ins.views _ ins₂).get b).read (i.val : Int))
    (hd : d₁[i] = d₂[i]) :
    ((k.runAll params ins₁ gdims (ms := [m, m]) (t₁, d₁, ()) hI₁).2.1)[i] =
      ((k.runAll params ins₂ gdims (ms := [m, m]) (t₂, d₂, ()) hI₂).2.1)[i] := by
  rw [runAll_two, runAll_two]
  show (k.evalTensorAt params ins₁ gdims 1 d₁)[i] = (k.evalTensorAt params ins₂ gdims 1 d₂)[i]
  rw [getElem_evalTensorAt, getElem_evalTensorAt]
  refine run_outStores_localAt k act hl params _ _ gdims i.val 1 m hj i.isLt hsize hdims hin hown
    (hI₁.2 1 (by simp)) (hI₂.2 1 (by simp)) _ _ ?_
  simp only [initFn, i.isLt, dite_true]
  exact hd

variable (k : Kernel) (pa ba : List Bool) (rules : List PrimRule) (acts : Nat → Bool)

/-- **Reverse mode of a launch whose differentiated tensor is read at the work item's own index.** Under the
hypotheses of the theorem of forward mode (`hasFwdFDeriv_run`, with the variable a tensor `x : R^[m]`), when
the derivative program passes `Kernel.localAt` for the buffers `act` and its inputs in two directions that
agree at an entry agree there (`hag`): the launch has the reverse derivative whose pullback is the tangent in the
direction of all ones times the cotangent, entry by entry. -/
theorem hasRevFDeriv_run_local (hr : ∀ r ∈ rules, r.Correct) (hcl : k.Closed pa ba rules acts = true)
    {m : Nat} {params : R^[m] → Env R k.sig.params} {ins : R^[m] → Ins R k.sig.bufs}
    {params' : R^[m] → R^[m] → Env R (k.fwd pa ba rules acts).sig.params}
    {ins' : R^[m] → R^[m] → Ins R (k.fwd pa ba rules acts).sig.bufs}
    (hp : ∀ x dx, (VMap.ofMask (maskOf pa) k.sig.params).Rel x dx params (params' x dx))
    (hb : ∀ x dx, (VMap.ofMask (maskOf ba) k.sig.bufs).BufsRel x dx (fun q => Ins.views _ (ins q))
      (Ins.views _ (ins' x dx)))
    (gdims : List Nat) (hs : ∀ x, k.Smooth (params x) (Ins.views _ (ins x)) gdims pa ba rules acts)
    (b : Var k.sig.outs .real) (hb0 : b.idx = 0) (db : Var (k.fwd pa ba rules acts).sig.outs .real)
    (hdb : (VMap.ofMask allActive k.sig.outs).tan b = some db) {init : R^[m] → R^[m]}
    {init' : R^[m] → R^[m] → R^[m] × R^[m]} (hinit : letI := rclikeOfOps R; HasFwdFDeriv R init init')
    (hI : ∀ x, k.Independent (params x) (Ins.views _ (ins x)) gdims m)
    (hI' : ∀ x dx, (k.fwd pa ba rules acts).IndependentAll (params' x dx) (Ins.views _ (ins' x dx)) gdims [m, m])
    (act : Nat → Bool) (hl : (k.fwd pa ba rules acts).localAt act = true)
    (hpar : ∀ x dx dx', params' x dx = params' x dx')
    (hag : ∀ (x dx dx' : R^[m]) (i : Fin m), dx[i] = dx'[i] →
      (∀ {τ : Ty} (v : Var (k.fwd pa ba rules acts).sig.bufs τ),
        ((Ins.views _ (ins' x dx)).get v).size = ((Ins.views _ (ins' x dx')).get v).size ∧
        ((Ins.views _ (ins' x dx)).get v).dims = ((Ins.views _ (ins' x dx')).get v).dims ∧
        (act v.idx = false → ∀ j : Int,
          ((Ins.views _ (ins' x dx)).get v).read j = ((Ins.views _ (ins' x dx')).get v).read j) ∧
        ((Ins.views _ (ins' x dx)).get v).read (i.val : Int) =
          ((Ins.views _ (ins' x dx')).get v).read (i.val : Int)) ∧
      (init' x dx).2[i] = (init' x dx').2[i]) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x => k.run (params x) (ins x) gdims (init x) (hI x))
      (fun x => (k.run (params x) (ins x) gdims (init x) (hI x), fun w =>
        Tensor.ofFn fun i : Fin m =>
          ((k.fwd pa ba rules acts).runAll (params' x (Tensor.replicate 1)) (ins' x (Tensor.replicate 1)) gdims
            (ms := [m, m]) ((init' x (Tensor.replicate 1)).1, (init' x (Tensor.replicate 1)).2, ())
            (hI' x (Tensor.replicate 1))).2.1[i] * w[i])) := by
  let := rclikeOfOps R
  have hfwd := hasFwdFDeriv_run k pa ba rules acts hr hcl hp hb gdims hs b hb0 db hdb hinit hI hI'
  refine hasRevFDeriv_of_local hfwd fun x dx dx' i hi => ?_
  obtain ⟨hv, hin0⟩ := hag x dx dx' i hi
  show ((k.fwd pa ba rules acts).runAll (params' x dx) (ins' x dx) gdims (ms := [m, m])
      ((init' x dx).1, (init' x dx).2, ()) (hI' x dx)).2.1[i] =
    ((k.fwd pa ba rules acts).runAll (params' x dx') (ins' x dx') gdims (ms := [m, m])
      ((init' x dx').1, (init' x dx').2, ()) (hI' x dx')).2.1[i]
  have hI₂ : (k.fwd pa ba rules acts).IndependentAll (params' x dx) (Ins.views _ (ins' x dx')) gdims [m, m] := by
    rw [hpar x dx dx']; exact hI' x dx'
  have e := runAll_snd_local (k.fwd pa ba rules acts) act hl (Lemmas.dualList_allActive_one b hb0) (params' x dx)
    (ins' x dx) (ins' x dx') gdims
    (init' x dx).1 (init' x dx').1 (init' x dx).2 (init' x dx').2 (hI' x dx) hI₂ i
    (fun v => (hv v).1) (fun v => (hv v).2.1) (fun v => (hv v).2.2.1) (fun v => (hv v).2.2.2) hin0
  rw [e]
  have key : ∀ (p : Env R (k.fwd pa ba rules acts).sig.params) (_ : p = params' x dx')
      (h : (k.fwd pa ba rules acts).IndependentAll p (Ins.views _ (ins' x dx')) gdims [m, m]),
      ((k.fwd pa ba rules acts).runAll p (ins' x dx') gdims (ms := [m, m])
        ((init' x dx').1, (init' x dx').2, ()) h).2.1[i] =
      ((k.fwd pa ba rules acts).runAll (params' x dx') (ins' x dx') gdims (ms := [m, m])
        ((init' x dx').1, (init' x dx').2, ()) (hI' x dx')).2.1[i] := by
    intro p hp h
    subst hp
    rfl
  exact key _ (hpar x dx dx') hI₂

end Kernel.Lemmas

end NumLean.KernelLang
