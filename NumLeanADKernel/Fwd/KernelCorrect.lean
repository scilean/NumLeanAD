import NumLeanADKernel.Fwd.WStmtCorrect

/-!
# The derivative program computes the derivative

`WKernel.Lemmas.fwd_stores`: **the theorem of forward mode.** Take a work-group program `k`, the flags of the
parameters and of the buffers to differentiate, and a family of inputs: parameters and buffers that are functions
of a point `p` of any normed space. If the inputs of the derivative program `k.fwd` are the inputs at `p₀` and
their tangents in a direction `dp` (`VMap.Rel`, `VMap.BufsRel` through the maps of the flags), and the launch at
`p₀` meets no point without a derivative (`WKernel.Smooth`), then the stores of the launch of `k.fwd` are the
stores of the launch of `k` at `p₀`, each followed by the store of its tangent (`WritesRel`).

`WritesRel.run` reads this at an output: the output of reals `b` of `k` after the launch, as a function of `p`,
has a Fréchet derivative at `p₀` in every entry, and its value in the direction `dp` is the entry of the tangent
output of `k.fwd` (`WKernel.Lemmas.fwd_run`).
-/

open Filter Topology

namespace KernelLang

open NumLean NumLean.Tensor

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p₀ dp : P}
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]

/-! ### The maps of the flags are well formed -/

namespace VMap

variable {Γ Γ' : List Ty}

theorem Wf.id_nil : (VMap.id : VMap [] []).Wf where
  prim_inj v := by cases v
  tan_ne_prim v := by cases v
  tan_inj v := by cases v
  full v := by cases v

theorem Wf.cons {m : VMap Γ Γ'} (h : m.Wf) (τ : Ty) : (m.cons (allActive 0 && τ.isDiff) τ).Wf := by
  cases hτ : τ.isDiff with
  | true => exact h.dual τ
  | false => exact h.keep hτ

/-- With every position marked, the map is well formed. -/
theorem Wf.ofMask_allActive : ∀ Γ : List Ty, (VMap.ofMask allActive Γ).Wf
  | [] => Wf.id_nil
  | τ :: Γ => (Wf.ofMask_allActive Γ).cons τ

theorem counters_ty : ∀ {n : Nat} {τ : Ty}, Var (counters n) τ → τ.isDiff = false
  | _ + 1, _, .here => rfl
  | _ + 1, _, .there v => counters_ty v

/-- Nothing to differentiate among integers. -/
theorem Wf.id_counters (n : Nat) : (VMap.id : VMap (counters n) (counters n)).Wf where
  prim_inj _ _ e := e
  tan_ne_prim _ _ _ e := by simp [VMap.id] at e
  tan_inj _ _ _ _ e := by simp [VMap.id] at e
  full v _ := counters_ty v

/-- An environment that does not depend on the point. -/
theorem Rel.id_const (ρ : Env ℝ Γ) : (VMap.id : VMap Γ Γ).Rel p₀ dp (fun _ => ρ) ρ where
  prim _ := rfl
  tan _ := TyRel.const _

variable {m : VMap Γ Γ'} {B : P → Bufs ℝ Γ} {B' : Bufs ℝ Γ'}

/-- A shared array of zeros and its tangent array of zeros, before the others. -/
theorem BufsRel.dual_zero (h : m.BufsRel p₀ dp B B') (τ : Ty) (n : Nat) :
    (m.dual τ).BufsRel p₀ dp (fun p => (({ size := n, get := fun _ => τ.zero } : BufView ℝ τ), B p))
      (({ size := n, get := fun _ => τ.zero } : BufView ℝ τ),
        ({ size := n, get := fun _ => τ.zero } : BufView ℝ τ), B') where
  size b := by
    cases b with
    | here => exact .of_forall fun _ => rfl
    | there b => exact h.size b
  dims b := by
    cases b with
    | here => exact .of_forall fun _ => rfl
    | there b => exact h.dims b
  prim b j hj := by
    cases b with
    | here => rfl
    | there b => exact h.prim b j hj
  tsize b db hb := by
    cases b with
    | here => simp only [VMap.dual, Option.some.injEq] at hb; subst hb; rfl
    | there b =>
      simp only [VMap.dual, Option.map_eq_some_iff] at hb
      obtain ⟨u, hu, rfl⟩ := hb
      exact h.tsize b u hu
  tan b j hj := by
    cases b with
    | here => exact TyRel.const _
    | there b =>
      have := h.tan b j hj
      unfold tanBuf at this ⊢
      simp only [VMap.dual]
      cases ht : m.tan b with
      | some db => rw [ht] at this; exact this
      | none => rw [ht] at this; exact this

/-- A shared array of zeros without a tangent array, before the others. -/
theorem BufsRel.keep_zero (h : m.BufsRel p₀ dp B B') (τ : Ty) (n : Nat) :
    (m.keep τ).BufsRel p₀ dp (fun p => (({ size := n, get := fun _ => τ.zero } : BufView ℝ τ), B p))
      (({ size := n, get := fun _ => τ.zero } : BufView ℝ τ), B') where
  size b := by
    cases b with
    | here => exact .of_forall fun _ => rfl
    | there b => exact h.size b
  dims b := by
    cases b with
    | here => exact .of_forall fun _ => rfl
    | there b => exact h.dims b
  prim b j hj := by
    cases b with
    | here => rfl
    | there b => exact h.prim b j hj
  tsize b db hb := by
    cases b with
    | here => simp [VMap.keep] at hb
    | there b =>
      simp only [VMap.keep, Option.map_eq_some_iff] at hb
      obtain ⟨u, hu, rfl⟩ := hb
      exact h.tsize b u hu
  tan b j hj := by
    cases b with
    | here => exact TyRel.const _
    | there b =>
      have := h.tan b j hj
      unfold tanBuf at this ⊢
      simp only [VMap.keep]
      cases ht : m.tan b with
      | some db => rw [ht] at this; exact this
      | none => rw [ht] at this; exact this

/-- **The shared arrays before the first step**: zeros, and zeros for their tangents. -/
theorem BufsRel.zerosN : ∀ (shared : List Ty) (ssize : List Nat),
    (VMap.ofMask allActive shared).BufsRel p₀ dp (fun _ => (Bufs.zerosN shared ssize : Bufs ℝ shared))
      (Bufs.zerosN (dualList allActive shared) (dualSizes allActive shared ssize))
  | [], _ =>
    { size := fun b => by cases b
      dims := fun b => by cases b
      prim := fun b => by cases b
      tsize := fun b => by cases b
      tan := fun b => by cases b }
  | τ :: shared, ssize => by
    have ih : (VMap.ofMask allActive shared).BufsRel p₀ dp
        (fun _ => (Bufs.zerosN shared ssize.tail : Bufs ℝ shared))
        (Bufs.zerosN (dualList allActive shared) (dualSizes allActive shared ssize.tail)) :=
      BufsRel.zerosN shared ssize.tail
    cases τ with
    | real => exact ih.dual_zero .real (ssize.headD 0)
    | arr s => exact ih.dual_zero (.arr s) (ssize.headD 0)
    | int => exact ih.keep_zero .int (ssize.headD 0)
    | bool => exact ih.keep_zero .bool (ssize.headD 0)
    | uint b => exact ih.keep_zero (.uint b) (ssize.headD 0)
    | iarr s => exact ih.keep_zero (.iarr s) (ssize.headD 0)

end VMap

/-! ### The launch -/

namespace WKernel.Lemmas

variable (k : WKernel) (pa ba : List Bool) {params : P → Env ℝ k.sig.params} {bufs : P → Bufs ℝ k.sig.bufs}
  {params' : Env ℝ (k.fwd pa ba).sig.params} {bufs' : Bufs ℝ (k.fwd pa ba).sig.bufs}

/-- The stores of one group. -/
theorem fwd_evalGroup (hp : (VMap.ofMask (maskOf pa) k.sig.params).Rel p₀ dp params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsRel p₀ dp bufs bufs') (gdims : List Nat) (g : Nat)
    (hs : k.body.Smooth (S := k.asig) k.lsize (k.gparams (params p₀) gdims g) (bufs p₀) g () k.initState) :
    WritesRel p₀ dp (VMap.ofMask allActive k.sig.outs) (fun q => k.evalGroup (params q) (bufs q) gdims g)
      ((k.fwd pa ba).evalGroup params' bufs' gdims g) := by
  have hinit : StRel p₀ dp (VMap.ofMask allActive k.shared) (VMap.ofMask allActive k.sig.outs)
      (VMap.id : VMap (counters k.laxes.length) (counters k.laxes.length))
      (fun _ : P => (k.initState : WState ℝ k.shared k.sig.outs k.lsize _))
      ((k.fwd pa ba).initState : WState ℝ (k.fwd pa ba).shared (k.fwd pa ba).sig.outs k.lsize _) :=
    { sh := VMap.BufsRel.zerosN k.shared k.ssize
      pv := fun _ => VMap.Rel.id_const _
      outs := .nil (.of_forall fun _ => rfl) }
  exact (WStmt.fwd_correct (S := k.asig)
    (σ := { params := VMap.pre (counters k.laxes.length) (VMap.ofMask (maskOf pa) k.sig.params)
            bufs := VMap.ofMask (maskOf ba) k.sig.bufs
            outs := VMap.ofMask allActive k.sig.outs })
    (params := fun q => k.gparams (params q) gdims g) (bufs := bufs)
    (params' := (k.fwd pa ba).gparams params' gdims g) (bufs' := bufs')
    (hp.pre (counters k.laxes.length) (axisEnv k.laxes.length gdims g)) hb
    (VMap.Wf.ofMask_allActive k.shared) k.lsize g k.body VMap.id (VMap.Wf.id_counters _) ()
    (fun _ => k.initState) _ hinit hs).outs

/-- **The derivative program computes the derivative.** Along a family of inputs whose values at `p₀` and
tangents in the direction `dp` are the inputs of `k.fwd`, and when the launch at `p₀` meets no point without a
derivative, the stores of the launch of `k.fwd` are the stores of the launch of `k`, each followed by the store of
its tangent. -/
theorem fwd_stores (hp : (VMap.ofMask (maskOf pa) k.sig.params).Rel p₀ dp params params')
    (hb : (VMap.ofMask (maskOf ba) k.sig.bufs).BufsRel p₀ dp bufs bufs') (gdims : List Nat)
    (hs : k.Smooth (params p₀) (bufs p₀) gdims) :
    WritesRel p₀ dp (VMap.ofMask allActive k.sig.outs) (fun q => k.stores (params q) (bufs q) gdims)
      ((k.fwd pa ba).stores params' bufs' gdims) :=
  WritesRel.flatMap _ _ _ fun g hg => fwd_evalGroup k pa ba hp hb gdims g (hs g (List.mem_range.mp hg))

end WKernel.Lemmas

end KernelLang
