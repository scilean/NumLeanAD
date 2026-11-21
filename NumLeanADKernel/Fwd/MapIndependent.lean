import NumLeanKernel

/-!
# The independence of a launch that stores once per work item

`map_independent k` proves, for a family of programs `k l` of the shape

```lean
def k (l : Nat) : WKernel := workgroup% … [..] -> [z] items l =>
  if c then
    z[gid] := e
```

(one step, no shared array, at most one store per work item, at its own index), after `derive_steps k`:

* `k_outKeys`: the stores of a group to the output, one per work item that stores, at `g l + lid`;
* `k_independent l params bufs gdims m : (k l).Independent params bufs gdims m`, for every input, group size,
  grid and output size: the proof that `WKernel.run` asks for.

The condition `c` and the value `e` are arbitrary. A program of another shape is refused by the `rfl` that reads
the step.
-/

open KernelLang NumLean NumLean.Tensor

namespace KernelLang

set_option hygiene false in
open Lean in
/-- `map_independent k`: the independence of the launch of `k l`, a program that stores once per work item at its
own index (`Fwd/MapIndependent.lean`). -/
macro "map_independent " k:ident : command => do
  let keys := mkIdent (k.getId.appendAfter "_outKeys")
  let indep := mkIdent (k.getId.appendAfter "_independent")
  let step := mkIdent (k.getId ++ `step0)
  `(
  /-- The stores of a group to the output: at most one per work item, at its own index (`map_independent`). -/
  theorem $keys {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (l : Nat)
      (params : Env R ($k l).sig.params) (bufs : Bufs R ($k l).sig.bufs) (gdims : List Nat) (g : Nat) :
      ∃ (c : Fin l → Bool) (v : Fin l → R),
        (($k l).evalGroup params bufs gdims g).filterMap (Write.realAt 0) =
          (List.finRange l).flatMap fun lid : Fin l =>
            bif c lid then [(((g * l + lid.val : Nat) : Int), v lid)] else [] := by
    obtain ⟨K, E, hs⟩ : ∃ K E, $step l = Stmt.ite K (Stmt.store Var.here Expr.gid E) Stmt.skip := ⟨_, _, rfl⟩
    have h0 : ($k l).evalGroup params bufs gdims g =
        ([] : List (Write R ($k l).sig.outs)) ++ (List.finRange l).flatMap fun lid =>
          Write.toOuts (S := ($k l).asig) (($step l).writes
            (wctx (S := ($k l).asig) l (($k l).gparams params gdims g) bufs g () ($k l).initState.sh lid.val)
            (($k l).initState (R := R)).pv[lid]) :=
      WStmt.Lemmas.out_eval_step (S := ($k l).asig) l (($k l).gparams params gdims g) bufs g ($step l) ()
        ($k l).initState
    refine ⟨fun lid => K.eval (wctx (S := ($k l).asig) l (($k l).gparams params gdims g) bufs g ()
        ($k l).initState.sh lid.val) (($k l).initState (R := R)).pv[lid],
      fun lid => E.eval (wctx (S := ($k l).asig) l (($k l).gparams params gdims g) bufs g ()
        ($k l).initState.sh lid.val) (($k l).initState (R := R)).pv[lid], ?_⟩
    rw [h0, List.nil_append, List.filterMap_flatMap]
    congr 1
    funext lid
    rw [hs]
    show List.filterMap (Write.realAt 0) (Write.toOuts (S := ($k l).asig) (shared := [])
        (bif K.eval (wctx (S := ($k l).asig) l (($k l).gparams params gdims g) bufs g ()
        ($k l).initState.sh lid.val) (($k l).initState (R := R)).pv[lid] then
          [{ target := Var.here, idx := ((g * l + lid.val : Nat) : Int),
             val := E.eval (wctx (S := ($k l).asig) l (($k l).gparams params gdims g) bufs g ()
               ($k l).initState.sh lid.val) (($k l).initState (R := R)).pv[lid] }]
        else [])) =
      bif K.eval (wctx (S := ($k l).asig) l (($k l).gparams params gdims g) bufs g ()
        ($k l).initState.sh lid.val) (($k l).initState (R := R)).pv[lid] then
        [(((g * l + lid.val : Nat) : Int), E.eval (wctx (S := ($k l).asig) l (($k l).gparams params gdims g) bufs g ()
          ($k l).initState.sh lid.val) (($k l).initState (R := R)).pv[lid])]
      else []
    cases K.eval (wctx (S := ($k l).asig) l (($k l).gparams params gdims g) bufs g ()
        ($k l).initState.sh lid.val) (($k l).initState (R := R)).pv[lid] <;> rfl

  /-- **The launch is independent**, for every input, group size, grid and output size (`map_independent`). -/
  theorem $indep {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (l : Nat)
      (params : Env R ($k l).sig.params) (bufs : Bufs R ($k l).sig.bufs) (gdims : List Nat) (m : Nat) :
      ($k l).Independent params bufs gdims m := by
    refine ⟨fun g _ => WStmt.Lemmas.raceFree_of_allSteps (S := ($k l).asig) ($k l).lsize
      (($k l).gparams params gdims g) bufs g ($k l).body ?_ () ($k l).initState, ?_⟩
    · show WStmt.AllSteps _ ((WStmt.step ($step l)).seq WStmt.skip)
      exact ⟨WStmt.Lemmas.stepSafe_of_noShared _ _ _ _ _ rfl, trivial⟩
    · unfold WKernel.outStores WKernel.stores
      rw [List.filterMap_flatMap]
      choose c v hcv using fun g => $keys l params bufs gdims g
      rw [show (fun g => (($k l).evalGroup params bufs gdims g).filterMap (Write.realAt 0)) = _ from funext hcv,
        Lemmas.flatMap_flatMap_product]
      rw [show (fun p : Nat × Fin l => bif c p.1 p.2 then [(((p.1 * l + p.2.val : Nat) : Int), v p.1 p.2)] else []) =
        fun p => if c p.1 p.2 = true then [(((p.1 * l + p.2.val : Nat) : Int), v p.1 p.2)] else [] from
          funext fun p => by cases c p.1 p.2 <;> rfl]
      refine Stores.Lemmas.independent_flatMap_ite _ (List.nodup_range.product (List.nodup_finRange l)) _ _ _
        (fun p _ q _ _ _ h => ?_)
      have h' : p.1 * l + p.2.val = q.1 * l + q.2.val := by exact_mod_cast h
      have hlt1 := p.2.isLt
      have hlt2 := q.2.isLt
      have e2 : p.2.val = q.2.val := by
        have h1 : (p.1 * l + p.2.val) % l = p.2.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]
        have h2 : (q.1 * l + q.2.val) % l = q.2.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
        rw [← h1, ← h2, h']
      have e1 : p.1 = q.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < l) (by omega)
      exact Prod.ext e1 (Fin.ext e2))

end KernelLang
