/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD
public import NumLeanADKernel.Site.Pattern
public meta import NumLeanADKernel.Site.Pattern
public import NumLean.Kernel.MapLemmas

/-!
# `Tensor.map` and `Tensor.zipWith` as kernel sites

`x.map f` and `x.zipWith f y` carry a kernel that NumLean's `compile_map` translated from `f`
(`NumLean/Kernel/Map.lean`), with the translator of `Tensor.ofFnK`: the argument `c` of the map is, for every tensor
over `Fin nI`, an `OfFnKernel` of the entries (`MapKernel.toOfFn`). So a map is a kernel site, the `Tensor.ofFnK` of
its entries with that certificate, and its derivative is a launch of the derivative of the kernel, as for every other
site (`Site/Lift.lean`):

* `Tensor.Lemmas.map_eq_ofFnK`, `zipWith_eq_ofFnK`: the map of a tensor over any index type is the site over its
  entries in storage order (`map_eq_ofFnK_fin`, `zipWith_eq_ofFnK_fin` over `Fin n`);
* `mapSite?`: the site of a map in a goal.
-/

@[expose] public section

namespace NumLean.Tensor

open NumLean.KernelLang

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] {X : Type} {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [ke : KernelElem X R]

/-- **A map over `Fin n` is the kernel site of its entries.** -/
theorem Lemmas.map_eq_ofFnK_fin (f : X → X) {n : Nat} (x : Tensor X (Fin n))
    (c : ∀ x : Tensor X (Fin n), MapKernel R (fun i : Fin n => f x[i]) x) :
    x.map f c = Tensor.ofFnK (fun i : Fin n => f x[i]) (c x).toOfFn :=
  (Lemmas.map_eq_ofFn f x c).trans (Lemmas.ofFnK_eq _ (c x).toOfFn).symm

/-- **A map of two tensors over `Fin n` is the kernel site of its entries.** -/
theorem Lemmas.zipWith_eq_ofFnK_fin (f : X → X → X) {n : Nat} (x y : Tensor X (Fin n))
    (c : ∀ x y : Tensor X (Fin n), MapKernel R (fun i : Fin n => f x[i] y[i]) x) :
    x.zipWith f y c = Tensor.ofFnK (fun i : Fin n => f x[i] y[i]) (c x y).toOfFn :=
  (Lemmas.zipWith_eq_ofFn f x y c).trans (Lemmas.ofFnK_eq _ (c x y).toOfFn).symm

variable {I : Type} {nI : Nat} [IndexType I nI]

/-- **A map is the kernel site of its entries in storage order**, read over the index type. -/
theorem Lemmas.map_eq_ofFnK (f : X → X) (x : Tensor X I)
    (c : ∀ x : Tensor X (Fin nI), MapKernel R (fun i : Fin nI => f x[i]) x) :
    x.map f c = (Tensor.ofFnK (fun i : Fin nI => f (flatT x)[i]) (c (flatT x)).toOfFn).reindex (J := I) rfl := by
  rw [Lemmas.ofFnK_eq, Lemmas.map_eq_ofFn]
  exact Lemmas.ext fun i => by
    simp only [flatT, Lemmas.getElem_reindex_of_fin, Lemmas.getElem_reindex_to_fin, Lemmas.getElem_ofFn,
      IndexType.fromFin_toFin]

/-- **A map of two tensors is the kernel site of its entries in storage order**, read over the index type. -/
theorem Lemmas.zipWith_eq_ofFnK (f : X → X → X) (x y : Tensor X I)
    (c : ∀ x y : Tensor X (Fin nI), MapKernel R (fun i : Fin nI => f x[i] y[i]) x) :
    x.zipWith f y c = (Tensor.ofFnK (fun i : Fin nI => f (flatT x)[i] (flatT y)[i])
      (c (flatT x) (flatT y)).toOfFn).reindex (J := I) rfl := by
  rw [Lemmas.ofFnK_eq, Lemmas.zipWith_eq_ofFn]
  exact Lemmas.ext fun i => by
    simp only [flatT, Lemmas.getElem_reindex_of_fin, Lemmas.getElem_reindex_to_fin, Lemmas.getElem_ofFn,
      IndexType.fromFin_toFin]

end NumLean.Tensor

end

public meta section

namespace NumLeanADKernel.Site

open Lean Meta
open NumLean NumLean.KernelLang

/-- **A map as a kernel site.** -/
structure MapSite where
  /-- The site `Tensor.ofFnK g cert` over `Fin n`. -/
  site : Expr
  /-- `fun t => t.reindex rfl`, the site read over the index type of the map; `none` over `Fin n`. -/
  wrap? : Option Expr
  /-- The map is the site (read over its index type). -/
  proof : Expr

/-- **The site of a map** `x.map f` or `x.zipWith f y` (`Tensor.Lemmas.map_eq_ofFnK`, …): the certificate is the one
that `compile_map` gave the map, at the tensors in storage order. `none` when the term is not a map. -/
def mapSite? (e : Expr) : MetaM (Option MapSite) := do
  let unary := e.isAppOfArity ``NumLean.Tensor.map 22
  unless unary || e.isAppOfArity ``NumLean.Tensor.zipWith 23 do return none
  let args := e.getAppArgs
  let fin := args[16]!.isAppOfArity ``Fin 1
  let thmName := match unary, fin with
    | true, true => ``NumLean.Tensor.Lemmas.map_eq_ofFnK_fin
    | true, false => ``NumLean.Tensor.Lemmas.map_eq_ofFnK
    | false, true => ``NumLean.Tensor.Lemmas.zipWith_eq_ofFnK_fin
    | false, false => ``NumLean.Tensor.Lemmas.zipWith_eq_ofFnK
  let proof ← mkAppM thmName (args.extract 19 args.size)
  let some (_, _, rhs) := (← instantiateMVars (← inferType proof)).eq? | return none
  let rhs ← Core.betaReduce rhs
  if fin then return some { site := rhs, wrap? := none, proof }
  let site := rhs.appFn!.appArg!
  let wrap ← withLocalDeclD `t (← inferType site) fun t =>
    mkLambdaFVars #[t] (mkApp2 rhs.appFn!.appFn! t rhs.appArg!)
  return some { site, wrap? := some wrap, proof }

end NumLeanADKernel.Site
