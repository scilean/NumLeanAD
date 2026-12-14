/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD
public import NumLeanADKernel.Site.Pattern
public meta import NumLeanADKernel.Site.Pattern
public import NumLean.Kernel.Lib.MapLemmas

/-!
# `Tensor.map` and `Tensor.zipWith` as kernel sites

`x.map f` and `x.zipWith f y` run a tree `k : MapExpr R _ _` that NumLean compiled from `f`
(`NumLean/Tensor/Operations.lean`). NumLean also gives the tree as a per-element kernel of the IR,
`MapExpr.elemKernel k` (`NumLean/Kernel/Lib/Map.lean`): the work item `g` reads the entry `g` of every input and
returns the tree at them, with the captured scalars and the literals of the tree as its parameters. So a map is a
kernel site, `Tensor.ofFnK` of its entries with that kernel as the certificate, and its derivative is a launch of
the derivative of the kernel, as for every other site (`Site/Lift.lean`):

* `MapExpr.Lemmas.evalAt_elemKernel_map`, `evalAt_elemKernel_zip`: the work item `j` of the kernel of the tree
  computes `f x[j]` (`f x[j] y[j]`), from `IsMap₁` (`IsMap₂`), the proof that the map carries;
* `OfFnKernel.ofEval`: the certificate of a kernel that computes a function over `Fin n`, with the launch of
  `KernelOps`;
* `Tensor.Lemmas.map_eq_ofFnK`, `zipWith_eq_ofFnK`: the map of a tensor over any index type is the site over its
  entries in storage order (`map_eq_ofFnK_fin`, `zipWith_eq_ofFnK_fin` over `Fin n`);
* `mapSite?`: the site of a map in a goal, with the kernel and the tuple of its parameters evaluated, so that the
  kernel is a closed term and the parameters are the captured scalars and the literals of `f`.
-/

@[expose] public section

namespace NumLean.MapExpr

open NumLean.KernelLang NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {nparam : Nat}

/-- **The work item `j` of the kernel of the tree of a map computes `f x[j]`.** -/
theorem Lemmas.evalAt_elemKernel_map (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) {n : Nat} (x : R^[n]) (j : Fin n) :
    k.elemKernel.evalAt (k.kernelParams params) (Ins.views k.kernelSig.bufs (AnyBuf.ofTensor x, ())) j.val [n]
      = f x[j] := by
  refine (Lemmas.evalAt_elemKernel k params _ j.val [n]).trans ((hk _).trans ?_)
  exact congrArg f (AnyBuf.Lemmas.read_ofTensor x j)

/-- **The work item `j` of the kernel of the tree of a map of two tensors computes `f x[j] y[j]`.** -/
theorem Lemmas.evalAt_elemKernel_zip (k : MapExpr R 2 nparam) (params : Fin nparam → R) (f : R → R → R)
    (hk : IsMap₂ k params f) {n : Nat} (x y : R^[n]) (j : Fin n) :
    k.elemKernel.evalAt (k.kernelParams params)
      (Ins.views k.kernelSig.bufs (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) j.val [n] = f x[j] y[j] := by
  refine (Lemmas.evalAt_elemKernel k params _ j.val [n]).trans ((hk _).trans ?_)
  exact congrArg₂ f (AnyBuf.Lemmas.read_ofTensor x j) (AnyBuf.Lemmas.read_ofTensor y j)

end NumLean.MapExpr

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The certificate of a kernel of reals that computes `g` over `Fin n`**, with the launch of `KernelOps`.
Reducible: a site with this certificate has the kernel, the parameters and the buffers as a literal. -/
@[reducible] def OfFnKernel.ofEval [KernelOps R] {n : Nat} (kernel : ElemKernel .real)
    (params : Env R kernel.sig.params) (ins : Ins R kernel.sig.bufs) (g : Fin n → R)
    (h : ∀ j : Fin n, kernel.evalAt params (Ins.views kernel.sig.bufs ins) j.val [n] = g j) : OfFnKernel R g where
  kernel := kernel
  params := params
  ins := ins
  evalAt_eq := h

end NumLean.KernelLang

namespace NumLean.Tensor

open NumLean.KernelLang

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [TensorKernelOps Rs R] [LawfulTensorKernelOps Rs R] [KernelOps R] {nparam : Nat}

/-- **A map over `Fin n` is the kernel site of its entries.** -/
theorem Lemmas.map_eq_ofFnK_fin {k : MapExpr R 1 nparam} {params : Fin nparam → R} (f : R → R) {n : Nat}
    (x : R^[n]) (hk : IsMap₁ k params f) (c : MapCode₁ Rs k) (cert : OfFnKernel R fun i : Fin n => f x[i]) :
    x.map f hk c = Tensor.ofFnK (fun i : Fin n => f x[i]) cert :=
  (Lemmas.map_eq_ofFn f x hk c).trans (Lemmas.ofFnK_eq _ cert).symm

/-- **A map of two tensors over `Fin n` is the kernel site of its entries.** -/
theorem Lemmas.zipWith_eq_ofFnK_fin {k : MapExpr R 2 nparam} {params : Fin nparam → R} (f : R → R → R) {n : Nat}
    (x y : R^[n]) (hk : IsMap₂ k params f) (c : MapCode₂ Rs k)
    (cert : OfFnKernel R fun i : Fin n => f x[i] y[i]) :
    x.zipWith f y hk c = Tensor.ofFnK (fun i : Fin n => f x[i] y[i]) cert :=
  (Lemmas.zipWith_eq_ofFn f x y hk c).trans (Lemmas.ofFnK_eq _ cert).symm

variable {I : Type} {nI : Nat} [IndexType I nI]

/-- **A map is the kernel site of its entries in storage order**, read over the index type. -/
theorem Lemmas.map_eq_ofFnK {k : MapExpr R 1 nparam} {params : Fin nparam → R} (f : R → R) (x : Tensor R I)
    (hk : IsMap₁ k params f) (c : MapCode₁ Rs k)
    (cert : OfFnKernel R fun i : Fin nI => f (x.reindex (J := Fin nI) rfl)[i]) :
    x.map f hk c = (Tensor.ofFnK (fun i : Fin nI => f (x.reindex (J := Fin nI) rfl)[i]) cert).reindex (J := I) rfl := by
  rw [Lemmas.ofFnK_eq, Lemmas.map_eq_ofFn]
  exact Lemmas.ext fun i => by
    simp only [Lemmas.getElem_reindex_of_fin, Lemmas.getElem_reindex_to_fin, Lemmas.getElem_ofFn,
      IndexType.fromFin_toFin]

/-- **A map of two tensors is the kernel site of its entries in storage order**, read over the index type. -/
theorem Lemmas.zipWith_eq_ofFnK {k : MapExpr R 2 nparam} {params : Fin nparam → R} (f : R → R → R)
    (x y : Tensor R I) (hk : IsMap₂ k params f) (c : MapCode₂ Rs k)
    (cert : OfFnKernel R fun i : Fin nI =>
      f (x.reindex (J := Fin nI) rfl)[i] (y.reindex (J := Fin nI) rfl)[i]) :
    x.zipWith f y hk c = (Tensor.ofFnK (fun i : Fin nI =>
      f (x.reindex (J := Fin nI) rfl)[i] (y.reindex (J := Fin nI) rfl)[i]) cert).reindex (J := I) rfl := by
  rw [Lemmas.ofFnK_eq, Lemmas.zipWith_eq_ofFn]
  exact Lemmas.ext fun i => by
    simp only [Lemmas.getElem_reindex_of_fin, Lemmas.getElem_reindex_to_fin, Lemmas.getElem_ofFn,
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
  /-- A name for the site: after the declaration that the map is in, when the proof that the map carries is one
  of its auxiliary theorems (`foo._proof_3` gives `foo.map_3`). -/
  name? : Option Name

/-- The entries of a vector `![a, b, …]`. -/
partial def vecEntries? (e : Expr) : Option (Array Expr) :=
  match e.getAppFnArgs with
  | (``Matrix.vecEmpty, _) => some #[]
  | (``Matrix.vecCons, #[_, _, a, t]) => (vecEntries? t).map (#[a] ++ ·)
  | _ => none

/-- The literals of a tree that is a term of constructors, in the order of `MapExpr.lits`. -/
partial def treeLits? (k : Expr) : Option (Array Expr) := do
  let .const c _ := k.getAppFn | none
  let args := k.getAppArgs
  guard (c.getPrefix == ``NumLean.MapExpr && args.size > 3)
  if c == ``NumLean.MapExpr.lit then return #[args[3]!]
  if c == ``NumLean.MapExpr.var || c == ``NumLean.MapExpr.param then return #[]
  -- `npow n a`: the exponent is data of the node, not a subtree
  let first := if c == ``NumLean.MapExpr.npow then 4 else 3
  (args.extract first args.size).foldlM (fun acc a => return acc ++ (← treeLits? a)) #[]

/-- **The site of a map** `x.map f` or `x.zipWith f y` (`Tensor.Lemmas.map_eq_ofFnK`, …): the certificate is
`OfFnKernel.ofEval` of the kernel of the tree, evaluated to a closed term, on the tuple of the captured scalars
and the literals of the tree and on the tensors in storage order. `none` when the term is not a map, when its
tree or its parameters are not literals, or without lawful kernels of the storage. -/
def mapSite? (e : Expr) : MetaM (Option MapSite) := do
  let unary := e.isAppOfArity ``NumLean.Tensor.map 16
  unless unary || e.isAppOfArity ``NumLean.Tensor.zipWith 17 do return none
  let args := e.getAppArgs
  let o := if unary then 0 else 1
  let f := args[9]!
  let xs := args.extract 10 (11 + o)
  let k := args[12 + o]!
  let params := args[13 + o]!
  let hk := args[14 + o]!
  let c := args[15 + o]!
  let fin := args[2]!.isAppOfArity ``Fin 1
  let some ps := vecEntries? params
    | trace[NumLeanAD.kernelSite] "the parameters of the map are not a literal vector{indentExpr params}"
      return none
  let some ls := treeLits? k
    | trace[NumLeanAD.kernelSite] "the tree of the map is not a term of constructors{indentExpr k}"
      return none
  -- the equation of the map, up to the certificate
  let thmName := match unary, fin with
    | true, true => ``NumLean.Tensor.Lemmas.map_eq_ofFnK_fin
    | true, false => ``NumLean.Tensor.Lemmas.map_eq_ofFnK
    | false, true => ``NumLean.Tensor.Lemmas.zipWith_eq_ofFnK_fin
    | false, false => ``NumLean.Tensor.Lemmas.zipWith_eq_ofFnK
  let some thm ← observing? (mkAppM thmName (#[f] ++ xs ++ #[hk, c]))
    | trace[NumLeanAD.kernelSite] "the map has no equation with `Tensor.ofFn` (lawful kernels of the storage)"
      return none
  let .forallE _ certTy _ _ ← instantiateMVars (← inferType thm) | return none
  let g := certTy.appArg!
  -- the kernel of the tree, a closed term
  let K ← reduce (← mkAppM ``NumLean.MapExpr.elemKernel #[k]) (explicitOnly := false) (skipTypes := false) (skipProofs := true)
  if K.hasFVar || K.hasMVar then
    trace[NumLeanAD.kernelSite] "the kernel of the tree is not a closed term{indentExpr K}"
    return none
  let flat ← if fin then pure xs else xs.mapM fun x => mkAppM ``NumLean.KernelLang.flatT #[x]
  let ps' ← mkTuple (ps ++ ls)
  let ins ← mkTuple (← flat.mapM fun x => mkAppM ``NumLean.KernelLang.AnyBuf.ofTensor #[x])
  let evalThm := if unary then ``NumLean.MapExpr.Lemmas.evalAt_elemKernel_map
    else ``NumLean.MapExpr.Lemmas.evalAt_elemKernel_zip
  let h ← mkAppM evalThm (#[k, params, f, hk] ++ flat)
  let some cert ← observing? (mkAppM ``NumLean.KernelLang.OfFnKernel.ofEval #[K, ps', ins, g, h])
    | trace[NumLeanAD.kernelSite] "the kernel of the tree, evaluated, is not the kernel of the map{indentExpr K}"
      return none
  let proof := mkApp thm cert
  let some (_, _, rhs) := (← inferType proof).eq? | return none
  let rhs := rhs.headBeta
  let (site, wrap?) ←
    if fin then pure (rhs, none)
    else
      let site := rhs.appFn!.appArg!
      let wrap ← withLocalDeclD `t (← inferType site) fun t =>
        mkLambdaFVars #[t] (mkApp2 rhs.appFn!.appFn! t rhs.appArg!)
      pure (site, some wrap)
  let name? := match hk.getAppFn with
    | .const (.str p s) _ => if s.startsWith "_proof_" then some (.str p ("map_" ++ s.drop 7)) else none
    | _ => none
  return some { site, wrap?, proof, name? }

end NumLeanADKernel.Site
