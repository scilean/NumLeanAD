/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import NumLeanADTests.Spike.Packing
import NumLeanAD

/-!
# Spikes B and C: function variables

Same input class as `Packing`. Nothing is packed, no rule mentions the rest of the program. The
output is `fun x dx => let p₁ := T₁; …; let pₙ := Tₙ; pₙ` with `Tᵢ` the output body of the
`*`/`+` rule at the pair variables of the operands. The proof is a telescope of O(1)-sized
declarations `I, I', hI, F₁, F₁', h₁, …` (`have` for the `h`, `let` for the functions) with
`hᵢ := ⊙-rule (f := F_a) (g := F_b) h_a h_b`. Everything is built with explicit de Bruijn indices;
the work per binding is a constant number of small terms.

* `synth` (spike B, kernel def-eq): the telescope ends in the last `h`, and the kernel unfolds the
  `F`s to see `Fₙ ≡ f` and `Fₙ' ≡ f'`. The kernel accepts this `let`/`have` shape, so the redex
  and inlined variants were not tried.
* `synthEq` (spike C, per-binding equalities): the telescope ends in
  `Eq.mp (congrArg₂ (HasFwdFDeriv K) (funext A) (funext fun x => funext B)) hₙ`. `A` is, under
  `x`, the source's lets interleaved with `eᵢ : Fᵢ x = yᵢ := congrArg₂ (· ⊙ ·) e_a e_b`, and `B`,
  under `x dx`, the lets of `f'` interleaved with `eᵢ' : Fᵢ' x dx = pᵢ := congrArg₂ G e_a' e_b'`,
  where the closed `G = fun a b => <output body of the rule at a, b>` is built once per rule. The
  kernel checks each equation by one unfolding of `Fᵢ`, `Fᵢ'`, `yᵢ`, `pᵢ` and identifies the type
  of each telescope (`let y₁ := …; Fₙ x = yₙ`) with `Fₙ x = f x` by zeta.

The spike's measurements are `## spike-fnvars` in `Benchmarks/RESULTS.md`.
-/

namespace NumLeanADTests.Spike.FunVars

open Lean Meta Packing

/-- Replaces `fm x dx` and `gm x dx` (marker variables) by `pa`, `pb`, lifted over the lets. -/
partial def replaceOps (fm gm : FVarId) (pa pb : Expr) : Expr → Nat → Expr
  -- `e@ (…)`, with the space: NumLean's kernel notation declares the token `@(`, so `e@(…)` does not parse
  | e@ (.app (.app (.fvar i) _) _), d =>
    if i == fm then pa.liftLooseBVars 0 d else if i == gm then pb.liftLooseBVars 0 d else e
  | .app f a, d => .app (replaceOps fm gm pa pb f d) (replaceOps fm gm pa pb a d)
  | .letE n t v b nd, d =>
    .letE n (replaceOps fm gm pa pb t d) (replaceOps fm gm pa pb v d)
      (replaceOps fm gm pa pb b (d + 1)) nd
  | e, _ => e

/-- `(f', proof)` with `proof : pre f'`; `pre` is the relation applied to all but the output. With
`eqs` the proof ends in the per-binding equalities, else in the last `h` (kernel def-eq). -/
def build (pre f : Expr) (eqs : Bool) : MetaM (Expr × Expr) := do
  let (bs, _, p) ← parse f
  let n := bs.size
  let R := pre.getArg! 0; let rc := pre.getArg! 1; let nag := pre.getArg! 3; let ns := pre.getArg! 4
  let idR ← Rule.mk' ``NumLeanAD.HasFwdFDeriv.id_rule
  let mulR ← Rule.mk' ``HMul.hMul.arg_a0a1.HasFwdFDeriv_comp_rule
  let addR ← Rule.mk' ``HAdd.hAdd.arg_a0a1.HasFwdFDeriv_comp_rule
  let hasFwd := mkConst ``NumLeanAD.HasFwdFDeriv (List.replicate 3 .zero)
  let hasFwd := fun (F F' : Expr) => mkAppN hasFwd #[R, rc, R, nag, ns, R, nag, ns, F, F']
  let pairT := mkApp2 (prodConst ``Prod) R R
  let pairMk := fun (a b : Expr) => mkApp4 (prodConst ``Prod.mk) R R a b
  let fT := Expr.forallE `x R R .default
  let f'T := Expr.forallE `x R (.forallE `dx R pairT .default) .default
  let mulArgs := fun (fa fb fa' fb' ha hb : Expr) => #[R, rc, R, nag, ns, fa, fb, fa', fb', ha, hb]
  let addArgs := fun (fa fb fa' fb' ha hb : Expr) =>
    #[R, rc, R, nag, ns, R, nag, ns, fa, fb, fa', fb', ha, hb]
  -- a rule's output body (`x = #1`, `dx = #0`) at the operand markers `fm x dx`, `gm x dx`
  let fm : FVarId := ⟨`spikeFm⟩
  let gm : FVarId := ⟨`spikeGm⟩
  let tmpl := fun (rule : Rule) (args : Expr → Expr → Expr → Expr → Expr → Expr → Array Expr) =>
    (rule.app (args R R (.fvar fm) (.fvar gm) R R)).2.bindingBody!.bindingBody!
  let mulT := tmpl mulR mulArgs
  let addT := tmpl addR addArgs
  /- the proof: declaration `3k` is `Fₖ`, `3k+1` is `Fₖ'`, `3k+2` is `hₖ` (`k = 0` is `x`);
  `ref j d off` is declaration `d` seen from the value of declaration `j` under `off` binders -/
  let ref := fun (j d off : Nat) => Expr.bvar (j - 1 - d + off)
  let mut decls : Array (Name × Expr × Expr × Bool) :=
    #[(`I, fT, .lam `x R (.bvar 0) .default, false),
      (`I', f'T, .lam `x R (.lam `dx R (pairMk (.bvar 1) (.bvar 0)) .default) .default, false),
      (`hI, hasFwd (ref 2 0 0) (ref 2 1 0), (idR.app #[R, rc, R, nag, ns]).1, true)]
  -- the output: `p₁ … pₖ₋₁` in scope of `Tₖ`, after `x`, `dx`
  let mut ts : Array Expr := #[]
  for k in [0:n] do
    let i := k + 1
    let b := bs[k]!
    let (jF, jF', jh) := (3 * i, 3 * i + 1, 3 * i + 2)
    let (a, c) := (b.a, b.b)
    let (rule, args, t) := if b.head.getAppFn.constName? == some ``HMul.hMul then
      (mulR, mulArgs, mulT) else (addR, addArgs, addT)
    let rargs := fun (j : Nat) => args (ref j (3 * a) 0) (ref j (3 * c) 0) (ref j (3 * a + 1) 0)
      (ref j (3 * c + 1) 0) (ref j (3 * a + 2) 0) (ref j (3 * c + 2) 0)
    decls := decls.push (`F, fT, .lam `x R (mkApp2 b.head
        (.app (ref jF (3 * a) 1) (.bvar 0)) (.app (ref jF (3 * c) 1) (.bvar 0))) .default, false)
    decls := decls.push (`F', f'T, (rule.app (rargs jF')).2, false)
    decls := decls.push (`h, hasFwd (ref jh jF 0) (ref jh jF' 0), (rule.app (rargs jh)).1, true)
    -- `Tₖ` at depth `i + 1`: `x = #(i)`, `dx = #(i - 1)`, `pⱼ = #(i - 1 - j)`
    let opRef := fun (pos : Nat) =>
      if pos == 0 then pairMk (.bvar i) (.bvar (i - 1)) else Expr.bvar (i - 1 - pos)
    ts := ts.push (replaceOps fm gm (opRef a) (opRef c) (t.instantiate #[.bvar (i - 1), .bvar i]) 0)
  let N := decls.size
  let tele := fun (ds : Array (Name × Expr × Expr × Bool)) (body : Expr) =>
    ds.foldr (init := body) fun (nm, ty, v, nd) e => .letE nm ty v e nd
  let outRef := if p == 0 then pairMk (.bvar (n + 1)) (.bvar n) else Expr.bvar (n - p)
  let outBody := ts.foldr (init := outRef) fun t e => .letE `p pairT t e false
  let f' := Expr.lam `x R (.lam `dx R outBody .default) .default
  unless eqs do return (f', tele decls (ref N (3 * p + 2) 0))
  /- The equalities. Binders are counted as levels: the declarations are `0 … N-1`; under
  `funext x` the telescope `e₀, y₁, e₁, …` has `x = N`, `yᵢ = N + 2i`, `eᵢ = N + 2i + 1` with
  `eᵢ : Fᵢ x = yᵢ`; under `funext x dx` the telescope `e₀', p₁, e₁', …` has `x = N`, `dx = N + 1`,
  `pᵢ = N + 2i + 1`, `eᵢ' = N + 2i + 2` with `eᵢ' : Fᵢ' x dx = pᵢ`. `lv D l` is level `l` at
  depth `D`. -/
  let lv := fun (D l : Nat) => Expr.bvar (D - 1 - l)
  let eq := fun (T a b : Expr) => mkApp3 (mkConst ``Eq [1]) T a b
  let refl := fun (T a : Expr) => mkApp2 (mkConst ``Eq.refl [1]) T a
  let congr₂ := fun (T : Expr) => mkApp3 (mkConst ``congrArg₂ [1, 1, 1]) T T T
  let fext := fun (T F G h : Expr) =>
    mkAppN (mkConst ``funext [1, 1]) #[R, .lam `x R T .default, F, G, h]
  -- `fun a b => <output body of the rule at a, b>`, closed, one per rule
  let am : FVarId := ⟨`spikeAm⟩
  let bm : FVarId := ⟨`spikeBm⟩
  let mkG := fun (t : Expr) => do
    let g := replaceOps fm gm (.fvar am) (.fvar bm) t 0
    if g.hasLooseBVars then throwError "fnvars: the rule's output uses `x`, `dx` directly"
    return Expr.lam `a pairT (.lam `b pairT (g.abstract #[.fvar am, .fvar bm]) .default) .default
  let mulG ← mkG mulT
  let addG ← mkG addT
  let cR := congr₂ R
  let cP := congr₂ pairT
  let mut ea := #[(`e, eq R (.app (lv (N + 1) 0) (.bvar 0)) (.bvar 0), refl R (.bvar 0), true)]
  let xdx := pairMk (.bvar 1) (.bvar 0)
  let mut eb :=
    #[(`e, eq pairT (mkApp2 (lv (N + 2) 1) (.bvar 1) (.bvar 0)) xdx, refl pairT xdx, true)]
  for k in [0:n] do
    let i := k + 1
    let b := bs[k]!
    let (a, c) := (b.a, b.b)
    let mul := b.head.getAppFn.constName? == some ``HMul.hMul
    -- `yᵢ := Y_a ⊙ Y_c` at depth `N + 2i`, then `eᵢ` one deeper
    let y := fun (D j : Nat) => lv D (N + 2 * j)
    let D := N + 2 * i
    ea := ea.push (`y, R, mkApp2 b.head (y D a) (y D c), false)
    let D := D + 1
    let F := fun (j : Nat) => Expr.app (lv D (3 * j)) (lv D N)
    ea := ea.push (`e, eq R (F i) (y D i), mkAppN cR #[b.head, F a, y D a, F c, y D c,
      lv D (N + 2 * a + 1), lv D (N + 2 * c + 1)], true)
    -- `pᵢ := Tᵢ` at depth `N + 2i + 1`, then `eᵢ'` one deeper
    let pr := fun (D j : Nat) =>
      if j == 0 then pairMk (lv D N) (lv D (N + 1)) else lv D (N + 2 * j + 1)
    let D := N + 2 * i + 1
    eb := eb.push (`p, pairT, replaceOps fm gm (pr D a) (pr D c)
      ((if mul then mulT else addT).instantiate #[lv D (N + 1), lv D N]) 0, false)
    let D := D + 1
    let F' := fun (j : Nat) => mkApp2 (lv D (3 * j + 1)) (lv D N) (lv D (N + 1))
    eb := eb.push (`e, eq pairT (F' i) (pr D i), mkAppN cP #[if mul then mulG else addG,
      F' a, pr D a, F' c, pr D c, lv D (N + 2 * a + 2), lv D (N + 2 * c + 2)], true)
  let hf := fext R (lv N (3 * p)) f
    (.lam `x R (tele ea (lv (N + 2 * n + 2) (N + 2 * p + 1))) .default)
  let hf' := fext (.forallE `dx R pairT .default) (lv N (3 * p + 1)) f' <| .lam `x R
    (fext pairT (.app (lv (N + 1) (3 * p + 1)) (.bvar 0)) (.app f' (.bvar 0))
      (.lam `dx R (tele eb (lv (N + 2 * n + 3) (N + 2 * p + 2))) .default)) .default
  -- `hₚ` transported along `Fₚ = f` and `Fₚ' = f'`
  let rel := pre.appFn!
  let (F, F') := (lv N (3 * p), lv N (3 * p + 1))
  let relEq := mkAppN (mkConst ``congrArg₂ [1, 1, 1])
    #[fT, f'T, mkSort 0, rel, F, f, F', f', hf, hf']
  return (f', tele decls <| mkAppN (mkConst ``Eq.mp [0])
    #[mkApp2 rel F F', mkApp pre f', relEq, lv N (3 * p + 2)])

/-- The connection by kernel def-eq: the proof is the telescope ending in the last `h`. -/
public def synth (pre f : Expr) : MetaM (Expr × Expr) := build pre f false

/-- The connection by per-binding equalities: the proof is the same telescope ending in
`Eq.mp (congrArg₂ (HasFwdFDeriv K) (funext …) (funext …)) hₚ`. -/
public def synthEq (pre f : Expr) : MetaM (Expr × Expr) := build pre f true

end NumLeanADTests.Spike.FunVars
