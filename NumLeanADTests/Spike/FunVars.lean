module

public import Lean
public import NumLeanADTests.Spike.Packing
import NumLeanAD

/-!
# Spike B: function variables, connected to the statement by kernel def-eq

Same input class as `Packing`. Nothing is packed, no rule mentions the rest of the program. The
output is `fun x dx => let p₁ := T₁; …; let pₙ := Tₙ; pₙ` with `Tᵢ` the output body of the
`*`/`+` rule at the pair variables of the operands. The proof is a telescope of O(1)-sized
declarations `I, I', hI, F₁, F₁', h₁, …` (`have` for the `h`, `let` for the functions) ending in
the last `h`, with `hᵢ := ⊙-rule (f := F_a) (g := F_b) h_a h_b`; the kernel unfolds the `F`s to
see `Fₙ ≡ f` and `Fₙ' ≡ f'`. Everything is built with explicit de Bruijn indices (declaration `d`
in the scope of declaration `j` is `#(j - 1 - d)`, plus the binders inside the value); the work per
binding is a constant number of small terms. Shape used: the `let`/`have` telescope above; the kernel
accepts it and is fast (spike table in the plan note), so the redex and inlined variants were not tried.
-/

namespace NumLeanADTests.Spike.FunVars

open Lean Meta Packing

/-- Replaces `fm x dx` and `gm x dx` (marker variables) by `pa`, `pb`, lifted over the lets. -/
partial def replaceOps (fm gm : FVarId) (pa pb : Expr) : Expr → Nat → Expr
  | e@(.app (.app (.fvar i) _) _), d =>
    if i == fm then pa.liftLooseBVars 0 d else if i == gm then pb.liftLooseBVars 0 d else e
  | .app f a, d => .app (replaceOps fm gm pa pb f d) (replaceOps fm gm pa pb a d)
  | .letE n t v b nd, d =>
    .letE n (replaceOps fm gm pa pb t d) (replaceOps fm gm pa pb v d)
      (replaceOps fm gm pa pb b (d + 1)) nd
  | e, _ => e

/-- `(f', proof)` with `proof : pre f'`; `pre` is the relation applied to all but the output. -/
public def synth (pre f : Expr) : MetaM (Expr × Expr) := do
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
  /- the proof: declaration `3k` is `Fₖ`, `3k+1` is `Fₖ'`, `3k+2` is `hₖ` (`k = 0` is `x`);
  `ref j d off` is declaration `d` seen from the value of declaration `j` under `off` binders -/
  let ref := fun (j d off : Nat) => Expr.bvar (j - 1 - d + off)
  let mut decls : Array (Name × Expr × Expr × Bool) :=
    #[(`I, fT, .lam `x R (.bvar 0) .default, false),
      (`I', f'T, .lam `x R (.lam `dx R (pairMk (.bvar 1) (.bvar 0)) .default) .default, false),
      (`hI, hasFwd (ref 2 0 0) (ref 2 1 0), (idR.app #[R, rc, R, nag, ns]).1, true)]
  -- the output: `p₁ … pₖ₋₁` in scope of `Tₖ`, after `x`, `dx`
  let fm : FVarId := ⟨`spikeFm⟩
  let gm : FVarId := ⟨`spikeGm⟩
  let mut ts : Array Expr := #[]
  for k in [0:n] do
    let i := k + 1
    let b := bs[k]!
    let (jF, jF', jh) := (3 * i, 3 * i + 1, 3 * i + 2)
    let (a, c) := (b.a, b.b)
    let mul := b.head.getAppFn.constName? == some ``HMul.hMul
    let (rule, args) := if mul then
        (mulR, fun (fa fb fa' fb' ha hb : Expr) => #[R, rc, R, nag, ns, fa, fb, fa', fb', ha, hb])
      else (addR, fun (fa fb fa' fb' ha hb : Expr) =>
        #[R, rc, R, nag, ns, R, nag, ns, fa, fb, fa', fb', ha, hb])
    let rargs := fun (j : Nat) => args (ref j (3 * a) 0) (ref j (3 * c) 0) (ref j (3 * a + 1) 0)
      (ref j (3 * c + 1) 0) (ref j (3 * a + 2) 0) (ref j (3 * c + 2) 0)
    decls := decls.push (`F, fT, .lam `x R (mkApp2 b.head
        (.app (ref jF (3 * a) 1) (.bvar 0)) (.app (ref jF (3 * c) 1) (.bvar 0))) .default, false)
    decls := decls.push (`F', f'T, (rule.app (rargs jF')).2, false)
    decls := decls.push (`h, hasFwd (ref jh jF 0) (ref jh jF' 0), (rule.app (rargs jh)).1, true)
    -- `Tₖ` at depth `i + 1`: `x = #(i)`, `dx = #(i - 1)`, `pⱼ = #(i - 1 - j)`
    let opRef := fun (pos : Nat) =>
      if pos == 0 then pairMk (.bvar i) (.bvar (i - 1)) else Expr.bvar (i - 1 - pos)
    let out := (rule.app (args R R (.fvar fm) (.fvar gm) R R)).2
    let body := out.bindingBody!.bindingBody!.instantiate #[.bvar (i - 1), .bvar i]
    ts := ts.push (replaceOps fm gm (opRef a) (opRef c) body 0)
  let N := decls.size
  let proof := (decls.foldr (init := ref N (3 * p + 2) 0) fun (nm, ty, v, nd) e => .letE nm ty v e nd)
  let outRef := if p == 0 then pairMk (.bvar (n + 1)) (.bvar n) else Expr.bvar (n - p)
  let outBody := ts.foldr (init := outRef) fun t e => .letE `p pairT t e false
  return (.lam `x R (.lam `dx R outBody .default) .default, proof)

end NumLeanADTests.Spike.FunVars
