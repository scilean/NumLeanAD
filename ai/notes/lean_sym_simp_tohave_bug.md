# Lean bug report (draft): `Sym.simp` on `have`-telescopes

Found 2026-10-08 while building the final-pass spike of the Phase 3 plan
(`Tests/NumLeanADTests/Spike/FinalPass.lean`). Lean 4.34.1 (`leanprover/lean4:v4.34.1`); the code in question is
unchanged on the `master` checkout in `~/Documents/lean4` at the time of writing. Not yet filed.

Two independent problems, both in `Lean.Meta.Sym`; the first gives a wrong term and a proof the kernel
rejects, the second silently disables `Sym.simp`'s `have` handling.

## 1. `Sym.Simp.toHave` reverses the dependencies of a `have` value that depends on two or more earlier `have`s

`src/Lean/Meta/Sym/Simp/Have.lean`, in `toHave`:

```lean
let varPos := varDeps[i]
let ys := varPos.map fun i => xs[i]!
...
let val ← share <| args[i].betaRev ys
```

`Expr.betaRev f revArgs` takes the arguments in **reverse** order (`betaRev (fun x y => t x y) #[d, c, b, a]`
is `t a b c d`), but `ys` is in telescope order (`toBetaApp` builds the lambda `fun ys => v` with the
dependencies sorted by position). For a value with one dependency nothing happens; with two or more the
arguments are permuted, so `y1 - y2` comes back as `y2 - y1`. The proof is built by `mkExpectedPropHint
(Eq.refl e₃) (e₃ = e₄)` where `e₄` is the wrong term, so the kernel rejects it.

Fix: `args[i].betaRev ys.reverse`.

### Reproducer

```lean
import Lean
open Lean Meta Sym

def nat := mkConst ``Nat
def sub (x y : Expr) : Expr :=
  mkAppN (mkConst ``HSub.hSub [0,0,0]) #[nat, nat, nat, mkAppN (mkConst ``instHSub [0]) #[nat, mkConst ``instSubNat], x, y]
def add (x y : Expr) : Expr :=
  mkAppN (mkConst ``HAdd.hAdd [0,0,0]) #[nat, nat, nat, mkAppN (mkConst ``instHAdd [0]) #[nat, mkConst ``instAddNat], x, y]

-- fun a b => have y1 := a + 1; have y2 := b + 2; have y3 := y1 - y2; (y3, y1)
def tele : MetaM Expr :=
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b =>
    withLetDecl (nondep := true) `y1 nat (add a (mkNatLit 1)) fun y1 =>
    withLetDecl (nondep := true) `y2 nat (add b (mkNatLit 2)) fun y2 =>
    withLetDecl (nondep := true) `y3 nat (sub y1 y2) fun y3 => do
      let body ← mkAppM ``Prod.mk #[y3, y1]
      mkLambdaFVars #[a, b] (← mkLetFVars (generalizeNondepLet := false) #[y1, y2, y3] body)

def go : MetaM Unit := do
  let e ← tele
  Sym.SymM.run do
    let e ← Sym.shareCommon e
    lambdaTelescope e fun xs body => do
      -- any rewrite will do: `2` ↦ `20` with a (sorry) proof
      let post : Sym.Simp.Simproc := fun e =>
        match e.nat? with
        | some 2 => return .step (mkNatLit 20) (← mkSorry (← mkEq e (mkNatLit 20)) false)
        | _ => return .rfl
      match ← Sym.simp body { post } with
      | .rfl .. => logInfo "rfl"
      | .step e' h .. =>
        logInfo m!"{e'}"
        let t ← Meta.inferType h
        addDecl (.thmDecl { name := `foo, levelParams := [], type := ← mkForallFVars xs t,
                            value := ← mkLambdaFVars xs h })
#eval go
```

Output:

```
have y1 := a + 1;
have y2 := b + 20;
have y3 := y2 - y1;        -- should be y1 - y2
(y3, y1)
error: (kernel) application type mismatch
  id (Eq.refl ((fun y1 y2 y3 => (y3 y1 y2, y1)) (a + 1) (b + 20) fun y1 y2 => y1 - y2))
argument has type … = (fun y1 y2 y3 => …) …
but function has type … = have y1 := a + 1; have y2 := b + 20; have y3 := y2 - y1; (y3, y1)
```

With every value depending on at most one earlier `have` (the shape of the tests that probably exist) the
result is correct, which is why a smaller probe works.

## 2. The sharing table identifies a `let` with a `have` of the same structure

`src/Lean/Meta/Sym/AlphaShareCommon.lean`, the alpha-equality of `letE` (line 40):

```lean
| .letE _ _ v₁ b₁ _ =>
  let .letE _ _ v₂ b₂ _ := e₂ | false
  ...
```

ignores the `nondep` flag (and the hash, line 28, does as well). `Sym.shareCommon` / `share` / `mkLetS` /
`mkHaveS` therefore return whichever flavour was registered first in the current `SymM` state. Consequence:
`Sym.simp` only simplifies `nondep` lets (`simpLet'`: "We don't do anything if it is a dependent `let`"),
so after `shareCommon` of a term that contains a `let` telescope, the `have` version of the same telescope
(built with `Expr.replace`, `mkLetFVars`, …) is shared **back to the `let`** and `Sym.simp` returns `.rfl`
without error. Nothing says why.

Reproducer: in one `SymM.run`, `shareCommon` a term with `let y := e; b`, then `shareCommon` the same term with
`have y := e; b`: the second result is pointer-equal to the first and `letNondep!` is `false`.

```lean
import Lean
open Lean Meta Sym

def go : MetaM Unit := do
  let nat := mkConst ``Nat
  let l := Expr.letE `y nat (mkNatLit 1) (.bvar 0) false
  let h := Expr.letE `y nat (mkNatLit 1) (.bvar 0) true
  Sym.SymM.run do
    let l' ← Sym.shareCommon l
    let h' ← Sym.shareCommon h
    logInfo m!"{l'.letNondep!} {h'.letNondep!}"   -- false false; expected false true
#eval go
```

Workaround used in the spike: one `SymM.run` per simplification round, so the table never holds both
flavours. Possible fixes upstream: include `nondep` in the hash and in the alpha-equality of `letE`, or
document that sharing normalizes the flag and make `simpLet'` (and `mkHaveS`) not depend on it.

## Where it bites us

`Tests/NumLeanADTests/Spike/FinalPass.lean` converts every `let` of the Phase 2 output into a `have`, runs
`Sym.simp` with the `data_synth_simp` set, normalizes again with `normalizeFun` (which hash-conses the
`let`s) and repeats. Problem 1 made the first round produce a term the kernel rejected on the benchmark
families (values such as `y₁ * 0 + 2 * y₂` depend on two bindings); the spike carries a copy of
`simpBetaApp`/`toHave`/`getUnivs`/`elimAuxApps` with the one-line fix (`simpHaveFixed`). Problem 2 made every round
after the first a no-op until each round got its own `SymM.run`.
