/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean

/-!
# Benchmark input generators

Each generator builds, at the meta level, the closed input `Expr` of a function over `ℝ` for size
`n ≥ 2`. Terms are assembled directly with loose bound variables (no elaborator, no local context),
so the work is linear in the size of the produced term. Operator heads are instantiated once per
call with `mkAppOptM`; the instance arguments are then shared by all uses.
-/

@[expose] public section

namespace NumLeanADTests.Bench

open Lean Meta

/-- A benchmark family: a name and a generator for the input term of size `n`. -/
structure Family where
  name : String
  gen : Nat → MetaM Expr

def realTy : Expr := mkConst `Real

/-- `@HMul.hMul ℝ ℝ ℝ inst`, `@HAdd.hAdd ℝ ℝ ℝ inst`: the binary heads, applied with `mkApp2`. -/
structure Ops where
  mul : Expr
  add : Expr
  sin : Expr := mkConst `Real.sin
  cos : Expr := mkConst `Real.cos
  exp : Expr := mkConst `Real.exp
  /-- The numerals `(2 : ℝ)` and `(3 : ℝ)`, shared by all uses. -/
  two : Expr := default
  three : Expr := default

def Ops.make : MetaM Ops := do
  let r := realTy
  let num := fun (k : Nat) => mkAppOptM ``OfNat.ofNat #[r, mkRawNatLit k, none]
  return { mul := ← mkAppOptM ``HMul.hMul #[r, r, r, none]
           add := ← mkAppOptM ``HAdd.hAdd #[r, r, r, none]
           two := ← num 2, three := ← num 3 }

/-- Alternating operator: `*` for odd `i`, `+` for even `i`. -/
def Ops.alt (o : Ops) (i : Nat) (a b : Expr) : Expr :=
  if i % 2 == 1 then mkApp2 o.mul a b else mkApp2 o.add a b

/-- The numeral used with the operator of step `i`: `2` for `*`, `3` for `+`. -/
def Ops.numeral (o : Ops) (i : Nat) : Expr := if i % 2 == 1 then o.two else o.three

/-- Wrap `body` into `let y₁ := vals[0]; …; let yₙ := vals[n-1]; body`. -/
def wrapLets (vals : Array Expr) (body : Expr) : Expr := Id.run do
  let mut e := body
  for i in [0:vals.size] do
    let k := vals.size - 1 - i
    e := mkLet (Name.mkSimple s!"y{k+1}") realTy vals[k]! e
  return e

def lamX (ty body : Expr) : Expr := mkLambda `x .default ty body

/-- `fun x => let y₁ := x * x; let y₂ := y₁ + x; …; yₙ` with `yᵢ := yᵢ₋₁ ⊙ x`. -/
def letChain (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  -- the value of `yᵢ` lives under `x` and `i - 1` lets: `x = #(i-1)`, `yᵢ₋₁ = #0` (or `x` if `i = 1`)
  let vals := (Array.range n).map fun k =>
    let i := k + 1
    o.alt i (.bvar 0) (.bvar (i - 1))
  return lamX realTy (wrapLets vals (.bvar 0))

/-- `fun x => let y₁ := x * x; let yᵢ := yᵢ₋₁ ⊙ yᵢ₋₂; …; yₙ`, every binding used by the next two. -/
def diamond (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  -- at the value of `yᵢ` there are `i` binders; position `j` (`0` is `x`) is `#(i - 1 - j)`
  let vals := (Array.range n).map fun k =>
    let i := k + 1
    if i == 1 then mkApp2 o.mul (.bvar 0) (.bvar 0)
    else o.alt i (.bvar 0) (.bvar 1)
  return lamX realTy (wrapLets vals (.bvar 0))

/-- As `letChain`, but every third binding (`i % 3 == 0`) uses a numeral instead of `x`. -/
def letChainConst (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  let vals := (Array.range n).map fun k =>
    let i := k + 1
    o.alt i (.bvar 0) (if i % 3 == 0 then o.numeral i else .bvar (i - 1))
  return lamX realTy (wrapLets vals (.bvar 0))

/-- As `diamond`, but every third binding uses a numeral instead of `yᵢ₋₂`. -/
def diamondConst (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  let vals := (Array.range n).map fun k =>
    let i := k + 1
    if i == 1 then mkApp2 o.mul (.bvar 0) (.bvar 0)
    else o.alt i (.bvar 0) (if i % 3 == 0 then o.numeral i else .bvar 1)
  return lamX realTy (wrapLets vals (.bvar 0))

/-- As `repeatedSquaring`, but every third binding is `yᵢ₋₁ * 2` (`y₂ * 2` etc.). -/
def repeatedSquaringConst (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  let vals := (Array.range n).map fun k =>
    if (k + 1) % 3 == 0 then mkApp2 o.mul (.bvar 0) o.two else mkApp2 o.mul (.bvar 0) (.bvar 0)
  return lamX realTy (wrapLets vals (.bvar 0))

/-- `fun x => let y₁ := x * 0; let y₂ := y₁ * x; …; yₙ := yₙ₋₁ * x; yₙ`: everything is zero. -/
def zeroChain (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  let zero ← mkAppOptM ``OfNat.ofNat #[realTy, mkRawNatLit 0, none]
  let vals := (Array.range n).map fun k =>
    if k == 0 then mkApp2 o.mul (.bvar 0) zero else mkApp2 o.mul (.bvar 0) (.bvar k)
  return lamX realTy (wrapLets vals (.bvar 0))

/-- `fun x => let y₁ := x * x; let yᵢ₊₁ := yᵢ * yᵢ; …; yₙ`. -/
def repeatedSquaring (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  let vals := (Array.range n).map fun _ => mkApp2 o.mul (.bvar 0) (.bvar 0)
  return lamX realTy (wrapLets vals (.bvar 0))

/-- `fun x => u₁ (u₂ (… (uₙ x)))` with `u` cycling through `sin`, `cos`, `exp`. -/
def compChain (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  let us := #[o.sin, o.cos, o.exp]
  let mut e : Expr := .bvar 0
  for i in [0:n] do
    e := mkApp us[(n - 1 - i) % 3]! e
  return lamX realTy e

/-- Leaf `k` (0-based, cycling) of the product families, under the binder `x = #0`. -/
def leaf (o : Ops) (k : Nat) : Expr :=
  let x : Expr := .bvar 0
  match k % 5 with
  | 0 => mkApp2 o.mul x x
  | 1 => mkApp o.sin x
  | 2 => mkApp2 o.add x x
  | 3 => mkApp o.cos x
  | _ => mkApp o.exp x

/-- The leaf cycle of `leaf` extended with `x * 2` and `x + 3`. -/
def leafConst (o : Ops) (k : Nat) : Expr :=
  match k % 7 with
  | 5 => mkApp2 o.mul (.bvar 0) o.two
  | 6 => mkApp2 o.add (.bvar 0) o.three
  | _ => leaf o k

def prodTy (α β : Expr) : Expr := mkApp2 (mkConst `Prod [0, 0]) α β
def prodMk (α β a b : Expr) : Expr := mkApp4 (mkConst `Prod.mk [0, 0]) α β a b

/-- `fun x => ((((e₁, e₂), e₃), …), eₙ)`. -/
def leftProduct (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  let mut e := leaf o 0
  let mut ty := realTy
  for k in [1:n] do
    e := prodMk ty realTy e (leaf o k)
    ty := prodTy ty realTy
  return lamX realTy e

partial def balanced (o : Ops) (lo n : Nat) (lf : Ops → Nat → Expr := leaf) : Expr × Expr :=
  if n ≤ 1 then (lf o lo, realTy)
  else
    let l := (n + 1) / 2
    let (a, α) := balanced o lo l lf
    let (b, β) := balanced o (lo + l) (n - l) lf
    (prodMk α β a b, prodTy α β)

/-- The same leaves as `leftProduct` in a balanced `Prod.mk` tree (split `⌈n/2⌉ / ⌊n/2⌋`). -/
def balancedProduct (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  return lamX realTy (balanced o 0 n).1

/-- `balancedProduct` with the leaves of `leafConst`. -/
def balancedProductConst (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  return lamX realTy (balanced o 0 n leafConst).1

/-- `fun x : ℝ × ℝ × … × ℝ => let s₁ := π₁ x; let sᵢ := sᵢ₋₁ + πᵢ x; …; sₙ` (`n` components,
right-nested). The tree size is quadratic in `n` since `πᵢ x` is a chain of `i` projections. -/
def wideProjections (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  let r := realTy
  -- `tys[k]` is the type of the `k`-th tail (`tys[n-1] = ℝ`)
  let mut tys : Array Expr := Array.replicate n r
  for i in [0:n-1] do
    let k := n - 2 - i
    tys := tys.set! k (prodTy r tys[k+1]!)
  let vals := (Array.range n).map fun k => Id.run do
    let i := k + 1
    -- component `i` of `x = #(i-1)`
    let mut p : Expr := .bvar (i - 1)
    for j in [0:k] do
      p := mkApp3 (mkConst `Prod.snd [0, 0]) r tys[j+1]! p
    let c := if i < n then mkApp3 (mkConst `Prod.fst [0, 0]) r tys[k+1]! p else p
    return if i == 1 then c else mkApp2 o.add (.bvar 0) c
  return lamX tys[0]! (wrapLets vals (.bvar 0))

/-- `fun x : ℝ => ∑ i : Fin 4, vₙ` with the let-free chain `v₁ := x * c_i`, `vₖ₊₁ := vₖ ⊙ₖ x`
(`Ops.alt`) and `c_i := ((i : ℕ) : ℝ)`, built once as `Nat.cast (Fin.val i)`. Under the sum's lambda
`i = #0` and `x = #1`. The chain has `n` binary operations. -/
def sumChain (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  let r := realTy
  let fin4 := mkApp (mkConst `Fin) (mkNatLit 4)
  let natCast ← mkAppOptM `Nat.cast #[r, none]
  let finVal ← mkAppOptM `Fin.val #[some (mkNatLit 4)]
  let univ ← mkAppOptM `Finset.univ #[fin4, none]
  let sum ← mkAppOptM `Finset.sum #[fin4, r, none, univ]
  let x : Expr := .bvar 1
  let c := mkApp natCast (mkApp finVal (.bvar 0))
  let mut v := mkApp2 o.mul x c
  for k in [1:n] do
    v := o.alt k v x
  return lamX r (mkApp sum (mkLambda `i .default fin4 v))

/-- The thirteen input families: the seven of the plan, those with constants mixed in, then `sum chain`. -/
def families : Array Family := #[
  ⟨"let chain", letChain⟩,
  ⟨"left product", leftProduct⟩,
  ⟨"balanced product", balancedProduct⟩,
  ⟨"diamond", diamond⟩,
  ⟨"repeated squaring", repeatedSquaring⟩,
  ⟨"wide projections", wideProjections⟩,
  ⟨"composition chain", compChain⟩,
  ⟨"let chain const", letChainConst⟩,
  ⟨"diamond const", diamondConst⟩,
  ⟨"repeated squaring const", repeatedSquaringConst⟩,
  ⟨"balanced product const", balancedProductConst⟩,
  ⟨"zero chain", zeroChain⟩,
  ⟨"sum chain", sumChain⟩]

/-- GradBench's `llsq` with `m` coefficients: `fun x : ℝ × (ℝ × … × ℝ) => ∑ i : Fin 1024, 1 / 2 * (d * d)`
with `d := Real.sign t - (x₀ + x₁ * t + x₂ * t ^ 2 + … + xₘ₋₁ * t ^ (m - 1))` (left-nested `+`),
`t := -1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1)` and `xⱼ` the projection chain `x.2.….1` of
`wideProjections`. The 1024 data points are a literal; `t`, `Real.sign t` and the powers are closed
in `x`, so constants to the engine. No `let`: reverse mode takes none under the sum's binder, so `t`
is one shared `Expr` written at every occurrence and `d` is repeated syntactically (there is no `^`
rule either). Under the sum's lambda `i = #0` and `x = #1`. -/
def llsq (m : Nat) : MetaM Expr := do
  let o ← Ops.make
  let r := realTy
  let points := 1024
  let finN := mkApp (mkConst `Fin) (mkNatLit points)
  let natCast ← mkAppOptM `Nat.cast #[r, none]
  let finVal ← mkAppOptM `Fin.val #[some (mkNatLit points)]
  let univ ← mkAppOptM `Finset.univ #[finN, none]
  let sum ← mkAppOptM `Finset.sum #[finN, r, none, univ]
  let num := fun (k : Nat) => mkAppOptM ``OfNat.ofNat #[r, mkRawNatLit k, none]
  let one ← num 1
  let neg ← mkAppOptM ``Neg.neg #[r, none]
  let sub ← mkAppOptM ``HSub.hSub #[r, r, r, none]
  let div ← mkAppOptM ``HDiv.hDiv #[r, r, r, none]
  -- `t ^ j` with `j : ℕ`, the instance the elaborator picks for a literal exponent
  let pow ← mkAppOptM ``HPow.hPow #[r, mkConst ``Nat, r, none]
  -- `tys[k]` is the type of the `k`-th tail of `x` (`tys[m-1] = ℝ`), as in `wideProjections`
  let mut tys : Array Expr := Array.replicate m r
  for i in [0:m-1] do
    let k := m - 2 - i
    tys := tys.set! k (prodTy r tys[k+1]!)
  -- coefficient `j` (0-based) of `x = #1`: `j` times `.2`, then `.1` unless it is the last
  let proj := fun (j : Nat) => Id.run do
    let mut p : Expr := .bvar 1
    for l in [0:j] do
      p := mkApp3 (mkConst `Prod.snd [0, 0]) r tys[l+1]! p
    return if j + 1 < m then mkApp3 (mkConst `Prod.fst [0, 0]) r tys[j+1]! p else p
  let c := mkApp natCast (mkApp finVal (.bvar 0))
  let t := mkApp2 o.add (mkApp neg one)
    (mkApp2 div (mkApp2 o.mul o.two c) (mkApp2 sub (← num points) one))
  let mut poly := proj 0
  for j in [1:m] do
    let tj := if j == 1 then t else mkApp2 pow t (mkNatLit j)
    poly := mkApp2 o.add poly (mkApp2 o.mul (proj j) tj)
  let d := mkApp2 sub (mkApp (mkConst `Real.sign) t) poly
  let half := mkApp2 div one o.two
  let summand := mkApp2 o.mul half (mkApp2 o.mul d d)
  return lamX tys[0]! (mkApp sum (mkLambda `i .default finN summand))

/-- The example families: whole objectives rather than scaling shapes. They are not in `families`;
the harness runs one only when `BENCH_FAMILIES` names it. -/
def exampleFamilies : Array Family := #[⟨"llsq", llsq⟩]

end NumLeanADTests.Bench
