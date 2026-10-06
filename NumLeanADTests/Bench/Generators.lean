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

def Ops.make : MetaM Ops := do
  let r := realTy
  return { mul := ← mkAppOptM ``HMul.hMul #[r, r, r, none]
           add := ← mkAppOptM ``HAdd.hAdd #[r, r, r, none] }

/-- Alternating operator: `*` for odd `i`, `+` for even `i`. -/
def Ops.alt (o : Ops) (i : Nat) (a b : Expr) : Expr :=
  if i % 2 == 1 then mkApp2 o.mul a b else mkApp2 o.add a b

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

partial def balanced (o : Ops) (lo n : Nat) : Expr × Expr :=
  if n ≤ 1 then (leaf o lo, realTy)
  else
    let l := (n + 1) / 2
    let (a, α) := balanced o lo l
    let (b, β) := balanced o (lo + l) (n - l)
    (prodMk α β a b, prodTy α β)

/-- The same leaves as `leftProduct` in a balanced `Prod.mk` tree (split `⌈n/2⌉ / ⌊n/2⌋`). -/
def balancedProduct (n : Nat) : MetaM Expr := do
  let o ← Ops.make
  return lamX realTy (balanced o 0 n).1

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

/-- The seven input families, in the order of the plan. -/
def families : Array Family := #[
  ⟨"let chain", letChain⟩,
  ⟨"left product", leftProduct⟩,
  ⟨"balanced product", balancedProduct⟩,
  ⟨"diamond", diamond⟩,
  ⟨"repeated squaring", repeatedSquaring⟩,
  ⟨"wide projections", wideProjections⟩,
  ⟨"composition chain", compChain⟩]

end NumLeanADTests.Bench
