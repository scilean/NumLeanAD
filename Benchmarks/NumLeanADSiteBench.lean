/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanAD
import NumLean
import NumLeanADKernel.Site.Lift

/-!
# Reverse mode of kernel sites: the launches against the specification, compiled, at `Float64`

`lake build sitebench && taskset -c <core> .lake/build/bin/sitebench [--reps N] [--n N]`.

Every function is written twice with the same body. The first is differentiated with the kernel sites as
launches of the derivatives of their kernels (`NumLeanADKernel/Site/Lift.lean`), the second with
`autodiff.kernelSites false`, as the specification `Tensor.ofFn` of the site (a loop on the host):

* `gray`: a function of the three channels of every pixel of an image `n × n × 3` (the rows of the items of a
  launch with two axes: the reverse sweep and one gather);
* `weighted`: a row of a matrix `n² × 2` and a vector at the index of the item;
* `smooth`: a map over `n²` entries (the derivative program of the kernel of the tree);
* `pdist`: the squared distances of all pairs of `n` points and `n` centres of the plane, differentiated in the
  centres (a read along the second axis: the reverse sweep, and a launch over the entries of the centres that
  sums over the points);
* `stages`: three sites in sequence over `n²` entries, each reading the result of the one before through a `let`;
  the first does not depend on the variable and stays the launch of its site in both columns. With `tanh` and a
  division by a literal;
* `logistic`: `1 / (1 + exp (-x))` over `n²` entries, a division by a value that is differentiated: the launch
  through access patterns, whose rules take the condition of the division as a premise;
* `rownorm`: the squared norm of every row of a matrix `n² × 3`, with the row gathered into a small tensor (the
  staged indices are literals of the site, `Site/Literals.lean`);
* `lum`: a weighted sum of the channels of every pixel of an image `n × n × 3`, written as a fold over the
  channels (a loop with literal bounds, unrolled by `Site/Unroll.lean`);
* `heat`: a step of the heat equation over `n²` entries with zero outside, each neighbour under the guard that
  says it exists (the guard is written at the read, `Site/FoldInt.lean`; `ReadKind.shift`).

Each row has the value and the pullback of one cotangent: one warm-up (the launches of the derivative kernels are
compiled at their first call), then `reps` runs (default 20); the median and the minimum wall time in µs, the
ratio of the medians, specification over launches, and `check`, the maximal entry distance of the two gradients.
Pin it with `taskset`, on a quiet machine.
-/

open NumLean NumLeanAD

namespace NumLeanADSiteBench

section Programs

variable {R Rs : Type} [RealModelOps R Rs]

set_default_scalar R

def gray {n m : Nat} (x : R^[n, m, 3]) : R^[n, m] :=
  Tensor.ofFnK fun ij => x[ij.1, ij.2, 0] + 2 * x[ij.1, ij.2, 1] * x[ij.1, ij.2, 2]

def graySpec {n m : Nat} (x : R^[n, m, 3]) : R^[n, m] :=
  Tensor.ofFnK fun ij => x[ij.1, ij.2, 0] + 2 * x[ij.1, ij.2, 1] * x[ij.1, ij.2, 2]

def weighted {n : Nat} (y : R^[n]) (x : R^[n, 2]) : R^[n] :=
  Tensor.ofFnK fun i => y[i] * (x[i, 0] * x[i, 0] + x[i, 1])

def weightedSpec {n : Nat} (y : R^[n]) (x : R^[n, 2]) : R^[n] :=
  Tensor.ofFnK fun i => y[i] * (x[i, 0] * x[i, 0] + x[i, 1])

def smooth {n : Nat} (x : R^[n]) : R^[n] :=
  x.map fun v => v * v + 2 * ROps.sin v

def smoothSpec {n : Nat} (x : R^[n]) : R^[n] :=
  x.map fun v => v * v + 2 * ROps.sin v

def pdist {n m : Nat} (P : R^[n, 2]) (C : R^[m, 2]) : R^[n, m] :=
  Tensor.ofFnK fun ij =>
    (P[ij.1, 0] - C[ij.2, 0]) * (P[ij.1, 0] - C[ij.2, 0]) + (P[ij.1, 1] - C[ij.2, 1]) * (P[ij.1, 1] - C[ij.2, 1])

def pdistSpec {n m : Nat} (P : R^[n, 2]) (C : R^[m, 2]) : R^[n, m] :=
  Tensor.ofFnK fun ij =>
    (P[ij.1, 0] - C[ij.2, 0]) * (P[ij.1, 0] - C[ij.2, 0]) + (P[ij.1, 1] - C[ij.2, 1]) * (P[ij.1, 1] - C[ij.2, 1])

def stages {n : Nat} (y x : R^[n]) : R^[n] :=
  let s : R^[n] := Tensor.ofFnK fun i => y[i] * y[i]
  let t : R^[n] := Tensor.ofFnK fun i => x[i] * s[i] + ROps.tanh x[i]
  Tensor.ofFnK fun i => t[i] * t[i] / 2 + x[i]

def stagesSpec {n : Nat} (y x : R^[n]) : R^[n] :=
  let s : R^[n] := Tensor.ofFnK fun i => y[i] * y[i]
  let t : R^[n] := Tensor.ofFnK fun i => x[i] * s[i] + ROps.tanh x[i]
  Tensor.ofFnK fun i => t[i] * t[i] / 2 + x[i]

def logistic {n : Nat} (x : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i => 1 / (1 + ROps.exp (-x[i]))

def logisticSpec {n : Nat} (x : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i => 1 / (1 + ROps.exp (-x[i]))

def rownorm {n : Nat} (x : R^[n, 3]) : R^[n] :=
  Tensor.ofFnK fun i =>
    let v : SmallTensor R h(3) := ⊞ (k : Fin 3) => x[i, k]
    v.dot v

def rownormSpec {n : Nat} (x : R^[n, 3]) : R^[n] :=
  Tensor.ofFnK fun i =>
    let v : SmallTensor R h(3) := ⊞ (k : Fin 3) => x[i, k]
    v.dot v

def lum {n m : Nat} (w : R^[3]) (img : R^[n, m, 3]) : R^[n, m] :=
  Tensor.ofFnK fun ij => Fin.foldl 3 (fun s (k : Fin 3) => s + w[k] * img[ij.1, ij.2, k]) 0

def lumSpec {n m : Nat} (w : R^[3]) (img : R^[n, m, 3]) : R^[n, m] :=
  Tensor.ofFnK fun ij => Fin.foldl 3 (fun s (k : Fin 3) => s + w[k] * img[ij.1, ij.2, k]) 0

def heat {n : Nat} (x : R^[n]) (k : R) : R^[n] :=
  Tensor.ofFnK fun i =>
    let r := if h : i.val + 1 < n then x[(⟨i.val + 1, h⟩ : Fin n)] else 0
    let l := if h : 0 < i.val then x[(⟨i.val - 1, by omega⟩ : Fin n)] else 0
    x[i] + k * (r - 2 * x[i] + l)

def heatSpec {n : Nat} (x : R^[n]) (k : R) : R^[n] :=
  Tensor.ofFnK fun i =>
    let r := if h : i.val + 1 < n then x[(⟨i.val + 1, h⟩ : Fin n)] else 0
    let l := if h : 0 < i.val then x[(⟨i.val - 1, by omega⟩ : Fin n)] else 0
    x[i] + k * (r - 2 * x[i] + l)

autodiff gray in x (rules := rev)
autodiff weighted in x (rules := rev)
autodiff smooth in x (rules := rev)
autodiff pdist in C (rules := rev)
set_option autodiff.kernelSites.required true in
autodiff stages in x (rules := rev)
set_option autodiff.kernelSites.required true in
autodiff logistic in x (rules := rev)
set_option autodiff.kernelSites.required true in
autodiff rownorm in x (rules := rev)
set_option autodiff.kernelSites.required true in
autodiff lum in img (rules := rev)
set_option autodiff.kernelSites.required true in
autodiff heat in x (rules := rev)

set_option autodiff.kernelSites false

autodiff graySpec in x (rules := rev)
autodiff weightedSpec in x (rules := rev)
autodiff smoothSpec in x (rules := rev)
autodiff pdistSpec in C (rules := rev)
autodiff stagesSpec in x (rules := rev)
autodiff logisticSpec in x (rules := rev)
autodiff rownormSpec in x (rules := rev)
autodiff lumSpec in img (rules := rev)
autodiff heatSpec in x (rules := rev)

end Programs

/-- The timed application behind an opaque `IO` boundary. -/
@[noinline] def call {α : Type} (p : Unit → α) : IO α := pure (p ())

/-- The median of the samples (upper median for an even count). -/
def median (xs : Array Nat) : Nat :=
  let s := xs.qsort (· < ·)
  if s.isEmpty then 0 else s[s.size / 2]!

/-- Nanoseconds as `µs` with two decimals. -/
def micros (ns : Nat) : String :=
  let c := (ns + 5) / 10
  s!"{c / 100}.{(c % 100) / 10}{c % 10}"

/-- A nonnegative float with two decimals. -/
def fixed2 (x : Float) : String :=
  let c := (x * 100 + 0.5).floor.toUInt64.toNat
  s!"{c / 100}.{(c % 100) / 10}{c % 10}"

/-- One warm-up and `reps` timed runs of `p`; the samples in ns and the last result. -/
def timeIt {α : Type} (reps : Nat) (p : Unit → α) : IO (Array Nat × α) := do
  let mut r ← call p
  let mut times : Array Nat := #[]
  for _ in [0:reps] do
    let t0 ← IO.monoNanosNow
    r ← call p
    let t1 ← IO.monoNanosNow
    times := times.push (t1 - t0)
  return (times, r)

/-- `median | min` of the samples. -/
def cell (times : Array Nat) : String :=
  s!"{micros (median times)} | {micros (times.foldl min (times[0]?.getD 0))}"

/-- `max |aᵢ − bᵢ|` over the entries. -/
def maxAbsDiff {I : Type} {nI : Nat} [IndexType I nI] (a b : Tensor Float64 I) : Float := Id.run do
  let mut m : Float := 0
  for k in List.finRange nI do
    let i : I := IndexType.fromFin k
    let d := Float.abs (a[i] - b[i])
    if d > m then m := d
  return m

/-- Deterministic data in `(-1, 1)`. -/
def data (seed : Nat) (I : Type) {nI : Nat} [IndexType I nI] : Tensor Float64 I :=
  Tensor.ofFn fun i => (Float.ofNat ((((IndexType.toFin i).val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.0005

/-- The value and the pullback of the cotangent `w`: both are computed, as a gradient step uses them. -/
@[inline] def both {V G W : Type} (r : V × (W → G)) (w : W) : V × G := (r.1, r.2 w)

/-- One row: the launches, the specification, the ratio of the medians and the check (of the value and of the
gradient). -/
def row {V I : Type} {nV nI : Nat} [IndexType V nV] [IndexType I nI] (name : String) (reps : Nat)
    (launches spec : Unit → Tensor Float64 V × Tensor Float64 I) : IO Unit := do
  let (tk, rk) ← timeIt reps launches
  let (ts, rs) ← timeIt reps spec
  IO.println s!"| {name} | {cell tk} | {cell ts} | {fixed2 ((median ts).toFloat / (median tk).toFloat)} | \
    {max (maxAbsDiff rk.1 rs.1) (maxAbsDiff rk.2 rs.2)} |"

/-- The value of the option `--name N`. -/
def natArg (args : List String) (name : String) (default : Nat) : Nat :=
  match args.dropWhile (· != name) with
  | _ :: v :: _ => v.toNat?.getD default
  | _ => default

def main (args : List String) : IO Unit := do
  let reps := natArg args "--reps" 20
  let n := natArg args "--n" 512
  IO.println s!"n = {n}, reps = {reps}; µs, median | min"
  IO.println "| site | launches | specification | spec / launches | check |"
  IO.println "|---|---|---|---|---|"
  let img := data 3 (Fin n × Fin n × Fin 3)
  let wImg := data 5 (Fin n × Fin n)
  row "gray" reps (fun _ => both (gray.revDeriv img) wImg) (fun _ => both (graySpec.revDeriv img) wImg)
  let y := data 7 (Fin (n * n))
  let x := data 11 (Fin (n * n) × Fin 2)
  let w := data 13 (Fin (n * n))
  row "weighted" reps (fun _ => both (weighted.revDeriv y x) w) (fun _ => both (weightedSpec.revDeriv y x) w)
  row "smooth" reps (fun _ => both (smooth.revDeriv y) w) (fun _ => both (smoothSpec.revDeriv y) w)
  let pts := data 17 (Fin n × Fin 2)
  let ctr := data 19 (Fin n × Fin 2)
  row "pdist" reps (fun _ => both (pdist.revDeriv pts ctr) wImg) (fun _ => both (pdistSpec.revDeriv pts ctr) wImg)
  let x₁ := data 23 (Fin (n * n))
  row "stages" reps (fun _ => both (stages.revDeriv y x₁) w) (fun _ => both (stagesSpec.revDeriv y x₁) w)
  row "logistic" reps (fun _ => both (logistic.revDeriv x₁) w) (fun _ => both (logisticSpec.revDeriv x₁) w)
  let x₃ := data 29 (Fin (n * n) × Fin 3)
  row "rownorm" reps (fun _ => both (rownorm.revDeriv x₃) w) (fun _ => both (rownormSpec.revDeriv x₃) w)
  let wc : Float64^[3] := ⊞[0.299, 0.587, 0.114]
  row "lum" reps (fun _ => both (lum.revDeriv wc img) wImg) (fun _ => both (lumSpec.revDeriv wc img) wImg)
  row "heat" reps (fun _ => both (heat.revDeriv x₁ 0.25) w) (fun _ => both (heatSpec.revDeriv x₁ 0.25) w)

end NumLeanADSiteBench

def main (args : List String) : IO Unit := NumLeanADSiteBench.main args
