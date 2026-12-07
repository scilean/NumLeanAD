/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
# Per-element cost of `Tensor` on `Float64` against raw `FloatArray` loops

`lake build microbench && taskset -c <core> .lake/build/bin/microbench [--reps N]`.

Each case runs once as a warm-up and then `reps` times (default 20); the table has the median and
minimum wall time in µs and the median time per element in ns. The patterns are the ones GradBench's
primals use (`Benchmarks/NumLeanADGradBench/*`): `Tensor.ofFn` over a product index `Fin n × Fin m` and over a
flat `Fin (n * m)`, `getElem` sums through `Fin.foldl` with a pair and with a flat index, and the
`kmeans` distance `(ofFn fun l => P[i, l] - C[j, l]).dot δ` against the fused triple loop. Every
tensor case has two raw `FloatArray` loops computing the same numbers in the same order: the
idiomatic `for k in [0:n]` loop (cases 3, 6, 7c) and a loop with `USize` counters and guarded
`uget` reads (3u, 6u, 7cu), the C-like lower bound. The `check` column is the sum of each result
and `ok` when it equals the `for` loop's sum bit for bit (the `dot` kernel of case 7a may round
differently, so that row reports `≈` with the relative difference).

The question behind the table: in `Tensor.ofFn` over `Fin n × Fin m` the index decode
(`IndexType.instProd`: `fromFin k = (fromFin k.divNat, fromFin k.modNat)`) and the read
(`toFin (i, j) = j + m * i`) run in `Nat`; the generated C of the specialized `Buffer.ofUFn_loop`
in `.lake/build/ir/NumLeanADMicroBench.c` shows which `lean_nat_*` calls the inner loop makes.

Imports `NumLean` only (not Mathlib), so the executable compiles in seconds.
-/

open NumLean

namespace NumLeanADMicroBench

/-! ### Timing -/

/-- The timed application, behind an opaque `IO` boundary so that the compiler neither drops nor
shares the pure `p ()` between iterations (the pattern of `NumLeanADGradBench.call`). -/
@[noinline] def call {α : Type} (p : Unit → α) : IO α := pure (p ())

/-- The median of the samples (upper median for an even count). -/
def median (xs : Array Nat) : Nat :=
  let s := xs.qsort (· < ·)
  if s.isEmpty then 0 else s[s.size / 2]!

/-- Nanoseconds as `µs` with one decimal. -/
def micros (ns : Nat) : String := s!"{ns / 1000}.{(ns % 1000) / 100}"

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

/-- One row of the table. -/
structure Row where
  /-- The case. -/
  name : String
  /-- The number of elements the case touches (the unit of the `ns/elem` column). -/
  elements : Nat
  /-- The timed samples in ns. -/
  times : Array Nat
  /-- The sum of the result, the check against the raw loop. -/
  check : Float
  /-- The raw loop's sum of the same numbers. -/
  reference : Float
  /-- Whether the check must be bit-exact (`ok`/`MISMATCH`) or is reported as approximate. -/
  exact : Bool := true

/-- The Markdown line of a row. -/
def Row.line (r : Row) : String :=
  let med := median r.times
  let mn := r.times.foldl min (r.times[0]?.getD 0)
  let perElem := med.toFloat / r.elements.toFloat
  let status :=
    if r.exact then (if r.check == r.reference then "ok" else "MISMATCH")
    else s!"≈ (rel {fixed2 ((r.check - r.reference).abs / r.reference.abs * 1e16)}e-16)"
  s!"| {r.name} | {r.elements} | {micros med} | {micros mn} | {fixed2 perElem} | \
    {r.check} {status} |"

/-! ### Inputs -/

/-- The value at flat position `k`: small, distinct, exactly representable. -/
@[inline] def entry (k : Nat) : Float := k.toFloat * 0.001

/-- `n × m` of `entry`, row-major, as a `Float64^[n, m]`. -/
def matrixOf (n m : Nat) : Float64^[n, m] :=
  Tensor.ofFn fun ij => entry (ij.1.val * m + ij.2.val)

/-- The same numbers as a flat `Float64^[n * m]`. -/
def flatOf (n m : Nat) : Float64^[n * m] :=
  Tensor.ofFn fun k => entry k.val

/-- The same numbers as a `FloatArray` of `n * m` entries. -/
def rawOf (n m : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity (n * m)
  for k in [0:n * m] do
    a := a.push (entry k)
  return a

/-! ### Cases 1–3: `ofFn` -/

/-- Case 1: `ofFn` over the product index, reading with a pair index. -/
def scaleProd {n m : Nat} (A : Float64^[n, m]) : Float64^[n, m] :=
  Tensor.ofFn fun ij : Fin n × Fin m => A[ij.1, ij.2] * 2

/-- Case 2: `ofFn` over the flat index `Fin (n * m)`. -/
def scaleFlat {n m : Nat} (A : Float64^[n * m]) : Float64^[n * m] :=
  Tensor.ofFn fun k : Fin (n * m) => A[k] * 2

/-- Case 3: the raw `FloatArray` loop, the C-like baseline. -/
def scaleRaw (a : FloatArray) : FloatArray := Id.run do
  let mut out := FloatArray.emptyWithCapacity a.size
  for h : k in [0:a.size] do
    out := out.push (a[k] * 2)
  return out

/-! ### Cases 4–6: `getElem` sums -/

/-- Case 4: the `Fin.foldl` sum with a pair index, rows outer. -/
def sumProd {n m : Nat} (A : Float64^[n, m]) : Float :=
  Fin.foldl n (fun acc i => Fin.foldl m (fun acc j => acc + A[i, j]) acc) 0

/-- Case 5: the `Fin.foldl` sum with a flat index. -/
def sumFlat {n m : Nat} (A : Float64^[n * m]) : Float :=
  Fin.foldl (n * m) (fun acc k => acc + A[k]) 0

/-- Case 6: the raw `FloatArray` sum loop. -/
def sumRaw (a : FloatArray) : Float := Id.run do
  let mut s : Float := 0
  for h : k in [0:a.size] do
    s := s + a[k]
  return s

/-! ### Case 7: the `kmeans` distance -/

/-- Case 7a: `Σ_i Σ_j ‖P_i − C_j‖²` with the `ofFn` temporary and `dot`, as `KMeans.sqDist`. -/
def distOfFnDot {n d k : Nat} (P : Float64^[n, d]) (C : Float64^[k, d]) : Float :=
  Fin.foldl n (fun acc i => Fin.foldl k (fun acc j =>
    let δ : Float64^[d] := Tensor.ofFn fun l => P[i, l] - C[j, l]
    acc + δ.dot δ) acc) 0

/-- Case 7b: the fused `Fin.foldl` triple loop through `getElem`, no temporary. -/
def distFused {n d k : Nat} (P : Float64^[n, d]) (C : Float64^[k, d]) : Float :=
  Fin.foldl n (fun acc i => Fin.foldl k (fun acc j =>
    acc + Fin.foldl d (fun s l => let t := P[i, l] - C[j, l]; s + t * t) 0) acc) 0

/-- Case 7c: the raw `FloatArray` triple loop over row-major `p` (`n × d`) and `c` (`k × d`). -/
def distRaw (n d k : Nat) (p c : FloatArray) : Float := Id.run do
  let mut acc : Float := 0
  for i in [0:n] do
    for j in [0:k] do
      let mut s : Float := 0
      for l in [0:d] do
        let t := p[i * d + l]! - c[j * d + l]!
        s := s + t * t
      acc := acc + s
  return acc

/-! ### Cases 3u, 6u, 7cu: the same loops with `USize` counters, the C-like lower bound

The `for k in [0:n]` loops above run their counters in `Nat` (`lean_nat_add`, `lean_nat_dec_lt`
on scalars) and `distRaw` allocates one `Std.Range` per inner loop and bounds-checks with `get!`;
these variants keep every index in `USize` and read with one guarded `uget`. -/

/-- `a[i]` for a `USize` index, `0` out of range: one branch, no `Nat` arithmetic. -/
@[inline] def ugetD (a : FloatArray) (i : USize) : Float :=
  if h : i < a.usize then
    a.uget i (by
      have := USize.lt_iff_toNat_lt.mp h
      have hle := Nat.mod_le a.size (2 ^ System.Platform.numBits)
      simp only [FloatArray.usize, USize.toNat_ofNat'] at this
      omega)
  else 0

/-- Case 3u: `out.push (a[i] * 2)` for `i ∈ [i, stop)`. -/
def scaleRawU.loop (a : FloatArray) (stop i : USize) (out : FloatArray) : FloatArray :=
  if _h : i < stop then loop a stop (i + 1) (out.push (ugetD a i * 2)) else out
termination_by stop.toNat - i.toNat
decreasing_by have := USize.toNat_add_one_of_lt _h; have := USize.lt_iff_toNat_lt.mp _h; omega

/-- Case 3u: the push loop with a `USize` counter. -/
def scaleRawU (a : FloatArray) : FloatArray :=
  scaleRawU.loop a a.usize 0 (FloatArray.emptyWithCapacity a.size)

/-- Case 6u: `acc + Σ_{l ∈ [i, stop)} a[l]`. -/
def sumRawU.loop (a : FloatArray) (stop i : USize) (acc : Float) : Float :=
  if _h : i < stop then loop a stop (i + 1) (acc + ugetD a i) else acc
termination_by stop.toNat - i.toNat
decreasing_by have := USize.toNat_add_one_of_lt _h; have := USize.lt_iff_toNat_lt.mp _h; omega

/-- Case 6u: the sum loop with a `USize` counter. -/
def sumRawU (a : FloatArray) : Float := sumRawU.loop a a.usize 0 0

/-- Case 7cu, innermost: `acc + Σ_{l ∈ [l, d)} (p[pi + l] − c[ci + l])²` over row offsets. -/
def distRawU.inner (p c : FloatArray) (d pi ci l : USize) (acc : Float) : Float :=
  if _h : l < d then
    let t := ugetD p (pi + l) - ugetD c (ci + l)
    inner p c d pi ci (l + 1) (acc + t * t)
  else acc
termination_by d.toNat - l.toNat
decreasing_by have := USize.toNat_add_one_of_lt _h; have := USize.lt_iff_toNat_lt.mp _h; omega

/-- Case 7cu, middle: the centroids `j ∈ [j, k)` against the point at row offset `pi`. -/
def distRawU.overC (p c : FloatArray) (d k pi j : USize) (acc : Float) : Float :=
  if _h : j < k then overC p c d k pi (j + 1) (acc + inner p c d pi (j * d) 0 0) else acc
termination_by k.toNat - j.toNat
decreasing_by have := USize.toNat_add_one_of_lt _h; have := USize.lt_iff_toNat_lt.mp _h; omega

/-- Case 7cu, outer: the points `i ∈ [i, n)`. -/
def distRawU.overP (p c : FloatArray) (n d k i : USize) (acc : Float) : Float :=
  if _h : i < n then overP p c n d k (i + 1) (overC p c d k (i * d) 0 acc) else acc
termination_by n.toNat - i.toNat
decreasing_by have := USize.toNat_add_one_of_lt _h; have := USize.lt_iff_toNat_lt.mp _h; omega

/-- Case 7cu: the triple loop with `USize` counters and offsets. -/
def distRawU (n d k : Nat) (p c : FloatArray) : Float :=
  distRawU.overP p c n.toUSize d.toUSize k.toUSize 0 0

/-! ### The driver -/

/-- The six rows of cases 1–6 at `n × m`. -/
def squareRows (reps n m : Nat) : IO (Array Row) := do
  let A := matrixOf n m
  let Af := flatOf n m
  let Ar := rawOf n m
  let elements := n * m
  let tag := s!"{n}×{m}"
  let (t3, r3) ← timeIt reps fun _ => scaleRaw Ar
  let ref3 := sumRaw r3
  let (t1, r1) ← timeIt reps fun _ => scaleProd A
  let (t2, r2) ← timeIt reps fun _ => scaleFlat Af
  let (t3u, r3u) ← timeIt reps fun _ => scaleRawU Ar
  let (t6, r6) ← timeIt reps fun _ => sumRaw Ar
  let (t4, r4) ← timeIt reps fun _ => sumProd A
  let (t5, r5) ← timeIt reps fun _ => sumFlat Af
  let (t6u, r6u) ← timeIt reps fun _ => sumRawU Ar
  return #[
    { name := s!"1 ofFn product `Fin n × Fin m` {tag}", elements, times := t1,
      check := sumProd r1, reference := ref3 },
    { name := s!"2 ofFn flat `Fin (n * m)` {tag}", elements, times := t2,
      check := sumFlat r2, reference := ref3 },
    { name := s!"3 raw FloatArray push loop, `for` {tag}", elements, times := t3,
      check := ref3, reference := ref3 },
    { name := s!"3u raw FloatArray push loop, USize {tag}", elements, times := t3u,
      check := sumRaw r3u, reference := ref3 },
    { name := s!"4 getElem sum, pair index {tag}", elements, times := t4,
      check := r4, reference := r6 },
    { name := s!"5 getElem sum, flat index {tag}", elements, times := t5,
      check := r5, reference := r6 },
    { name := s!"6 raw FloatArray sum loop, `for` {tag}", elements, times := t6,
      check := r6, reference := r6 },
    { name := s!"6u raw FloatArray sum loop, USize {tag}", elements, times := t6u,
      check := r6u, reference := r6 }]

/-- The three rows of case 7 at `n` points, `d` coordinates, `k` centroids. -/
def kmeansRows (reps n d k : Nat) : IO (Array Row) := do
  let P := matrixOf n d
  let C := matrixOf k d
  let p := rawOf n d
  let c := rawOf k d
  let elements := n * k * d
  let tag := s!"n={n} d={d} k={k}"
  let (tc, rc) ← timeIt reps fun _ => distRaw n d k p c
  let (ta, ra) ← timeIt reps fun _ => distOfFnDot P C
  let (tb, rb) ← timeIt reps fun _ => distFused P C
  let (tcu, rcu) ← timeIt reps fun _ => distRawU n d k p c
  return #[
    { name := s!"7a kmeans ofFn temporary + dot {tag}", elements, times := ta,
      check := ra, reference := rc, exact := false },
    { name := s!"7b kmeans fused Fin.foldl getElem {tag}", elements, times := tb,
      check := rb, reference := rc },
    { name := s!"7c kmeans raw FloatArray triple loop, `for` {tag}", elements, times := tc,
      check := rc, reference := rc },
    { name := s!"7cu kmeans raw FloatArray triple loop, USize {tag}", elements, times := tcu,
      check := rcu, reference := rc }]

/-- `--reps N`. -/
def parseReps (args : List String) : Option Nat :=
  match args with
  | "--reps" :: v :: _ => String.toNat? v
  | _ :: rest => parseReps rest
  | [] => none

end NumLeanADMicroBench

open NumLeanADMicroBench in
/-- The driver: the table of all cases. -/
def main (args : List String) : IO Unit := do
  let reps := (parseReps args).getD 20
  let load ← (do
    let s ← IO.FS.readFile "/proc/loadavg"
    return (s.splitOn " ").take 3 |> String.intercalate " ") <|> pure "?"
  IO.println s!"NumLean `Tensor` on Float64 against raw `FloatArray` loops (`microbench`), \
    {reps} reps after one warm-up, load average {load}"
  IO.println ""
  IO.println "| case | elements | median µs | min µs | ns/elem | check |"
  IO.println "|---|---:|---:|---:|---:|---|"
  for row in (← squareRows reps 64 64) do IO.println row.line
  for row in (← squareRows reps 512 512) do IO.println row.line
  for row in (← kmeansRows reps 1024 16 8) do IO.println row.line
