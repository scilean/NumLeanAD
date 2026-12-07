/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
# The cost of NumLean's index path: `Fin`, `Nat` and `Idx64` reads against raw `USize` loops

`lake build finindexbench && taskset -c <core> .lake/build/bin/finindexbench [--reps N]`

Imports `NumLean` only. Every case computes the same numbers in the same order as a raw `FloatArray`
loop with `USize` counters and offsets (the C-like lower bound, `raw`), and the `check` column says
whether the result is bit-identical to it. The table reports ns per element and the ratio to `raw`.

## Where the `Nat` comes from

Every tensor read and write goes through

* `Tensor.offset i = (IndexType.toFin i).1 * nX` (`NumLean/Tensor/Basic.lean`): a `Nat` product;
* `IndexType.toFin`, which is `Fin`-valued for every index type: for a product
  `toFin (a, b) = toFin a * nB + toFin b` in `Nat` (`Index/Instances/IndexType.lean`, `instProd`),
  for `Idx lo hi` `⟨(i.val - lo).toNat, _⟩` (`Index/Instances/Idx.lean`);
* a raw `Int64`/`Idx64` index into a `Fin n` tensor is first made a `Fin n` by
  `UntypedIndex.ofRaw`, at run time `i.toUInt64.toNat` (`Index/Instances/UntypedIndex.lean`);
* `HasFlatRepr.get` turning the `Nat` offset back into a `USize`;

and `for_all_fast` over `0...n` counts in `Nat` (`foldRcoNativeLoop`). So every index type, `Fin`,
`Nat`, `Idx64`, reaches the storage as `machine int → Nat → USize`: per read a few `lean_nat_*`
calls with overflow checks, boxing and `lean_dec`, and no vectorization. The generated C of each
case is in `.lake/build/ir/Benchmarks/FinIndexBench.c` (search the case's name; count the
`lean_nat_mul`, `lean_nat_add`, `lean_nat_dec_lt`, `lean_uint64_to_nat`, `lean_unbox` per
iteration).

## The cases (the access patterns of GradBench's primals)

* A, 1D sum `Σ x[i]`: `Fin` loop, `Nat` loop, `Idx64` loop, raw.
* B, 2D sum `Σ A[i, j]` over `Float64^[m, n]`: `Fin` loops (pair index), `Idx64` loops, raw.
* C, the kmeans distance `Σ_i Σ_j Σ_l (P[i, l] − C[j, l])²` (GradBench `kmeans`, 77% of its cost):
  `Fin` loops, `Idx64` loops, raw.
* D, `Tensor.ofFn` over the product index `Fin m × Fin n` (the decode `fromFin k = (k / n, k % n)`
  in `Nat`), `2 · A[i, j]`: against a raw push loop.
* E, 2D write `B[i, j] := 2 · A[i, j]` by `setElem` in `Fin` loops and `Idx64` loops, against a raw
  `uset` loop.

## Result (2026-11-18, AMD Ryzen 9 9950X3D, `taskset -c 2`, load 1.1–1.3, NumLean `6ed62af`)

| case | ns/elem | ÷ raw |
|---|---:|---:|
| A 1D sum, raw `USize` | 0.36 | 1.00× |
| A 1D sum, `for_all (i : Fin n)` | 0.55 | 1.53× |
| A 1D sum, `Nat` loop, `⟨i, h⟩ : Fin n` | 0.55 | 1.52× |
| A 1D sum, `for_all (i : Idx64 0 n)` | 0.36 | 1.00× |
| B 2D sum, `Fin` loops, `A[i, j]` | 2.16 | 5.98× |
| B 2D sum, `Idx64` loops, `A[i, j]` | 2.16 | 5.98× |
| C kmeans distance, `Fin` loops | 1.90 | 5.73× |
| C kmeans distance, `Idx64` loops | 2.32 | 6.98× |
| D `ofFn` over `Fin m × Fin n` (against a raw push loop) | 2.46 | 2.17× |
| E 2D write, `Fin` loops, `setElem B (i, j)` | 1.27 | 2.12× |
| E 2D write, `Idx64` loops, `setElem B (i, j)` | 1.41 | 2.35× |

All bit-identical to the raw loops. **A 1D read at `Idx64` is already as fast as raw `USize`**: its
loop body (C above) does one `lean_uint64_to_nat` and one `lean_unbox`, which the C compiler folds
for small values. **The cost is the product index**: the 2D inner loop adds `lean_nat_mul` and
`lean_nat_add` on boxed `Nat`s (the row length `n` itself a boxed `lean_object`) and three more
`lean_dec`: `IndexType.instProd`'s `toFin (i, j) = toFin i * n + toFin j` and `Tensor.offset`'s
`* nX`, in `Nat`, whatever the type of `i` and `j`. 6× per read, the whole of kmeans' gap to the
C++ apart from vectorization. `ofFn` over a product decodes `k ↦ (k / n, k % n)` in `Nat` (2.2×);
`setElem` at a pair 2.1–2.4×.

The question for NumLean: an offset path that stays in `USize` (for instance an `IndexType`
method `toUSize`, `toFin` kept as its specification for sizes below `USize.size`, used by
`Tensor.get`/`set`/`ofFn`, and `for_all` counters in machine words) should bring A–E to the `raw`
column.
-/

open NumLean NumLean.Tensor

namespace FinIndexBench

/-! ### Timing -/

/-- The timed application behind an opaque boundary: the compiler neither drops nor shares it. -/
@[noinline] def call {α : Type} (p : Unit → α) : IO α := pure (p ())

def median (xs : Array Nat) : Nat :=
  let s := xs.qsort (· < ·)
  if s.isEmpty then 0 else s[s.size / 2]!

def fixed2 (x : Float) : String :=
  let c := (x * 100 + 0.5).floor.toUInt64.toNat
  s!"{c / 100}.{(c % 100) / 10}{c % 10}"

/-- One warm-up and `reps` timed runs; the median in ns and the result. -/
def timeIt {α : Type} (reps : Nat) (p : Unit → α) : IO (Nat × α) := do
  let mut r ← call p
  let mut times : Array Nat := #[]
  for _ in [0:reps] do
    let t0 ← IO.monoNanosNow
    r ← call p
    let t1 ← IO.monoNanosNow
    times := times.push (t1 - t0)
  return (median times, r)

/-! ### Raw `USize` helpers (the baseline) -/

/-- `a[i]` at a `USize` index, `0` out of range: one branch, no `Nat`. -/
@[inline] def ugetD (a : FloatArray) (i : USize) : Float :=
  if h : i < a.usize then
    a.uget i (by
      have := USize.lt_iff_toNat_lt.mp h
      have hle := Nat.mod_le a.size (2 ^ System.Platform.numBits)
      simp only [FloatArray.usize, USize.toNat_ofNat'] at this
      omega)
  else 0

/-- `a[i] := v` at a `USize` index, unchanged out of range. -/
@[inline] def usetD (a : FloatArray) (i : USize) (v : Float) : FloatArray :=
  if h : i < a.usize then
    a.uset i v (by
      have := USize.lt_iff_toNat_lt.mp h
      have hle := Nat.mod_le a.size (2 ^ System.Platform.numBits)
      simp only [FloatArray.usize, USize.toNat_ofNat'] at this
      omega)
  else a

/-- `f i acc` folded over `i ∈ [i, stop)` with a `USize` counter. -/
@[specialize] def ufold {β : Type} (stop : USize) (f : USize → β → β) (i : USize) (acc : β) : β :=
  if _h : i < stop then ufold stop f (i + 1) (f i acc) else acc
termination_by stop.toNat - i.toNat
decreasing_by have := USize.toNat_add_one_of_lt _h; have := USize.lt_iff_toNat_lt.mp _h; omega

/-! ### Inputs -/

@[inline] def entry (k : Nat) : Float := (k % 1000).toFloat * 0.001

def vecOf (n : Nat) : Float64^[n] := Tensor.ofFn fun i => entry i.val
def matOf (m n : Nat) (seed : Nat) : Float64^[m, n] :=
  Tensor.ofFn fun ij => entry (ij.1.val * n + ij.2.val + seed)
def rawOf (len seed : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity len
  for k in [0:len] do
    a := a.push (entry (k + seed))
  return a

/-! ### A. 1D sum -/

def A_fin (n : Nat) (x : Float64^[n]) : Float := Id.run do
  let mut s : Float := 0
  for_all_fast (i : Fin n) in 0...n do
    s := s + x[i]
  return s

def A_nat (n : Nat) (x : Float64^[n]) : Float := Id.run do
  let mut s : Float := 0
  for_all_fast h : i in 0...n do
    have hi : i < n := h.2
    s := s + x[(⟨i, hi⟩ : Fin n)]
  return s

def A_idx64 (n : Nat) (hn : n < 2 ^ 63) (x : Float64^[n]) : Float := Id.run do
  let mut s : Float := 0
  for_all_fast (i : Idx64 0 n) in 0...n do
    s := s + x[i]
  return s

def A_raw (n : Nat) (x : FloatArray) : Float :=
  ufold n.toUSize (fun i s => s + ugetD x i) 0 0

/-! ### B. 2D sum over a pair index -/

def B_fin (m n : Nat) (A : Float64^[m, n]) : Float := Id.run do
  let mut s : Float := 0
  for_all_fast (i : Fin m) in 0...m do
    for_all_fast (j : Fin n) in 0...n do
      s := s + A[i, j]
  return s

def B_idx64 (m n : Nat) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (A : Float64^[m, n]) : Float := Id.run do
  let mut s : Float := 0
  for_all_fast (i : Idx64 0 m) in 0...m do
    for_all_fast (j : Idx64 0 n) in 0...n do
      s := s + A[i, j]
  return s

def B_raw (m n : Nat) (a : FloatArray) : Float :=
  let nu := n.toUSize
  ufold m.toUSize (fun i s => ufold nu (fun j s => s + ugetD a (i * nu + j)) 0 s) 0 0

/-! ### C. The kmeans distance `Σ_i Σ_j Σ_l (P[i, l] − C[j, l])²` -/

def C_fin (N K d : Nat) (P : Float64^[N, d]) (C : Float64^[K, d]) : Float := Id.run do
  let mut acc : Float := 0
  for_all_fast (i : Fin N) in 0...N do
    for_all_fast (j : Fin K) in 0...K do
      let mut s : Float := 0
      for_all_fast (l : Fin d) in 0...d do
        let t := P[i, l] - C[j, l]
        s := s + t * t
      acc := acc + s
  return acc

def C_idx64 (N K d : Nat) (hN : N < 2 ^ 63) (hK : K < 2 ^ 63) (hd : d < 2 ^ 63)
    (P : Float64^[N, d]) (C : Float64^[K, d]) : Float := Id.run do
  let mut acc : Float := 0
  for_all_fast (i : Idx64 0 N) in 0...N do
    for_all_fast (j : Idx64 0 K) in 0...K do
      let mut s : Float := 0
      for_all_fast (l : Idx64 0 d) in 0...d do
        let t := P[i, l] - C[j, l]
        s := s + t * t
      acc := acc + s
  return acc

def C_raw (N K d : Nat) (p c : FloatArray) : Float :=
  let du := d.toUSize
  ufold N.toUSize (fun i acc =>
    ufold K.toUSize (fun j acc =>
      acc + ufold du (fun l s =>
        let t := ugetD p (i * du + l) - ugetD c (j * du + l)
        s + t * t) 0 0) 0 acc) 0 0

/-! ### D. `ofFn` over a product index -/

def D_ofFn (m n : Nat) (A : Float64^[m, n]) : Float64^[m, n] :=
  Tensor.ofFn fun ij : Fin m × Fin n => A[ij.1, ij.2] * 2

def D_raw (len : Nat) (a : FloatArray) : FloatArray :=
  ufold len.toUSize (fun k out => out.push (ugetD a k * 2)) 0 (FloatArray.emptyWithCapacity len)

/-! ### E. 2D write by `setElem` -/

def E_fin (m n : Nat) (A B : Float64^[m, n]) : Float64^[m, n] := Id.run do
  let mut B := B
  for_all_fast (i : Fin m) in 0...m do
    for_all_fast (j : Fin n) in 0...n do
      B := setElem B (i, j) (A[i, j] * 2)
  return B

def E_idx64 (m n : Nat) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (A B : Float64^[m, n]) :
    Float64^[m, n] := Id.run do
  let mut B := B
  for_all_fast (i : Idx64 0 m) in 0...m do
    for_all_fast (j : Idx64 0 n) in 0...n do
      B := setElem B (i, j) (A[i, j] * 2)
  return B

def E_raw (m n : Nat) (a b : FloatArray) : FloatArray :=
  let nu := n.toUSize
  ufold m.toUSize (fun i b => ufold nu (fun j b => usetD b (i * nu + j) (ugetD a (i * nu + j) * 2)) 0 b)
    0 b

/-- The sum of a tensor's entries in storage order (the check of D and E). -/
def sumMat {m n : Nat} (A : Float64^[m, n]) : Float := B_fin m n A

/-! ### The table -/

def row (name : String) (elems : Nat) (ns rawNs : Nat) (v ref : Float) : String :=
  let per := ns.toFloat / elems.toFloat
  let ratio := ns.toFloat / rawNs.toFloat
  s!"| {name} | {elems} | {fixed2 per} | {fixed2 ratio}× | {if v == ref then "ok" else s!"MISMATCH {v} vs {ref}"} |"

def main (args : List String) : IO Unit := do
  let reps := match args with
    | ["--reps", r] => r.toNat?.getD 20
    | _ => 20
  let load ← (do
    let s ← IO.FS.readFile "/proc/loadavg"
    return (s.splitOn " ").take 3 |> String.intercalate " ") <|> pure "?"
  IO.println s!"NumLean index paths against raw USize loops, {reps} reps (median), load {load}"
  IO.println ""
  IO.println "| case | elements | ns/elem | ÷ raw | check |"
  IO.println "|---|---:|---:|---:|---|"
  -- A
  let n := 1 <<< 20
  let x := vecOf n
  let xr := rawOf n 0
  if hn : n < 2 ^ 63 then
    let (tr, r) ← timeIt reps fun _ => A_raw n xr
    let (t1, v1) ← timeIt reps fun _ => A_fin n x
    let (t2, v2) ← timeIt reps fun _ => A_nat n x
    let (t3, v3) ← timeIt reps fun _ => A_idx64 n hn x
    IO.println (row "A 1D sum, raw USize" n tr tr r r)
    IO.println (row "A 1D sum, `for_all (i : Fin n)`" n t1 tr v1 r)
    IO.println (row "A 1D sum, `Nat` loop, `⟨i, h⟩ : Fin n`" n t2 tr v2 r)
    IO.println (row "A 1D sum, `for_all (i : Idx64 0 n)`" n t3 tr v3 r)
  -- B
  let m := 1024
  let k := 1024
  let A := matOf m k 0
  let Ar := rawOf (m * k) 0
  if h : m < 2 ^ 63 ∧ k < 2 ^ 63 then
    let (tr, r) ← timeIt reps fun _ => B_raw m k Ar
    let (t1, v1) ← timeIt reps fun _ => B_fin m k A
    let (t2, v2) ← timeIt reps fun _ => B_idx64 m k h.1 h.2 A
    IO.println (row "B 2D sum, raw USize" (m * k) tr tr r r)
    IO.println (row "B 2D sum, `Fin` loops, `A[i, j]`" (m * k) t1 tr v1 r)
    IO.println (row "B 2D sum, `Idx64` loops, `A[i, j]`" (m * k) t2 tr v2 r)
  -- C (GradBench kmeans k=100, n=1000, d=8)
  let N := 1000
  let K := 100
  let d := 8
  let P := matOf N d 0
  let C := matOf K d 7
  let Pr := rawOf (N * d) 0
  let Cr := rawOf (K * d) 7
  if h : N < 2 ^ 63 ∧ K < 2 ^ 63 ∧ d < 2 ^ 63 then
    let (tr, r) ← timeIt reps fun _ => C_raw N K d Pr Cr
    let (t1, v1) ← timeIt reps fun _ => C_fin N K d P C
    let (t2, v2) ← timeIt reps fun _ => C_idx64 N K d h.1 h.2.1 h.2.2 P C
    IO.println (row "C kmeans distance, raw USize" (N * K * d) tr tr r r)
    IO.println (row "C kmeans distance, `Fin` loops" (N * K * d) t1 tr v1 r)
    IO.println (row "C kmeans distance, `Idx64` loops" (N * K * d) t2 tr v2 r)
  -- D
  let (tr, ar) ← timeIt reps fun _ => D_raw (m * k) Ar
  let (t1, a1) ← timeIt reps fun _ => D_ofFn m k A
  let rr := A_raw (m * k) ar
  IO.println (row "D `ofFn` over `Fin m × Fin n`, raw push" (m * k) tr tr rr rr)
  IO.println (row "D `ofFn` over `Fin m × Fin n`" (m * k) t1 tr (sumMat a1) rr)
  -- E
  let B0 := matOf m k 3
  let Br := rawOf (m * k) 3
  if h : m < 2 ^ 63 ∧ k < 2 ^ 63 then
    let (tr, br) ← timeIt reps fun _ => E_raw m k Ar Br
    let (t1, b1) ← timeIt reps fun _ => E_fin m k A B0
    let (t2, b2) ← timeIt reps fun _ => E_idx64 m k h.1 h.2 A B0
    let rr := A_raw (m * k) br
    IO.println (row "E 2D write, raw `uset`" (m * k) tr tr rr rr)
    IO.println (row "E 2D write, `Fin` loops, `setElem B (i, j)`" (m * k) t1 tr (sumMat b1) rr)
    IO.println (row "E 2D write, `Idx64` loops, `setElem B (i, j)`" (m * k) t2 tr (sumMat b2) rr)

end FinIndexBench

def main (args : List String) : IO Unit := FinIndexBench.main args
