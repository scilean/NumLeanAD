# Brief: machine-word offsets for NumLean's multi-dimensional tensor indexing

For an agent working in the NumLean repository (`~/Documents/NumLean`, `master` at `6ed62af`).
Written 2026-11-18 from the NumLeanAD performance investigation
(`~/Documents/NumLeanAD-perf/ai/notes/performance_2026-11-17.md`, branch `perf/investigation`).

## The problem

Reading or writing a tensor at a **multi-dimensional index** (`x[i, j]` on `Float^[m, n]`, index type
`Fin m × Fin n`) costs about **6× a raw loop** over the same `FloatArray`, whatever the type of `i` and
`j` (`Fin`, `Nat` with a proof, or `Idx64`). The cost is the offset computation, which runs in boxed
`Nat`:

- `Tensor.offset i = (IndexType.toFin i).1 * nX` (`NumLean/Tensor/Basic.lean`, around line 75): a
  `Nat` product, then `Tensor.get`/`set` hand a `Nat` offset to `HasFlatRepr.get`, which converts it to
  `USize`.
- `IndexType.instProd` (`NumLean/Index/Instances/IndexType.lean`, around line 68):
  `toFin (a, b) = ⟨toFin b + nJ * toFin a, _⟩` in `Nat`; `fromFin k = (fromFin k.divNat, fromFin
  k.modNat)` (the decode `Tensor.ofFn` runs per entry over a product).
- `IndexType` itself (`NumLean/Index/IndexType.lean`) has only `toFin : I → Fin n`, so every index
  type reaches storage through `Nat`.

In the generated C the 2D inner loop does `lean_nat_mul` and `lean_nat_add` on boxed `Nat`s (the row
length `n` is itself a boxed `lean_object`), plus extra `lean_dec`s, per read. A 1D read is **not**
the problem: at `Idx64` it already runs at raw speed (the C compiler folds `lean_uint64_to_nat` +
`lean_unbox` for small values); at `Fin` with a `Nat` loop it is 1.5×.

This is the dominant cost of NumLeanAD's GradBench primals that index matrices (kmeans 14× the C++,
det 8.5×, gmm at large d, llsq, ode).

## The evidence: `FinIndexBench`

`~/Documents/NumLeanAD-perf/Benchmarks/FinIndexBench.lean` imports `NumLean` only; copy it to
NumLean's `Benchmarks/` (and add a `lean_exe` like the other benchmarks there, with
`moreLinkLibs := #[libNumLeanNative]` if needed). Each case is checked bit for bit against a raw
`FloatArray` loop with `USize` counters and offsets. Measured on master `6ed62af` (AMD Ryzen 9 9950X3D,
`taskset -c 2`, load 1.1–1.3):

| case | ns/elem | ÷ raw |
|---|---:|---:|
| A 1D sum, `for_all (i : Fin n)` | 0.55 | 1.53× |
| A 1D sum, `for_all (i : Idx64 0 n)` | 0.36 | 1.00× |
| B 2D sum, `Fin` loops, `A[i, j]` | 2.16 | 5.98× |
| B 2D sum, `Idx64` loops, `A[i, j]` | 2.16 | 5.98× |
| C kmeans distance `Σ (P[i,l] − C[j,l])²`, `Fin` loops | 1.90 | 5.73× |
| C kmeans distance, `Idx64` loops | 2.32 | 6.98× |
| D `Tensor.ofFn` over `Fin m × Fin n` | 2.46 | 2.17× |
| E 2D write, `setElem B (i, j)`, `Fin` / `Idx64` loops | 1.27 / 1.41 | 2.1× / 2.35× |

NumLean's own `Benchmarks/ProdIndexBenchmark.lean` times the same 2D read (and a 3-level product) and
`ai/notes/int_index_plan.md` (stencil tables, "Ratios to C") already found every index style at 15–53×
C in 2D for this reason; `ai/notes/int_index_findings.md` summarizes it ("the `Nat` row-major offset
puts every style at 15 to 53 times C in 2D").

## The goal

Cases B, C (and the 3-level product of `ProdIndexBenchmark`) at about 1× raw; D and E as close as the
storage allows; A at `Fin` to 1×. No change to what any read or write *means*.

## Constraints

- NumLean's rules: `AGENTS.md`, `NumLean/README.md` (tiers, naming), the "Trusted run-time code"
  section (every `unsafe`/`implemented_by` has a docstring with the logical definition and the
  soundness assumption, and is listed where the others are). Proofs, no new axioms.
- The logical definitions stay in `Nat`/`Fin`: the specifications and all existing lemmas
  (`getElem_ofFn`, `getElem_set_eq`, …) must keep holding and their proofs keep working. The fast path
  is a run-time implementation proved equal to the specification (`@[implemented_by]` or `@[csimp]`
  with a proof is preferable to `unsafe`).
- The assumption allowed: sizes fit in a machine word (`nI * nX < USize.size`), which every tensor in
  memory satisfies; state it where it is used.
- Downstream (NumLeanAD) uses `Tensor`, `IndexType` instances for `Fin n`, products, and
  `for_all_fast` over `0...n`; its AD rules are generic over `IndexType I nI`. Keep the public API; if
  a class gains a method, give it a default so existing instances still compile.

## Directions to consider (not prescribed)

1. A machine-word offset on `IndexType`, e.g. `toUSize : I → USize` with a law relating it to `toFin`
   below `USize.size`, implemented for `Fin n` (unbox), products (`a * nJ + b` in `USize`), `Idx`,
   `Idx64`; `Tensor.offset` and `get`/`set` using it at run time.
2. Or a `@[csimp]`/`implemented_by` on `IndexType.instProd`'s `toFin` and on `Tensor.offset` that
   computes in `USize` and converts once.
3. `Tensor.ofFn` over a product: nested loops (no division) at run time instead of `divNat`/`modNat`
   per entry.
4. `for_all_fast` over `0...n` in `Nat` (case A, 1.5×): a machine-word counter at run time.

Check the generated C of each case (`.lake/build/ir/.../FinIndexBench.c`; NumLean's
`ai/skills/lean-performance/SKILL.md` and `codegen-checks.md` describe how to assert on IR and
compare with a C baseline), and pin the result with an IR test like `Tests/IR/IdxIR.lean`.

## Done when

- `FinIndexBench` B, C (and `ProdIndexBenchmark`) within about 1.1× raw, D and E improved, every case
  still bit-identical; timings pinned on a quiet core with the machine and load recorded.
- `lake build NumLeanAll Tests` and `lake test` pass with no new warnings; the trusted-code list and
  docstrings updated.
- A short note in `ai/notes/` with the before/after table and the design chosen.
