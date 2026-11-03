# GradBench evals in NumLeanAD

Primals: `NumLeanADGradBench/<Eval>.lean` (`lean_lib NumLeanADGradBench`), generic over the scalar
(`{R Rs : Type} [RealModelOps R Rs]`, no `ToReal`), written in the surface `data_synth` differentiates.
Checks: `NumLeanADGradBenchTests/<Eval>Test.lean` (`lake build NumLeanADGradBenchTests`; the `#eval`
lines print one `ok`/`MISMATCH` per file in the build log) against `benchmarks/gradbench/reference/*.json`
(GradBench `tools/manual` 4bac478) with GradBench's criterion `|a − b| / max 1 (|a| + |b|) ≤ 1e-4`.
Gaps: `ai/notes/numlean_gaps.md`.

| eval | primal written (surface used) | reference check | gradient | notes / gaps |
|---|---|---|---|---|
| hello | `square x = x * x` | ok (2 files) | not yet | — |
| llsq | `primal (x : R^[m]) (n : Nat)`: `sum n (fun i => let t := node n i; let r := sign t − horner x t; r*r) / 2`; Horner as `Fin.foldl m (fun acc j => acc * t + x[j.rev]) 0`; `sign` an `ite` on the constant `t` | ok (12 files, n ∈ {16, 64}, m ∈ {4…128}) | not yet | G1 (sum), G4 (sign) |
| lse | `primal (x : R^[n+1])`: `let a := x.maxEntry; a + ROps.log (sum (n+1) fun i => ROps.exp (x[i] − a))`; reuses `Tensor.maxEntry`; `Tensor.logSumExp` is the same algorithm with its own fold, written out so the engine sees the primitives | ok (3 files, n ∈ {4, 16, 128}) | not yet | G1, G2 (shape `n+1`) |
| ode | `primal (x : R^[n]) (s : Nat) : R^[n]`: `Fin.foldl s (fun y _ => rk4Step x h y) (Tensor.replicate 0)`, `h = 2/s`; stages as `Tensor.ofFn`; `odeFun` has a `dite` on the index for `z[0] = x[0]` | ok (4 files, n ∈ {4, 16}, s ∈ {1, 10}) | not yet | fold with tensor state `R^[n]`; the `s` steps are the tape |
| det | `primal (ell) (A : R^[ell, ell])`: structural recursion `detByMinor m : R^[m+1, m+1] → R`, expansion along row 0, minor by `Tensor.ofFn` with an index map, sign carried in the fold state `(acc, sgn) : R × R` (no `^`); `primal 0 _ = 1` | ok (3 files, ell ∈ {2, 3, 5}) | not yet | AD needs the recursion unrolled per `ell`; `match` only in the recursion equations; G5 |
| kmeans | `cost (points : R^[n, d]) (centroids : R^[k+1, d])`: `sum n fun i => Fin.foldl k (fun m j => ROps.min m (sqDist i j.succ)) (sqDist i 0)`; `sqDist` a `sum d` of squared differences | ok (2 files, (k, n, d) ∈ {(2, 8, 2), (3, 16, 4)}) | not yet | G1, G2 (no `minEntry`; shape `k+1`) |

## Decisions

- Sums are `NumLeanADGradBench.sum n f = Fin.foldl n (fun s i => s + f i) 0`, not `∑ i, f i`: `Float64`
  has no `AddCommMonoid` (no `LawfulAddMonoidOps`), so `Finset.sum` does not typecheck in a program that
  runs at `Float64`. One helper, one future AD rule (G1).
- `lse` takes `R^[n+1]` and `kmeans` takes centroids `R^[k+1, d]`, the convention of `Tensor.maxEntry`
  (G2); the reference's `+∞` initial minimum is replaced by the distance to centroid `0`.
- `det`: `R^[m+1, m+1]` recursion on `m` (so the base case is `A[0, 0]` without casts); `primal 0 _ = 1`.
- No `ToReal R` anywhere.
- Tests are `#eval` in `meta section`s with `meta import` of the harness (the module system does not
  give the interpreter the code of a plain `import`); not default targets.
