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
| gmm | `objective (alpha : R^[k+1]) (mu q : R^[k+1, d]) (l : R^[k+1, triSize d]) (x : R^[n, d]) (m : Nat) (gamma : R)`: `Qdiag = ofFn (exp q)`, `sumQs`, per point `mainTerm : R^[k+1] = ofFn (α + sumQs − ½‖Q(x−μ)‖²)` with `qTimesX` a `sum j.val` over the packed `l[ik, triIdx i j]` (proved index), `Lse.primal` for both log-sum-exps, Wishart prior per `gmm.hpp` with `logGammaHalf` (finite recurrence, `ROps.pi`) | ok (2 files, (d, k, n) ∈ {(2, 5, 10), (10, 5, 10)}) | not yet | G1, G2, G6 (no `lgamma`); `match` only in the constant `logGammaHalf` |
| lstm | `objective (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b]) (seq : R^[c+1, b])`: `Fin.foldl c` over steps with state `(total, state)`, `predict` a `Fin.foldl l` over layers with state `(input, state)`, gates by `ofFn` with `sigmoid`/`ROps.tanh`, layer state rebuilt by `ofFn` with an `ite` on the index, `lse = log (Σ exp + 2)` unshifted as the reference | ok (3 files, (l, c) ∈ {(2, 4), (2, 16), (4, 16)}, b = 7) | not yet | G1, G7 (`Fin` literals in index tuples) |
| ba | `objective (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p]) (feats : R^[p, 2]) (obs : Obs n m p) : R^[p, 2] × R^[p]`; `Obs` = two `Tensor.LookupMap p n`/`p m`; `project` = Rodrigues (`cross` by `ofFn` with indices mod 3, branch `0 < ‖rot‖²`) → `/z` → radial distortion → `f·+(u₀,v₀)`; `reprojErr` an `ofFn` over `R^[p, 2]` (projects twice per observation), `wErr = 1 − w²` | ok (ba1: n=49, m=7776, p=31843; the reference's repeated pair and weight error expanded) | not yet | G8 (`≠` not decidable on `R`); value branch in Rodrigues |
| ht | `objectiveSimple (theta : R^[26]) (model : Model R Rs nv nt) (corr : LookupMap np nv) (points : R^[np, 3]) : R^[np, 3]` and `objectiveComplicated … (us : R^[np, 2]) … (corr : LookupMap np nt)`; `toPoseParams : R^[3, 25]` by index arithmetic, `posedRelatives`/`transforms` as `ofFn` of `sum 4`, `relativesToAbsolutes` a `Fin.foldl 22` with state `R^[22, 4, 4]` (parents `LookupMap 22 23`, `22` = root), skinning `sum 22 (w · sum 4 …)`, angle-axis/Euler matrices as `ofFn` formulas (`crossEntry`, `rotAxis`) | ok (simple_small hand1, complicated_small hand1: 100 points, 544 vertices, 22 bones) | not yet | G9 (no ordered parent map); value branch `norm < 1e-4`; 22 bones fixed by `theta : R^[26]` |
| kmeans | `cost (points : R^[n, d]) (centroids : R^[k+1, d])`: `sum n fun i => Fin.foldl k (fun m j => ROps.min m (sqDist i j.succ)) (sqDist i 0)`; `sqDist` a `sum d` of squared differences | ok (2 files, (k, n, d) ∈ {(2, 8, 2), (3, 16, 4)}) | not yet | G1, G2 (no `minEntry`; shape `k+1`) |

## The GradBench tool `numlean`

`lake build gradbench` → `.lake/build/bin/gradbench` (`lean_exe gradbench`, root `NumLeanADGradBenchTool.lean`;
links `NumLeanADGradBench`, rpath to NumLean's native library so the binary runs directly). It speaks
GradBench's JSON-lines protocol (`CONTRIBUTING.md`, "Protocol") like `tools/scilean/Main.lean`: `start` →
`{id, tool: "numlean"}`; `define` → `{id, success}` for the ten modules of `NumLeanADGradBench.modules`;
`evaluate` → `NumLeanADGradBench.prepare module function input` decodes the input into `Float64` tensors
(`NumLeanADGradBench/Json.lean`, shared with the reference checks and the timing harness) and the primal runs
`min_runs` times and until `min_seconds`, one `{"name": "evaluate", "nanoseconds"}` per run, the first
output encoded in the eval's shape (ba: the repeated `reproj_error`/`w_err` form of `ba.hpp`; ht: flat
residuals; ode: the vector; the rest a number); functions without an implementation (`gradient`,
`jacobian`, `dir`) answer `{id, success: false, error: "not implemented"}`, except `hello/double`, which is
`2x` by hand so that `hello` passes end to end. Other messages are acknowledged with `{id}`.

### The shim

`scripts/gradbench_run.py <eval> [eval args]` (stdlib only, `python3 -I`) replaces the `gradbench run`
intermediary locally: it starts `python/gradbench/gradbench/evals/<eval>/run.py` in the GradBench checkout
(`GRADBENCH`, default `/home/lecopivo/Documents/gradbench`; the evals validate against `tools/manual/bin/*`,
built with `make -C tools/manual bin/<eval> MULTITHREADED=no`) and the tool (`TOOL`), pipes the messages line by
line, logs them to stderr and prints a per-evaluate table with the eval's `analysis` verdict. `uv` is not
installed here; the evals need `numpy`, `scipy`, `pydantic` and `dataclasses_json`, so `PYTHON` points at a
venv (`python3 -m venv --system-site-packages …; pip install pydantic dataclasses-json`). No Docker needed.

### Outcome (2026-11-03, smallest sizes the evals accept)

| eval | eval args | define | primal evaluation | validated (`analysis`) | gradient request | wall |
|---|---|---|---|---|---|---|
| hello | — | ok | `square` ×4, `double` ×4 | all valid | (`double` implemented by hand) | 1 s |
| llsq | `-n 16 -m 4` | ok | `primal` ok | valid | `gradient`: success false, "not implemented" | 6 s |
| lse | `-n 4` | ok | `primal` ok | valid | `gradient`: not implemented | 9 s |
| det | `-l 2` | ok | `primal` ok | valid | `gradient`: not implemented | 7 s |
| ode | `-n 4 -s 1` | ok | `primal` ok | valid | `gradient`: not implemented | 3 s |
| kmeans | `-k 2 -n 8 -d 2` | ok | `cost` ok | valid | `dir`: not implemented | 6 s |
| gmm | `-d 2 -k 5 -n 10` | ok | `objective` ok | valid | `jacobian`: not implemented | 2 s |
| lstm | `-l 2 -c 4` | ok | `objective` ok | valid | `jacobian`: not implemented | 1.5 s |
| ba | `--min 1 --max 1` (ba1) | ok | `objective` ok | valid | `jacobian`: not implemented | 1.1 s |
| ht | `--min 1 --max 1 --model small --variant simple` / `complicated` (hand1) | ok | `objective` ok | valid (both) | `jacobian`: not implemented | 1.2 s each |

The evals' default `--min-seconds 1` makes the tool repeat each primal for a second (the wall times above
are mostly that plus the Python validation). All ten evals exit 0.

## Timing harness

`NumLeanADGradBenchTests/Timing.lean`: `BENCH_REPS=5 BENCH_INPUTS=llsq,lse lake lean NumLeanADGradBenchTests/Timing.lean`
(`lake env lean` lacks the `--load-dynlib` flags). One warm-up, then `BENCH_REPS` (default 5) calls per
reference input; median and minimum wall time in µs and the value, as a Markdown table, with the load
average in the header. `NumLeanADGradBench` has `precompileModules := true`, so the primals run as
native (generic, dictionary-passing) code; the loop around them is interpreted. Inputs are decoded by
`NumLeanADGradBench.prepare` (as in the tool), whose closure includes the output encoding. No numbers are recorded
here yet: the only run so far was on a loaded machine.

## Decisions

- Sums are `NumLeanADGradBench.sum n f = Fin.foldl n (fun s i => s + f i) 0`, not `∑ i, f i`: `Float64`
  has no `AddCommMonoid` (no `LawfulAddMonoidOps`), so `Finset.sum` does not typecheck in a program that
  runs at `Float64`. One helper, one future AD rule (G1).
- `lse` takes `R^[n+1]` and `kmeans` takes centroids `R^[k+1, d]`, the convention of `Tensor.maxEntry`
  (G2); the reference's `+∞` initial minimum is replaced by the distance to centroid `0`.
- `det`: `R^[m+1, m+1]` recursion on `m` (so the base case is `A[0, 0]` without casts); `primal 0 _ = 1`.
- No `ToReal R` anywhere.
- `gmm` keeps GradBench's packed `l` (column-major strict lower triangle) and indexes it with
  `triIdx i j : Fin (triSize d)` whose bound is a proved lemma (`triIdx_lt`, `nlinarith` + `omega`), so the
  jacobian will come out in GradBench's layout; `k + 1` components for `Lse.primal`.
- `lstm` folds the sign into the accumulation (`total −= …`, `loss = total / (b c)`), uses the reference's
  unshifted `log(Σ exp + 2)`, and `ROps.tanh` (exists; no gap).
- `gmm`/`lstm` reference sizes: gmm d ∈ {2, 10}, k = 5, n = 10, m = 0, γ = 1; lstm l ∈ {2, 4}, c ∈ {4, 16}
  (b = 7 bits follows from the text); lstm's generator is seeded 31337 once (GradBench's is unseeded).
- Index maps are `Tensor.LookupMap` (checked `mk?` in the harness, functional `get` in the primal):
  ba observations, ht parents (`22` = root), triangles (three maps), correspondences.
- ba's `reprojErr` is one `ofFn` over `R^[p, 2]`, so `project` runs twice per observation (no
  tensor-of-tensors `ofFn` over `Fin p` producing `R^[2]` rows in the surface); same pattern in ht's
  `posedRelatives` (the Euler matrix per entry). Correctness first; the engine's `ofFn` rule decides sharing.
- ht fixes `nBones = 22` (an `abbrev`; `omega` needs the bound restated as `b.val < 22`).
- `precompileModules` on the primal library: first build compiles Mathlib's cached `.c` to `.o` (≈15k
  jobs, 1.5 min wall / 14 min CPU here); without it `#eval` would interpret the primals' IR.
- Tests are `#eval` in `meta section`s with `meta import` of the harness (the module system does not
  give the interpreter the code of a plain `import`); not default targets.
