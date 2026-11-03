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
| particle | `primal (w₀ : R) : R`: `argmin_w x_f₀(w)²` by the `gd.hpp` solver (`GradientDescent.argmin`, fuel-bounded); `objective w` = fuel-bounded Euler loop (`Δt = 0.1`, `accel` = `Σ_c (x − c)/‖x − c‖³` in closed form, interpolation at the crossing) on pairs `R × R`; the outer gradient `objectiveGrad` is a hand-written forward-mode pass through the loop (`accelD`, `eulerD`) | ok (w₀ = 0 → 0.2071918746486116, the eval's `expect` constant; `tools/manual` has no `particle`) | hand-written stand-in (section "Hand-written derivatives") | G10; fuel loops instead of the reference's unbounded `while`; value branches `x'₂ ≤ 0`, `f x' < fx`, `‖g‖ ≤ 1e-5` |
| saddle | `primal (s : R^[2]) : R^[2] × R^[2]`: `x* = argmin_x max_y f(x,y)`, `y* = argmax_y f(x*, y)` with `f = ‖x‖² − ‖y‖²`, both by `GradientDescent.argmin`/`argmax` from `s`; hand-written `gradY = −2y`, and `gradX = 2x` as the envelope gradient of the inner maximum | ok (s = (1, 1) → four × 8.246324826140356e-06, the eval's `expect` constant; no `tools/manual` binary) | hand-written stand-in | G10; same solver and branches as particle |
| kmeans | `cost (points : R^[n, d]) (centroids : R^[k+1, d])`: `sum n fun i => Fin.foldl k (fun m j => ROps.min m (sqDist i j.succ)) (sqDist i 0)`; `sqDist` a `sum d` of squared differences | ok (2 files, (k, n, d) ∈ {(2, 8, 2), (3, 16, 4)}) | not yet | G1, G2 (no `minEntry`; shape `k+1`) |

## The GradBench tool `numlean`

`lake build gradbench` → `.lake/build/bin/gradbench` (`lean_exe gradbench`, root `NumLeanADGradBenchTool.lean`;
links `NumLeanADGradBench`, rpath to NumLean's native library so the binary runs directly). It speaks
GradBench's JSON-lines protocol (`CONTRIBUTING.md`, "Protocol") like `tools/scilean/Main.lean`: `start` →
`{id, tool: "numlean"}`; `define` → `{id, success}` for the twelve modules of `NumLeanADGradBench.modules`;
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
| particle | — (w = 0) | ok | `rr`, `ff`, `fr`, `rf` ok (one primal; the inner derivative is hand-written) | all valid | — (no gradient function in this eval) | 4 s |
| saddle | — (start = (1, 1)) | ok | `rr`, `ff`, `fr`, `rf` ok | all valid | — | 4 s |

The evals' default `--min-seconds 1` makes the tool repeat each primal for a second (the wall times above
are mostly that plus the Python validation). All ten evals exit 0.

## Timing: `gradbench-time`

`lake build gradbench-time && taskset -c 3 .lake/build/bin/gradbench-time [--inputs llsq,lse-n128] [--reps N]`
(`BENCH_REPS` is the default for `--reps`, 20). A compiled, single-threaded driver: one row per reference
input (`index.json`), the primal decoded by `NumLeanADGradBench.prepare` exactly as in the tool, one warm-up,
then `reps` calls behind an opaque `IO` boundary (otherwise the compiler drops the pure call); median and
minimum wall time in µs and the start of the output; header with the load average. The former `#eval`
harness (`Timing.lean`) is gone with it, and `NumLeanADGradBench` no longer sets `precompileModules`
(the `#eval` reference checks interpret the primals now: `ba1` takes 3 s instead of 2.5 s): the compiled
driver measured the primals 30–100× faster than the interpreted/generic path (ba1 9.9 ms vs 1.2 s). No
numbers are recorded here yet: the runs so far were on a loaded machine.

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
- `precompileModules` was tried on the primal library (it made `#eval` run native code at the price of a
  Mathlib `.c` → `.o` compile on every fresh clone) and dropped again once the compiled `gradbench-time`
  driver existed; the `#eval` reference checks interpret the primals.
- particle/saddle: the inner derivatives are hand-written (closed-form `∇p`, a forward-mode pass through the
  Euler loop, `∂f/∂y`, and the envelope gradient `∂f/∂x` for the outer descent) in a marked section, as
  stand-ins until `data_synth` does nested AD; the solver and the Euler loop are fuel-bounded structural
  recursions (`defaultFuel = 10⁸`, never reached) instead of the reference's unbounded `while`.
- particle/saddle reference data come from the evals' own `expect` constants (`run.py`), since `tools/manual`
  has no binaries for them (`tools/manual/evals.txt`); the four function names share one primal.
- Tests are `#eval` in `meta section`s with `meta import` of the harness (the module system does not
  give the interpreter the code of a plain `import`); not default targets.

## Primal run time at Float64, quiet machine

AMD Ryzen 9 9950X3D (16 cores / 32 threads, 91 GB RAM), `taskset -c 3`, governor performance, nothing else running, 2026-11-03 19:04, branch `gradbench/primals` at a2631e6; the compiled `gradbench-time` driver, 50 reps after one warm-up. Gradient columns are owed to goal 2.

GradBench primals at Float64, compiled (`gradbench-time`), 50 reps after one warm-up, load average 0.15 0.42 0.59

| eval | input | median µs | min µs | output |
|---|---|---:|---:|---|
| llsq | llsq-n16-m4.json | 0.2 | 0.2 | `8.076219` |
| llsq | llsq-n16-m8.json | 0.3 | 0.3 | `14.716856` |
| llsq | llsq-n16-m16.json | 0.4 | 0.4 | `29.902179` |
| llsq | llsq-n64-m4.json | 0.5 | 0.5 | `47.706996` |
| llsq | llsq-n16-m32.json | 0.6 | 0.6 | `149.462479` |
| llsq | llsq-n64-m8.json | 0.7 | 0.7 | `21.324509` |
| llsq | llsq-n16-m64.json | 1.2 | 1.2 | `508.648635` |
| llsq | llsq-n64-m16.json | 1.1 | 1.1 | `101.330504` |
| llsq | llsq-n16-m128.json | 2.3 | 2.3 | `1964.786805` |
| llsq | llsq-n64-m32.json | 2.0 | 2.0 | `170.301454` |
| llsq | llsq-n64-m64.json | 4.0 | 4.0 | `631.001377` |
| llsq | llsq-n64-m128.json | 8.5 | 8.5 | `2256.215113` |
| lse | lse-n4.json | 0.1 | 0.1 | `1.975313` |
| lse | lse-n16.json | 0.2 | 0.2 | `3.323581` |
| lse | lse-n128.json | 0.7 | 0.7 | `5.39698` |
| ode | ode-n4-s1.json | 0.6 | 0.6 | `[1.443704,1.395255,0.268865,0.023034` |
| ode | ode-n16-s1.json | 0.9 | 0.8 | `[0.743235,0.728599,0.423268,0.033598` |
| ode | ode-n4-s10.json | 1.4 | 1.3 | `[1.343888,0.766713,0.272652,0.056707` |
| ode | ode-n16-s10.json | 3.5 | 3.4 | `[0.095063,0.088084,0.040406,0.018032` |
| det | det-l2.json | 0.2 | 0.2 | `-0.155662` |
| det | det-l3.json | 0.4 | 0.4 | `0.193541` |
| det | det-l5.json | 6.5 | 6.4 | `0.010638` |
| kmeans | kmeans-k2-n8-d2.json | 0.2 | 0.2 | `1.484415` |
| kmeans | kmeans-k3-n16-d4.json | 0.6 | 0.5 | `5.695885` |
| hello | hello-x1.0.json | 0.1 | 0.1 | `1` |
| hello | hello-x3.5.json | 0.1 | 0.1 | `12.25` |
| gmm | gmm-d2-k5-n10.json | 2.5 | 2.5 | `-49.373687` |
| gmm | gmm-d10-k5-n10.json | 15.3 | 15.3 | `-911.120059` |
| lstm | lstm-l2-c4.json | 3.5 | 3.4 | `0.606077` |
| lstm | lstm-l2-c16.json | 16.1 | 16.0 | `0.794334` |
| lstm | lstm-l4-c16.json | 40.0 | 39.9 | `0.828537` |
| ba | ba-ba1.json | 10267.0 | 10239.4 | `{"reproj_error":{"elements":[0.10133` |
| ht | ht-simple-small-hand1.json | 569.0 | 565.3 | `[0.192243,0.082472,-0.236519,0.0013,` |
| ht | ht-complicated-small-hand1.json | 569.2 | 567.6 | `[-0.106894,-0.010055,0.002153,-0.073` |
| particle | particle-w0.json | 5478.4 | 5014.0 | `0.207192` |
| saddle | saddle-s1.json | 1086.9 | 1080.0 | `[0.000008,0.000008,0.000008,0.000008` |
