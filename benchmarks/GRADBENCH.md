# GradBench evals in NumLeanAD

Primals: `NumLeanADGradBench/<Eval>.lean` (`lean_lib NumLeanADGradBench`), generic over the scalar
(`{R Rs : Type} [RealModelOps R Rs]`, no `ToReal`), in the surface `data_synth` differentiates. Reference
checks: `lake build NumLeanADGradBenchTests` (through the tool's decoders, pinned with `#guard_msgs`;
`benchmarks/gradbench/reference/*.json`, GradBench `tools/manual` 4bac478 or the evals' own constants).
Tool: `lake build gradbench` → `.lake/build/bin/gradbench`; shim `scripts/gradbench_run.py`; timing
`lake build gradbench-time && taskset -c 3 .lake/build/bin/gradbench-time`. Notes on the tool, the shim and
the decisions: `ai/notes/gradbench_tool.md`; NumLean gaps: `ai/notes/numlean_gaps.md`.

| eval | primal signature | reference check | primal µs (quiet) | gradient | gaps |
|---|---|---|---:|---|---|
| hello | `square (x : R) : R` | ok (2 files) | 0.1 | `gradient` synthesized (`x + x`), checked | — |
| llsq | `primal (x : R^[m]) (n : Nat) : R` | ok (12 files, n ∈ {16, 64}, m ∈ {4…128}) | 0.2 – 8.5 | `gradient` synthesized, checked (12 files) | G1, G4 |
| lse | `primal (x : R^[n+1]) : R` (`Tensor.logSumExp`) | ok (3 files, n ∈ {4, 16, 128}) | 0.1 – 0.7 | `gradient` synthesized (`softmax`), checked (3 files) | — |
| ode | `primal (x : R^[n]) (s : Nat) : R^[n]` | ok (4 files, n ∈ {4, 16}, s ∈ {1, 10}) | 0.6 – 3.5 | synthesized, not in the tree: the Float64 check did not finish (see Blocked) | — |
| det | `primal (ell : Nat) (A : R^[ell, ell]) : R` | ok (3 files, ell ∈ {2, 3, 5}) | 0.2 – 6.5 | not yet | G5 |
| kmeans | `cost (points : R^[n, d]) (centroids : R^[k+1, d]) : R` | ok (2 files) | 0.2 – 0.6 | not yet | G1, G2, G12 |
| gmm | `objective (alpha : R^[k+1]) (mu q : R^[k+1, d]) (l : R^[k+1, triSize d]) (x : R^[n, d]) (m : Nat) (gamma : R) : R` | ok (2 files, d ∈ {2, 10}, k = 5, n = 10) | 2.5 – 15.3 | not yet | G1, G2, G6, G12 |
| lstm | `objective (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b]) (seq : R^[c+1, b]) : R` | ok (3 files, l ∈ {2, 4}, c ∈ {4, 16}, b = 7) | 3.5 – 40.0 | not yet | G1, G7, G11, G12 |
| ba | `objective (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p]) (feats : R^[p, 2]) (obs : Obs n m p) : R^[p, 2] × R^[p]` | ok (ba1: n = 49, m = 7776, p = 31843) | 10267 | not yet | G8, G12 |
| ht | `objectiveSimple (theta : R^[26]) (model : Model R Rs nv nt) (corr : LookupMap np nv) (points : R^[np, 3]) : R^[np, 3]`, `objectiveComplicated … (us : R^[np, 2]) … (corr : LookupMap np nt)` | ok (hand1 small, simple and complicated) | 569 | not yet | G9, G12 |
| particle | `primal (w₀ : R) : R` | ok (w₀ = 0, the eval's constant) | 5478 | inner derivatives hand-written (stand-ins) | G10 |
| saddle | `primal (s : R^[2]) : R^[2] × R^[2]` | ok (s = (1, 1), the eval's constant) | 1087 | inner derivatives hand-written (stand-ins) | G10 |

Primal µs: medians of the quiet table below (`gradbench-time`, 50 reps); ranges span the files of the eval.

## Gradients

`def gradient` in `NumLeanADGradBench/<Eval>.lean`: `assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R :=
rclikeOfOps R) in (revFDeriv R f x).2 1 rewrite_by simp -zeta only [f, revFDeriv_simproc, ops_simp]`, a program over
`[RealModelOps R Rs]` only, served by the tool (`registry`/`prepare`) and checked against the reference gradients
(`outputs.gradient` of the JSON files) by `lake build NumLeanADGradBenchTests`. Elaboration: `lake env lean --profile`
on the eval's file (the `simp` line covers the `rewrite_by` of every definition of the file; a `gradient` is the only
simp call of its file unless said otherwise). Size: the `let` bindings of `#print gradient`. Run time: owed to a
quiet `gradbench-time` run (the gradients are registered there with the primals).

| eval | rules added for it | synthesized pullback (shape) | reference check | elaboration (simp) | size | commit |
|---|---|---|---|---:|---:|---|
| hello | `ops_simp` set (`conj x = x`, `a • b = a * b`, units) | `x + x` | ok, 2 files (`double`) | 18 ms whole file | 0 lets | |
| llsq | `getElem` (`x[i]`, proved: one-hot adjoint, `set` update), engine: lambda arguments as holes, `assuming` runs the conv under the let-bound instance, a throwing discharger is a failing one | two `Fin.foldl` tapes (sum over `n`, Horner over `m`); each `x[j]` read pulls back as `dx + (0).set j da`; `(sign t − horner)` computed twice (no `let` under the sum's binder) | ok, 12 files | 17 ms simp, 29 ms sym typeclass (whole file 0.15 s) | 44 `have`s (60 lines of `#print`) | 6c688e8 |
| lse | `Tensor.logSumExp` (`NumLeanAD/NumLean/Rules/LogSumExp.lean`, proved); `rclikeOfOps`; `one_smul` in `ops_simp` | `x.softmax` (the primal is `x.logSumExp`; the maximum's shift cancels in the rule) | ok, 3 files | 1.3 ms simp, 135 ms typeclass (whole file) | 0 lets (`x.softmax`) | dd3d70f |
| ode | `Tensor.ofFn` (pi form, the eval's one `sorry`: ofFn as a CLM with adjoint `dy ↦ (dy[i])ᵢ`, composed with the pre-existing sorry'd `pi_rule`); engine: instance copies from the conclusion's codomain (`Rule.hasCod`) | `dsimp` inlines `rk4Step`'s four stages (`k₄ ⊃ k₃ ⊃ k₂ ⊃ k₁`, no `let` under the fold's binder); the `s` steps taped by the fold; each `ofFn` pulled back entry by entry with one-hot adds | not finished: `OdeTest` stopped after 10.9 h, definition not committed | 155 ms simp (whole file; `revFDeriv_simproc` interpretation 0.7 s) | 213 `have`s (280 lines of `#print`) | |

Run time, quiet machine (`BENCH_REPS=50 taskset -c 3 .lake/build/bin/gradbench-time`, load 0.34 0.79 0.97, 2026-11-03 20:39,
the driver now times every served function; commit 6c688e8): `hello/double` 0.1 µs; `llsq/gradient` 6.0 µs (n16 m4), 23.5
(n16 m16), 82.5 (n64 m16), 552 (n16 m128), 2136 (n64 m128) against the primal's 0.3 / 0.5 / 1.2 / 2.4 / 8.8 µs: the ratio
grows from 20 to 243 with `m`, because each `x[j]` read pulls back as a one-hot vector add (`comp` takes the
`HasRevFDeriv` form of `getElem`, so the one-entry update rule is never selected: `O(m)` per read, `O(m²)` per Horner).

Blocked (recorded in `ai/notes/overnight_decisions.md`): `ode`. Its gradient does synthesize once the right-hand side's
branch on the index is moved into index constants (the engine has no `dite` rule), the primal is unfolded with `dsimp only`
and the `Tensor.ofFn` rules (`NumLeanAD/NumLean/Rules/OfFn.lean`, pi form, `sorry`) are in; but the engine takes no `let`
under the fold's binder, so the four RK4 stages inline into one another (`k₄ ⊃ k₃ ⊃ k₂ ⊃ k₁`, each `odeFun` call
re-evaluated inside the next stage's pullback), and the Float64 reference check of the result (`OdeTest`, up to `n = 16`,
`s = 10`) had not finished after 10.9 hours on this machine and was stopped. The definition is not in the tree; `ode` needs
`let` under a binder in reverse mode (a proof-shape item) or a per-stage split of `rk4Step` into named functions with their
own rules. Hence `det`, `kmeans`, `gmm`, `lstm` not started. `x[Fin.last m]` on `R^[m + 1]` does match
(`Tensor.set 0 (Fin.last m) 1`).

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
