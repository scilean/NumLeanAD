# GradBench run times: NumLeanAD against GradBench's C++ `manual`

The run times of the GradBench primals and their derivatives at `Float64`, on GradBench's reference inputs
(`Benchmarks/gradbench/reference/`), against GradBench's hand-written C++ tool `tools/manual` on the same inputs. What
the tool, the timing driver and the scripts are, and how to run them: `docs/design/gradbench.md`. Where the time
goes and what was changed because of it, and the runs at GradBench's default sizes: `docs/performance/primals.md`.

This document is written by hand; no script writes it. Each section is one run, with its date, commit and machine; a
section that does not say which machine is marked "machine not recorded". The sections are in the order of the runs,
and each says which earlier rows it replaces. The code a section describes is the code at its commit: several
programs have changed since (the forms of the gradients, the loops, the small tensors of `ba`).

How to read the numbers:

* NumLean's times are from `gradbench-time` (`lake build gradbench-time && taskset -c 3
  .lake/build/bin/gradbench-time --reps 50`): the computation alone, the JSON encoding timed apart. The C++ times
  are from `Benchmarks/scripts/gradbench_manual_time.py --reps 50 --taskset 3`: the protocol's `evaluate`
  nanoseconds, which also exclude the output. Both are pinned to CPU 3 and give medians in µs.
* C++ times under about 1 µs are at the clock's resolution: read those ratios as orders of magnitude.
* Not like for like: `ode`'s C++ `gradient` is the closed form of the exact solution (0.0 µs, independent of the
  steps), so it has no ratio. `kmeans`'s C++ `dir` is the closed-form Newton step in one pass; NumLeanAD's is the
  assignment, the synthesized gradient and a counting pass.
* "Quiet" means pinned to one core with no other `lean` or `lake` running; the load average is given where it was
  recorded.
* The labels E9, E10, E13, E15, E16, E17 are the engine limits of `docs/design/engine-limits.md`.

## Validity through the shim (2026-11-05)

Machine not recorded. `Benchmarks/scripts/gradbench_run.py` with each eval's default arguments, against the
`tools/manual` binaries (`particle` and `saddle` against their `run.py` constants). Every evaluation valid. The
seconds are the wall time of the eval, which repeats each function for `--min-seconds 1`.

| eval | args | evaluations valid | failed | seconds |
|---|---|---:|---:|---:|
| hello | default | 8 | 0 | 0 |
| llsq | default | 22 | 0 | 23 |
| lse | default | 20 | 0 | 75 |
| det | default | 14 | 0 | 27 |
| ode | default | 18 | 0 | 22 |
| kmeans | default | 24 | 0 | 29 |
| gmm | default | 50 | 0 | 92 |
| lstm | default | 18 | 0 | 20 |
| ba | default | 28 | 0 | 35 |
| ht | --model big --variant simple | 24 | 0 | 134 |
| ht | --model big --variant complicated | 24 | 0 | 162 |
| ht | --model small --variant simple | 24 | 0 | 126 |
| ht | --model small --variant complicated | 24 | 0 | 154 |
| particle | default | 4 | 0 | 4 |
| saddle | default | 4 | 0 | 4 |

## Elaboration of the first synthesized gradients (2026-11-03 to 2026-11-04)

Machine not recorded. The gradients were then written as `(revFDeriv R f x).2 1 rewrite_by simp -zeta only [f,
revFDeriv_simproc, ops_simp]` under `assuming`; the code writes them with `∇!`. Elaboration: `lake env lean --profile` on the
eval's file (the `simp` time covers the `rewrite_by` of every definition of the file). Size: the `let` bindings of
`#print gradient`.

| eval | rules added for it | synthesized pullback (shape) | reference check | elaboration (simp) | size | commit |
|---|---|---|---|---:|---:|---|
| hello | `ops_simp` set (`conj x = x`, `a • b = a * b`, units) | `x + x` | ok, 2 files (`double`) | 18 ms whole file | 0 lets | |
| llsq | `getElem` (`x[i]`, proved: one-hot adjoint, `set` update), engine: lambda arguments as holes, `assuming` runs the conv under the let-bound instance, a throwing discharger is a failing one | two `Fin.foldl` tapes (sum over `n`, Horner over `m`); each `x[j]` read pulls back as `dx + (0).set j da`; `(sign t − horner)` computed twice (no `let` under the sum's binder) | ok, 12 files | 17 ms simp, 29 ms sym typeclass (whole file 0.15 s) | 44 `have`s (60 lines of `#print`) | 6c688e8 |
| lse | `Tensor.logSumExp` (`NumLeanAD/Rules/NumLean/LogSumExp.lean`, proved); `rclikeOfOps`; `one_smul` in `ops_simp` | `x.softmax` (the primal is `x.logSumExp`; the maximum's shift cancels in the rule) | ok, 3 files | 1.3 ms simp, 135 ms typeclass (whole file) | 0 lets (`x.softmax`) | dd3d70f |
| ode | `Tensor.ofFn` (pi form, the eval's one `sorry`: ofFn as a CLM with adjoint `dy ↦ (dy[i])ᵢ`, composed with the pre-existing sorry'd `pi_rule`); engine: instance copies from the conclusion's codomain (`Rule.hasCod`) | `dsimp` inlines `rk4Step`'s four stages (`k₄ ⊃ k₃ ⊃ k₂ ⊃ k₁`, no `let` under the fold's binder); the `s` steps taped by the fold; each `ofFn` pulled back entry by entry with one-hot adds | not finished: `OdeTest` stopped after 10.9 h, definition not committed | 155 ms simp (whole file; `revFDeriv_simproc` interpretation 0.7 s) | 213 `have`s (280 lines of `#print`) | |

The `ode` row is the form before `rk4Step` and `odeFun` became `autodiff` primitives: inlined into the fold's
binder, the four stages blew up, and a `Float64` check of that form ran 10.9 h and was stopped. With the primitives
(commit `90e277d`) the whole `NumLeanADGradBenchTests` build with the `ode` checks took 17 s.

## The primals, quiet (2026-11-04 08:41, commit `54fdbea`)

AMD Ryzen 9 9950X3D, `taskset -c 3`, nothing else running, load average 0.85 0.89 1.00. NumLean: `gradbench-time`,
50 reps after one warm-up. C++: `tools/manual` at GradBench `4bac478` through the protocol, `min_runs` 50. At this
commit only the gradients of `hello`, `llsq` and `lse` were served.

### NumLean (`gradbench-time`)

| eval | function | input | median µs | min µs | encode µs | output |
|---|---|---|---:|---:|---:|---|
| llsq | primal | llsq-n16-m4.json | 0.1 | 0.1 | 0.3 | `8.07621887` |
| llsq | gradient | llsq-n16-m4.json | 5.0 | 4.9 | 1.1 | `[13.296774` |
| llsq | primal | llsq-n16-m8.json | 0.2 | 0.2 | 0.3 | `14.7168561` |
| llsq | gradient | llsq-n16-m8.json | 9.2 | 9.1 | 1.8 | `[14.282217` |
| llsq | primal | llsq-n16-m16.json | 0.3 | 0.3 | 0.3 | `29.9021786` |
| llsq | gradient | llsq-n16-m16.json | 20.3 | 19.9 | 3.5 | `[12.105506` |
| llsq | primal | llsq-n64-m4.json | 0.4 | 0.3 | 0.3 | `47.7069957` |
| llsq | gradient | llsq-n64-m4.json | 18.1 | 17.9 | 1.1 | `[58.884021` |
| llsq | primal | llsq-n16-m32.json | 0.5 | 0.5 | 0.3 | `149.462478` |
| llsq | gradient | llsq-n16-m32.json | 53.8 | 53.4 | 6.8 | `[29.857639` |
| llsq | primal | llsq-n64-m8.json | 0.6 | 0.6 | 0.3 | `21.3245094` |
| llsq | gradient | llsq-n64-m8.json | 33.6 | 33.0 | 2.0 | `[27.020940` |
| llsq | primal | llsq-n16-m64.json | 1.0 | 1.0 | 0.3 | `508.648634` |
| llsq | gradient | llsq-n16-m64.json | 156.8 | 149.5 | 13.8 | `[47.478625` |
| llsq | primal | llsq-n64-m16.json | 1.0 | 1.0 | 0.3 | `101.330504` |
| llsq | gradient | llsq-n64-m16.json | 80.6 | 78.4 | 3.5 | `[79.989332` |
| llsq | primal | llsq-n16-m128.json | 2.2 | 2.2 | 0.3 | `1964.78680` |
| llsq | gradient | llsq-n16-m128.json | 515.7 | 511.7 | 27.6 | `[79.361789` |
| llsq | primal | llsq-n64-m32.json | 1.9 | 1.9 | 0.3 | `170.301453` |
| llsq | gradient | llsq-n64-m32.json | 216.5 | 214.5 | 7.0 | `[64.473733` |
| llsq | primal | llsq-n64-m64.json | 4.0 | 4.0 | 0.3 | `631.001377` |
| llsq | gradient | llsq-n64-m64.json | 603.1 | 598.5 | 13.6 | `[117.67083` |
| llsq | primal | llsq-n64-m128.json | 8.8 | 8.7 | 0.3 | `2256.21511` |
| llsq | gradient | llsq-n64-m128.json | 1954.6 | 1946.0 | 27.9 | `[101.80325` |
| lse | primal | lse-n4.json | 0.0 | 0.0 | 0.3 | `1.97531260` |
| lse | gradient | lse-n4.json | 0.0 | 0.0 | 0.9 | `[0.2855150` |
| lse | primal | lse-n16.json | 0.1 | 0.1 | 0.3 | `3.32358055` |
| lse | gradient | lse-n16.json | 0.1 | 0.1 | 3.6 | `[0.0522370` |
| lse | primal | lse-n128.json | 0.6 | 0.6 | 0.3 | `5.39697977` |
| lse | gradient | lse-n128.json | 1.0 | 1.0 | 28.8 | `[0.0088703` |
| ode | primal | ode-n4-s1.json | 0.1 | 0.1 | 1.0 | `[1.4437042` |
| ode | primal | ode-n16-s1.json | 0.2 | 0.2 | 1.7 | `[0.7432351` |
| ode | primal | ode-n4-s10.json | 0.8 | 0.7 | 0.9 | `[1.3438882` |
| ode | primal | ode-n16-s10.json | 1.3 | 1.3 | 3.9 | `[0.0950629` |
| det | primal | det-l2.json | 0.1 | 0.1 | 0.3 | `-0.1556621` |
| det | primal | det-l3.json | 0.3 | 0.3 | 0.3 | `0.19354080` |
| det | primal | det-l5.json | 6.3 | 6.2 | 0.3 | `0.01063789` |
| kmeans | cost | kmeans-k2-n8-d2.json | 0.3 | 0.2 | 0.3 | `1.48441502` |
| kmeans | cost | kmeans-k3-n16-d4.json | 0.9 | 0.9 | 0.3 | `5.69588473` |
| hello | square | hello-x1.0.json | 0.0 | 0.0 | 0.1 | `1` |
| hello | double | hello-x1.0.json | 0.0 | 0.0 | 0.1 | `2` |
| hello | square | hello-x3.5.json | 0.0 | 0.0 | 0.1 | `12.25` |
| hello | double | hello-x3.5.json | 0.0 | 0.0 | 0.1 | `7` |
| gmm | objective | gmm-d2-k5-n10.json | 2.4 | 2.3 | 0.4 | `-49.373687` |
| gmm | objective | gmm-d10-k5-n10.json | 15.4 | 15.3 | 0.4 | `-911.12005` |
| lstm | objective | lstm-l2-c4.json | 3.5 | 3.5 | 0.3 | `0.60607709` |
| lstm | objective | lstm-l2-c16.json | 16.9 | 16.9 | 0.3 | `0.79433407` |
| lstm | objective | lstm-l4-c16.json | 41.3 | 41.2 | 0.3 | `0.82853743` |
| ba | objective | ba-ba1.json | 8910.4 | 8888.6 | 1418.8 | `{"reproj_e` |
| ht | objective | ht-simple-small-hand1.json | 581.4 | 578.8 | 84.0 | `[0.1922433` |
| ht | objective | ht-complicated-small-hand1.json | 582.4 | 580.5 | 82.9 | `[-0.106894` |
| particle | rr | particle-w0.json | 5387.0 | 5069.5 | 0.3 | `0.20719187` |
| particle | ff | particle-w0.json | 5407.9 | 5109.8 | 0.3 | `0.20719187` |
| particle | fr | particle-w0.json | 5155.9 | 5105.8 | 0.3 | `0.20719187` |
| particle | rf | particle-w0.json | 5163.2 | 5117.1 | 0.3 | `0.20719187` |
| saddle | rr | saddle-s1.json | 1273.5 | 1263.7 | 1.1 | `[0.0000082` |
| saddle | ff | saddle-s1.json | 1274.2 | 1269.5 | 1.1 | `[0.0000082` |
| saddle | fr | saddle-s1.json | 1273.4 | 1270.2 | 1.1 | `[0.0000082` |
| saddle | rf | saddle-s1.json | 1273.6 | 1270.6 | 1.1 | `[0.0000082` |

### C++ (`gradbench_manual_time.py`)

| eval | input | function | median µs | min µs |
|---|---|---|---:|---:|
| llsq | llsq-n16-m4.json | primal | 0.1 | 0.1 |
| llsq | llsq-n16-m4.json | gradient | 0.1 | 0.1 |
| llsq | llsq-n16-m8.json | primal | 0.1 | 0.1 |
| llsq | llsq-n16-m8.json | gradient | 0.1 | 0.1 |
| llsq | llsq-n16-m16.json | primal | 0.1 | 0.1 |
| llsq | llsq-n16-m16.json | gradient | 0.2 | 0.2 |
| llsq | llsq-n64-m4.json | primal | 0.1 | 0.1 |
| llsq | llsq-n64-m4.json | gradient | 0.3 | 0.3 |
| llsq | llsq-n16-m32.json | primal | 0.2 | 0.2 |
| llsq | llsq-n16-m32.json | gradient | 0.4 | 0.4 |
| llsq | llsq-n64-m8.json | primal | 0.2 | 0.2 |
| llsq | llsq-n64-m8.json | gradient | 0.4 | 0.4 |
| llsq | llsq-n16-m64.json | primal | 0.6 | 0.5 |
| llsq | llsq-n16-m64.json | gradient | 1.0 | 1.0 |
| llsq | llsq-n64-m16.json | primal | 0.4 | 0.4 |
| llsq | llsq-n64-m16.json | gradient | 0.8 | 0.8 |
| llsq | llsq-n16-m128.json | primal | 1.2 | 1.1 |
| llsq | llsq-n16-m128.json | gradient | 2.3 | 2.3 |
| llsq | llsq-n64-m32.json | primal | 0.9 | 0.9 |
| llsq | llsq-n64-m32.json | gradient | 1.6 | 1.6 |
| llsq | llsq-n64-m64.json | primal | 2.1 | 2.1 |
| llsq | llsq-n64-m64.json | gradient | 4.0 | 4.0 |
| llsq | llsq-n64-m128.json | primal | 4.5 | 4.5 |
| llsq | llsq-n64-m128.json | gradient | 9.2 | 9.2 |
| lse | lse-n4.json | primal | 0.1 | 0.0 |
| lse | lse-n4.json | gradient | 0.0 | 0.0 |
| lse | lse-n16.json | primal | 0.1 | 0.1 |
| lse | lse-n16.json | gradient | 0.1 | 0.1 |
| lse | lse-n128.json | primal | 0.6 | 0.6 |
| lse | lse-n128.json | gradient | 0.4 | 0.4 |
| ode | ode-n4-s1.json | primal | 0.1 | 0.1 |
| ode | ode-n4-s1.json | gradient | 0.0 | 0.0 |
| ode | ode-n16-s1.json | primal | 0.1 | 0.1 |
| ode | ode-n16-s1.json | gradient | 0.0 | 0.0 |
| ode | ode-n4-s10.json | primal | 0.3 | 0.3 |
| ode | ode-n4-s10.json | gradient | 0.0 | 0.0 |
| ode | ode-n16-s10.json | primal | 0.4 | 0.4 |
| ode | ode-n16-s10.json | gradient | 0.0 | 0.0 |
| det | det-l2.json | primal | 0.0 | 0.0 |
| det | det-l2.json | gradient | 0.1 | 0.0 |
| det | det-l3.json | primal | 0.1 | 0.1 |
| det | det-l3.json | gradient | 0.1 | 0.1 |
| det | det-l5.json | primal | 0.5 | 0.5 |
| det | det-l5.json | gradient | 2.7 | 2.7 |
| kmeans | kmeans-k2-n8-d2.json | cost | 0.0 | 0.0 |
| kmeans | kmeans-k2-n8-d2.json | dir | 0.1 | 0.1 |
| kmeans | kmeans-k3-n16-d4.json | cost | 0.1 | 0.1 |
| kmeans | kmeans-k3-n16-d4.json | dir | 0.1 | 0.1 |
| hello | hello-x1.0.json | square | 0.0 | 0.0 |
| hello | hello-x1.0.json | double | 0.0 | 0.0 |
| hello | hello-x3.5.json | square | 0.0 | 0.0 |
| hello | hello-x3.5.json | double | 0.0 | 0.0 |
| gmm | gmm-d2-k5-n10.json | objective | 0.6 | 0.6 |
| gmm | gmm-d2-k5-n10.json | jacobian | 1.0 | 1.0 |
| gmm | gmm-d10-k5-n10.json | objective | 2.6 | 2.6 |
| gmm | gmm-d10-k5-n10.json | jacobian | 4.2 | 4.2 |
| lstm | lstm-l2-c4.json | objective | 1.4 | 1.4 |
| lstm | lstm-l2-c4.json | jacobian | 6.6 | 6.4 |
| lstm | lstm-l2-c16.json | objective | 6.9 | 6.9 |
| lstm | lstm-l2-c16.json | jacobian | 34.8 | 34.5 |
| lstm | lstm-l4-c16.json | objective | 13.1 | 13.0 |
| lstm | lstm-l4-c16.json | jacobian | 116.1 | 115.5 |
| ba | ba-ba1.json | objective | 613.3 | 606.8 |
| ba | ba-ba1.json | jacobian | 4018.9 | 4006.7 |
| ht | ht-simple-small-hand1.json | objective | 59.8 | 58.5 |
| ht | ht-simple-small-hand1.json | jacobian | 245.9 | 240.5 |
| ht | ht-complicated-small-hand1.json | objective | 57.8 | 57.6 |
| ht | ht-complicated-small-hand1.json | jacobian | 250.8 | 249.0 |

### Reading

The primals cost 2–15× the C++, most where the code reads tensors with pair indices (`A[i, j]`) in inner loops
(`det`, `kmeans`, `ba`, `ht`); the microbenchmark below attributes it. The `llsq` gradient (1955 µs at n64 m128) is
the AD side: each `x[j]` read inside the folds was `getElem` on the fold's pair `xa : X × A`, not at the engine's
variable, so it went through `comp` with the plain rule of `getElem`: a one-hot `(0).set j dr` per read added into
`dx.1`, `O(m)` per read and `O(m²)` per Horner pass. The `lse` gradient (`x.softmax`, 1.0 µs at n128 against the C++'s
0.4) is within 2.5× once the encoding is timed apart.

### NumLean per-element cost (`microbench`)

The same session (same time and load average; AMD Ryzen 9 9950X3D). `lake build microbench && taskset -c 3
.lake/build/bin/microbench` (`Benchmarks/NumLeanADMicroBench.lean`): `Tensor` at `Float64` against raw `FloatArray`
loops, 20 reps after one warm-up. "ok": the tensor result's sum equals the raw loop's bit for bit. `for` loops have a
boxed `Nat` counter; the `USize` rows are the C-like baseline.

| case | elements | median µs | min µs | ns/elem | check |
|---|---:|---:|---:|---:|---|
| 1 ofFn product `Fin n × Fin m` 64×64 | 4096 | 9.8 | 9.8 | 2.40 | 16773.120000 ok |
| 2 ofFn flat `Fin (n * m)` 64×64 | 4096 | 2.2 | 2.2 | 0.55 | 16773.120000 ok |
| 3 raw FloatArray push loop, `for` 64×64 | 4096 | 5.2 | 5.2 | 1.28 | 16773.120000 ok |
| 3u raw FloatArray push loop, USize 64×64 | 4096 | 5.2 | 5.2 | 1.28 | 16773.120000 ok |
| 4 getElem sum, pair index 64×64 | 4096 | 9.0 | 9.0 | 2.21 | 8386.560000 ok |
| 5 getElem sum, flat index 64×64 | 4096 | 2.2 | 2.2 | 0.55 | 8386.560000 ok |
| 6 raw FloatArray sum loop, `for` 64×64 | 4096 | 2.2 | 2.2 | 0.55 | 8386.560000 ok |
| 6u raw FloatArray sum loop, USize 64×64 | 4096 | 1.5 | 1.5 | 0.37 | 8386.560000 ok |
| 1 ofFn product `Fin n × Fin m` 512×512 | 262144 | 636.8 | 632.2 | 2.43 | 68719214.592000 ok |
| 2 ofFn flat `Fin (n * m)` 512×512 | 262144 | 129.2 | 126.3 | 0.49 | 68719214.592000 ok |
| 3 raw FloatArray push loop, `for` 512×512 | 262144 | 340.2 | 334.2 | 1.30 | 68719214.592000 ok |
| 3u raw FloatArray push loop, USize 512×512 | 262144 | 340.6 | 338.2 | 1.30 | 68719214.592000 ok |
| 4 getElem sum, pair index 512×512 | 262144 | 574.9 | 570.5 | 2.19 | 34359607.296000 ok |
| 5 getElem sum, flat index 512×512 | 262144 | 142.3 | 142.2 | 0.54 | 34359607.296000 ok |
| 6 raw FloatArray sum loop, `for` 512×512 | 262144 | 145.6 | 144.2 | 0.56 | 34359607.296000 ok |
| 6u raw FloatArray sum loop, USize 512×512 | 262144 | 94.8 | 94.8 | 0.36 | 34359607.296000 ok |
| 7a kmeans ofFn temporary + dot n=1024 d=16 k=8 | 131072 | 286.1 | 281.6 | 2.18 | 11591395.311616 ≈ (rel 0.00e-16) |
| 7b kmeans fused Fin.foldl getElem n=1024 d=16 k=8 | 131072 | 259.2 | 257.8 | 1.98 | 11591395.311616 ok |
| 7c kmeans raw FloatArray triple loop, `for` n=1024 d=16 k=8 | 131072 | 306.2 | 298.2 | 2.34 | 11591395.311616 ok |
| 7cu kmeans raw FloatArray triple loop, USize n=1024 d=16 k=8 | 131072 | 38.7 | 38.5 | 0.30 | 11591395.311616 ok |

A product index costs 4× a flat index in both `Tensor.ofFn` and `getElem`: `IndexType.instProd`'s `toFin` and
`fromFin` ran in boxed `Nat` (`usize_to_nat`, `nat_div`, `nat_mod`, `nat_mul`, `nat_add`, `unbox` per element).
`Fin.foldl`'s counter is a boxed `Nat` (1.5× a `USize` loop), and an `ofFn` temporary costs about 12% over the fused
loop. Flat-index code runs within 1.5× of a raw `USize` loop.

## The `llsq` restriction step, the `ode` gradient, `for_all_fast` (2026-11-04, 09:56 to 11:51)

Machine not recorded; quiet, `taskset -c 3`, 50 reps.

**The restriction step** (commit `34c19ce`, timed at `3afc948`, 09:56): `HasRevFDerivUpdate.restrict.Prod.fst`/`snd`,
and `tryRule` applying a simple rule at a projection chain of the variable, make every `x[j]` read in `llsq`'s
gradient one `dx.set j (dx[j] + dr)`. Gradient at n64 m128: 1955 → 479 µs (C++ 9.2, ratio 52); n16 m4: 5.0 → 2.9 µs
(C++ 0.1, ratio 29). At n16: m4 2.9, m8 4.7, m16 9.3, m32 24.7, m64 55.8, m128 118.8 µs, linear in `m`. The remaining
factor over the C++ was the closure form of the reverse `Fin.foldl` rule: one closure per iteration of each fold (`m`
per Horner pass, `n` outer), each a heap allocation, where the C++ runs two loops over scalars.

**The `ode` gradient** (commit `90e277d`, 11:26): `autodiff rk4Step in x y` and `autodiff odeFun in x y`, so that the
fold's body is one `rk4Step.revDeriv` call per step with the four stages shared inside it.

| input | gradient µs | primal µs |
|---|---:|---:|
| n4 s1 | 0.5 | 0.1 |
| n16 s1 | 0.7 | 0.3 |
| n4 s10 | 3.7 | 1.1 |
| n16 s10 | 6.1 | 1.8 |

The primal at n16 s10 was 1.3 µs before `rk4Step` was written with tensor sums and scalings (`y + (h/2) • k`) for
`autodiff`; the C++ primal is 0.4 µs (ratio 4.5). Entrywise `ofFn` stages met E10, and a division by `2` met E9.

**`for_all_fast`** (commit `0e87ee0`, 11:51): the primals' loops rewritten from `Fin.foldl` to NumLean's
`for_all_fast` (`sum`, Horner, `kmeans`, `ht`, `det`, and `lstm` with two `mut`s as `MProd`), with rules for
`ForAllIn'.forAllIn'` through `forAllInAcc`; reference outputs bit-identical. Run time unchanged within noise:

| row | before µs | after µs |
|---|---:|---:|
| `det` primal l5 | 6.3 | 5.5 |
| `llsq` gradient n64 m128 | 479 | 474 |
| `llsq` primal n64 m128 | 8.6 | 8.6 |
| `gmm` objective d10 | 15.4 | 15.4 |
| `lstm` objective l4 c16 | 41.3 | 41.1 |
| `kmeans` cost k3 | 0.9 | 0.9 |
| `ht` objective | 582 | 598 |

The counter's boxed `Nat` is not what these loops pay for; the pair-index reads inside the bodies are.
`for_all_fast` is the primals' loop as NumLean's intended surface (unboxed multi-variable state), not as a speed-up.

## After the `ad/ba-ht` merge and the `ofFn` sweep (2026-11-04 18:25, commit `45275eb`)

Machine not recorded. Replaces the rows of 08:41 for these inputs. `gradbench-time --reps 50`, CPU 3, no other `lean`
or `lake`, load average 0.36 1.16 0.96 at the start and 0.46 1.16 0.96 at the end; C++ `gradbench_manual_time.py
--reps 50` in the same session.

| eval | function | input | NumLean µs | C++ µs | ratio |
|---|---|---|---:|---:|---:|
| llsq | primal | llsq-n16-m4 | 0.1 | 0.1 | 1.0 |
| llsq | gradient | llsq-n16-m4 | 2.9 | 0.1 | 29.0 |
| llsq | primal | llsq-n64-m128 | 8.8 | 4.5 | 2.0 |
| llsq | gradient | llsq-n64-m128 | 506.3 | 9.2 | 55.0 |
| lse | primal | lse-n128 | 0.6 | 0.6 | 1.0 |
| lse | gradient | lse-n128 | 1.0 | 0.4 | 2.5 |
| ode | primal | ode-n4-s10 | 1.0 | 0.3 | 3.3 |
| ode | gradient | ode-n4-s10 | 11.0 | 0.0 | — |
| ode | primal | ode-n16-s10 | 1.9 | 0.4 | 4.7 |
| ode | gradient | ode-n16-s10 | 35.1 | 0.0 | — |
| det | primal | det-l5 | 4.4 | 0.6 | 7.3 |
| det | gradient | det-l5 | 39.0 | 2.7 | 14.4 |
| kmeans | cost | kmeans-k3-n16-d4 | 0.9 | 0.1 | 9.0 |
| kmeans | dir | kmeans-k3-n16-d4 | 4.6 | 0.1 | 46.0 |
| gmm | objective | gmm-d10-k5-n10 | 15.3 | 2.6 | 5.9 |
| gmm | jacobian | gmm-d10-k5-n10 | 192.0 | 4.2 | 45.7 |
| lstm | objective | lstm-l4-c16 | 41.8 | 13.0 | 3.2 |
| lstm | jacobian | lstm-l4-c16 | 377.3 | 116.2 | 3.2 |
| ba | objective | ba-ba1 | 8121.9 | 613.0 | 13.2 |
| ba | jacobian | ba-ba1 | 65349.4 | 4015.6 | 16.3 |
| ht | objective | ht-simple-small-hand1 | 254.7 | 59.6 | 4.3 |
| ht | jacobian | ht-simple-small-hand1 | 18292.8 | 248.8 | 73.5 |
| ht | objective | ht-complicated-small-hand1 | 272.5 | 58.2 | 4.7 |
| ht | jacobian | ht-complicated-small-hand1 | 23837.9 | 245.6 | 97.1 |

### A regression from E15's stored pairs

The reference checks cannot see it: the results are unchanged. `gradbench-time --inputs ode,kmeans,gmm,lstm --reps
50`, CPU 3, each commit built and then timed (load average 0.67 to 1.43 at the start of each, higher than above
because of the build just before), µs:

| commit | ode n16 s10 | kmeans k3 n16 d4 dir | gmm d10 jacobian | lstm l4 c16 jacobian |
|---|---:|---:|---:|---:|
| before E16 (5c4e00c) | 6.1 | 3.1 | 274.4 | 235.2 |
| E16 (97e3e9e) | 5.9 | 3.1 | 271.0 | 144.9 |
| E17 (10a4a5d) | 6.0 | 2.6 | 266.8 | 139.6 |
| tape form (e1b3c3b) | 5.9 | 2.6 | 268.3 | 140.0 |
| `ad/ba-ht` merged, sweep (45275eb) | 34.2 | 4.6 | 194.5 | 373.0 |

E16 gives `lstm` 1.6× and E17 gives `kmeans` 1.2×. E15 (the `ofFn` pullback storing each entry's pair instead of
recomputing it) gives `gmm` 1.4× but costs `ode` 5.7×, `lstm` 2.7× and `kmeans` 1.8×: every `ofFn` entry allocates a
closure into a `Vector`, which pays only when the entry's forward pass is expensive. The attribution to E15 rests on
the printed `odeFun.revDeriv`, the pinned `sqDist` change, and the sweep not touching these evals; E15 was not timed
alone. It also explains `tapebench`'s `ode` row below, where the tape form wins 5×: the closure form got slower, the
tape form did not.

### `tapebench` (same commit, 50 reps)

`lake build tapebench && taskset -c 3 .lake/build/bin/tapebench` (`Benchmarks/NumLeanADTapeBench.lean`): the
gradient the engine emitted (closure form) against hand-written tape forms
(`Tests/NumLeanADNumLeanTests/Tape*.lean`); `variant` is the second tape form of a row, `tape2` (`lstm`) the dense
tape with the closure form's two passes through the layers.

```
Tape form against closure form at Float64 (`tapebench`), 50 reps after one warm-up, load average 0.76 1.35 1.01

| eval | input | closure med | min µs | tape med | min µs | closure/tape | variant med | min µs | closure/variant | closure again med | min µs | max |tape − closure| |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| llsq | llsq-n16-m4.json | 2.59 | 2.56 | 0.34 | 0.30 | 7.62 | 0.93 | 0.88 | 2.78 | 2.60 | 2.56 | 0.000000 |
| llsq | llsq-n16-m8.json | 4.40 | 4.36 | 0.41 | 0.39 | 10.73 | 1.08 | 1.04 | 4.07 | 4.39 | 4.36 | 0.000000 |
| llsq | llsq-n16-m16.json | 8.71 | 8.58 | 0.58 | 0.56 | 15.02 | 1.45 | 1.41 | 6.01 | 8.78 | 8.62 | 0.000000 |
| llsq | llsq-n16-m32.json | 24.00 | 23.93 | 0.98 | 0.96 | 24.49 | 2.41 | 2.37 | 9.96 | 24.04 | 23.99 | 0.000000 |
| llsq | llsq-n16-m64.json | 54.14 | 53.93 | 1.85 | 1.83 | 29.26 | 3.92 | 3.88 | 13.81 | 54.11 | 53.94 | 0.000000 |
| llsq | llsq-n16-m128.json | 114.98 | 114.37 | 3.96 | 3.95 | 29.04 | 7.66 | 7.62 | 15.01 | 115.00 | 114.22 | 0.000000 |
| llsq | llsq-n64-m4.json | 10.92 | 10.84 | 1.12 | 1.08 | 9.75 | 3.40 | 3.35 | 3.21 | 10.94 | 10.80 | 0.000000 |
| llsq | llsq-n64-m8.json | 18.17 | 18.02 | 1.41 | 1.40 | 12.89 | 4.09 | 4.02 | 4.44 | 18.21 | 18.13 | 0.000000 |
| llsq | llsq-n64-m16.json | 36.96 | 36.30 | 2.18 | 2.13 | 16.95 | 5.80 | 5.73 | 6.37 | 36.91 | 36.43 | 0.000000 |
| llsq | llsq-n64-m32.json | 98.90 | 98.33 | 3.72 | 3.69 | 26.59 | 8.74 | 8.67 | 11.32 | 98.53 | 98.04 | 0.000000 |
| llsq | llsq-n64-m64.json | 224.78 | 223.97 | 7.14 | 7.11 | 31.48 | 16.42 | 16.23 | 13.69 | 224.27 | 223.90 | 0.000000 |
| llsq | llsq-n64-m128.json | 472.87 | 470.85 | 15.44 | 15.35 | 30.63 | 29.94 | 29.83 | 15.79 | 474.41 | 472.46 | 0.000000 |
| ode | ode-n4-s1.json | 1.17 | 1.09 | 0.49 | 0.47 | 2.39 | — | — | 1.16 | 1.07 | 0.000000 |
| ode | ode-n4-s10.json | 10.76 | 10.47 | 3.97 | 3.91 | 2.71 | — | — | 10.81 | 10.50 | 0.000000 |
| ode | ode-n16-s1.json | 3.49 | 3.34 | 0.76 | 0.72 | 4.59 | — | — | 3.48 | 3.31 | 0.000000 |
| ode | ode-n16-s10.json | 34.38 | 34.04 | 6.55 | 6.47 | 5.25 | — | — | 34.48 | 34.26 | 0.000000 |
| kmeans | kmeans-k2-n8-d2.json | 1.55 | 1.49 | 0.98 | 0.94 | 1.58 | 0.95 | 0.91 | 1.63 | 1.54 | 1.50 | 0.000000 |
| kmeans | kmeans-k3-n16-d4.json | 4.37 | 4.33 | 2.52 | 2.44 | 1.73 | 2.46 | 2.41 | 1.78 | 4.30 | 4.25 | 0.000000 |
| lse | lse-n4.json | 0.06 | 0.05 | 0.10 | 0.09 | 0.60 | — | — | 0.06 | 0.05 | 0.000000 |
| lse | lse-n16.json | 0.14 | 0.14 | 0.24 | 0.23 | 0.58 | — | — | 0.14 | 0.14 | 0.000000 |
| lse | lse-n128.json | 0.96 | 0.96 | 1.61 | 1.61 | 0.60 | — | — | 0.96 | 0.95 | 0.000000 |
| gmm | gmm-d2-k5-n10.json | 28.59 | 28.30 | 13.01 | 12.80 | 2.20 | 12.26 | 12.04 | 2.33 | 28.64 | 28.32 | 0.000000 |
| gmm | gmm-d10-k5-n10.json | 189.51 | 188.02 | 55.92 | 55.29 | 3.39 | 56.46 | 53.88 | 3.36 | 188.29 | 187.33 | 0.000000 |
| lstm | lstm-l2-c4.json | 30.47 | 30.21 | 16.63 | 16.40 | 1.83 | 14.13 | 13.98 | 2.16 | tape2: 24.18 | 23.87 (1.26) | 0.000000 |
| lstm | lstm-l2-c16.json | 145.81 | 145.15 | 80.71 | 80.22 | 1.81 | 67.86 | 66.77 | 2.15 | tape2: 117.58 | 115.96 (1.24) | 0.000000 |
| lstm | lstm-l4-c16.json | 363.14 | 360.05 | 177.65 | 176.72 | 2.04 | 154.43 | 153.53 | 2.35 | tape2: 268.95 | 267.03 (1.35) | 0.000000 |
```

## Recompute by default, `gmm` opting in (2026-11-04 18:35, commit `fd083e3`)

Machine not recorded. Replaces the 45275eb rows above, which stay as the record of the regression. The stored rules
of E15 are opt-in from this commit (the working tree that became `fd083e3`, timed before its comment-only edits).
`gradbench-time --reps 50` and `tapebench`, CPU 3, no other `lean` or `lake`, load average 0.74 1.49 1.26 at the
start and 0.78 1.48 1.26 at the end. C++ values from the 45275eb run (unchanged binaries).

| eval | function | input | NumLean µs | C++ µs | ratio |
|---|---|---|---:|---:|---:|
| llsq | primal | llsq-n16-m4 | 0.1 | 0.1 | 1.0 |
| llsq | gradient | llsq-n16-m4 | 2.9 | 0.1 | 29.0 |
| llsq | primal | llsq-n64-m128 | 8.5 | 4.5 | 1.9 |
| llsq | gradient | llsq-n64-m128 | 477.9 | 9.2 | 51.9 |
| lse | primal | lse-n128 | 0.6 | 0.6 | 1.0 |
| lse | gradient | lse-n128 | 1.0 | 0.4 | 2.5 |
| ode | primal | ode-n4-s10 | 1.0 | 0.3 | 3.3 |
| ode | gradient | ode-n4-s10 | 3.5 | 0.0 | — |
| ode | primal | ode-n16-s10 | 1.8 | 0.4 | 4.5 |
| ode | gradient | ode-n16-s10 | 6.0 | 0.0 | — |
| det | primal | det-l5 | 4.4 | 0.6 | 7.3 |
| det | gradient | det-l5 | 20.5 | 2.7 | 7.6 |
| kmeans | cost | kmeans-k3-n16-d4 | 0.9 | 0.1 | 9.0 |
| kmeans | dir | kmeans-k3-n16-d4 | 2.7 | 0.1 | 27.0 |
| gmm | objective | gmm-d10-k5-n10 | 15.3 | 2.6 | 5.9 |
| gmm | jacobian | gmm-d10-k5-n10 | 188.1 | 4.2 | 44.8 |
| lstm | objective | lstm-l4-c16 | 42.2 | 13.0 | 3.2 |
| lstm | jacobian | lstm-l4-c16 | 140.9 | 116.2 | 1.2 |
| ba | objective | ba-ba1 | 8143.6 | 613.0 | 13.3 |
| ba | jacobian | ba-ba1 | 42860.7 | 4015.6 | 10.7 |
| ht | objective | ht-simple-small-hand1 | 256.1 | 59.6 | 4.3 |
| ht | jacobian | ht-simple-small-hand1 | 18441.9 | 248.8 | 74.1 |
| ht | objective | ht-complicated-small-hand1 | 274.3 | 58.2 | 4.7 |
| ht | jacobian | ht-complicated-small-hand1 | 23884.8 | 245.6 | 97.3 |

Against the 45275eb column: `ode` n16 s10 35.1 → 6.0, `lstm` l4 c16 377 → 141, `kmeans` k3 4.6 → 2.7, `det` l5 39.0
→ 20.5, `ba` Jacobian 65349 → 42861, `llsq` n64 m128 506 → 478; `gmm` d10 192 → 188 and `ht` (forward mode)
unchanged within noise. `ht`'s Jacobian at 74–97× the C++ was the largest gap.

### `tapebench` (same run)

```
Tape form against closure form at Float64 (`tapebench`), 50 reps after one warm-up, load average 0.78 1.48 1.26

| eval | input | closure med | min µs | tape med | min µs | closure/tape | variant med | min µs | closure/variant | closure again med | min µs | max |tape − closure| |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| llsq | llsq-n16-m4.json | 2.59 | 2.52 | 0.33 | 0.31 | 7.85 | 0.92 | 0.87 | 2.82 | 2.57 | 2.52 | 0.000000 |
| llsq | llsq-n16-m8.json | 4.56 | 4.49 | 0.42 | 0.39 | 10.86 | 1.09 | 1.03 | 4.18 | 4.57 | 4.49 | 0.000000 |
| llsq | llsq-n16-m16.json | 8.94 | 8.79 | 0.60 | 0.58 | 14.90 | 1.47 | 1.42 | 6.08 | 8.94 | 8.83 | 0.000000 |
| llsq | llsq-n16-m32.json | 24.67 | 24.52 | 0.99 | 0.97 | 24.92 | 2.42 | 2.39 | 10.19 | 24.66 | 24.58 | 0.000000 |
| llsq | llsq-n16-m64.json | 55.04 | 54.77 | 1.87 | 1.86 | 29.43 | 4.04 | 3.99 | 13.62 | 55.01 | 54.86 | 0.000000 |
| llsq | llsq-n16-m128.json | 116.45 | 116.06 | 4.05 | 4.02 | 28.75 | 8.31 | 8.29 | 14.01 | 116.43 | 115.93 | 0.000000 |
| llsq | llsq-n64-m4.json | 11.19 | 11.10 | 1.14 | 1.08 | 9.82 | 3.32 | 3.28 | 3.37 | 11.22 | 11.11 | 0.000000 |
| llsq | llsq-n64-m8.json | 18.94 | 18.82 | 1.41 | 1.38 | 13.43 | 4.07 | 4.00 | 4.65 | 19.01 | 18.84 | 0.000000 |
| llsq | llsq-n64-m16.json | 37.98 | 37.39 | 2.18 | 2.14 | 17.42 | 5.50 | 5.43 | 6.91 | 38.23 | 37.63 | 0.000000 |
| llsq | llsq-n64-m32.json | 101.08 | 100.53 | 3.72 | 3.69 | 27.17 | 8.60 | 8.50 | 11.75 | 100.91 | 100.61 | 0.000000 |
| llsq | llsq-n64-m64.json | 228.99 | 228.25 | 7.15 | 7.11 | 32.03 | 16.88 | 16.78 | 13.57 | 228.56 | 227.58 | 0.000000 |
| llsq | llsq-n64-m128.json | 478.45 | 476.12 | 15.67 | 15.63 | 30.53 | 30.11 | 29.97 | 15.89 | 478.65 | 476.54 | 0.000000 |
| ode | ode-n4-s1.json | 0.41 | 0.36 | 0.51 | 0.49 | 0.80 | — | — | 0.40 | 0.36 | 0.000000 |
| ode | ode-n4-s10.json | 3.39 | 3.26 | 4.08 | 4.03 | 0.83 | — | — | 3.37 | 3.29 | 0.000000 |
| ode | ode-n16-s1.json | 0.68 | 0.63 | 0.85 | 0.80 | 0.80 | — | — | 0.67 | 0.61 | 0.000000 |
| ode | ode-n16-s10.json | 5.96 | 5.73 | 6.94 | 6.84 | 0.86 | — | — | 5.78 | 5.52 | 0.000000 |
| kmeans | kmeans-k2-n8-d2.json | 1.04 | 1.01 | 0.99 | 0.95 | 1.05 | 0.98 | 0.93 | 1.06 | 1.04 | 1.01 | 0.000000 |
| kmeans | kmeans-k3-n16-d4.json | 2.57 | 2.51 | 2.56 | 2.51 | 1.00 | 2.53 | 2.48 | 1.02 | 2.55 | 2.51 | 0.000000 |
| lse | lse-n4.json | 0.06 | 0.05 | 0.10 | 0.09 | 0.60 | — | — | 0.06 | 0.05 | 0.000000 |
| lse | lse-n16.json | 0.16 | 0.15 | 0.25 | 0.24 | 0.64 | — | — | 0.16 | 0.15 | 0.000000 |
| lse | lse-n128.json | 1.05 | 1.03 | 1.73 | 1.72 | 0.61 | — | — | 1.04 | 1.04 | 0.000000 |
| gmm | gmm-d2-k5-n10.json | 28.53 | 28.15 | 13.19 | 13.05 | 2.16 | 12.35 | 12.26 | 2.31 | 28.63 | 28.16 | 0.000000 |
| gmm | gmm-d10-k5-n10.json | 200.58 | 199.10 | 57.58 | 57.39 | 3.48 | 58.41 | 55.97 | 3.43 | 200.38 | 198.01 | 0.000000 |
| lstm | lstm-l2-c4.json | 11.96 | 11.89 | 17.12 | 16.86 | 0.70 | 14.61 | 14.33 | 0.82 | tape2: 25.45 | 24.49 (0.47) | 0.000000 |
| lstm | lstm-l2-c16.json | 57.53 | 57.14 | 82.58 | 81.33 | 0.70 | 69.28 | 68.51 | 0.83 | tape2: 121.16 | 119.35 (0.47) | 0.000000 |
| lstm | lstm-l4-c16.json | 140.22 | 139.40 | 181.93 | 180.28 | 0.77 | 161.41 | 158.90 | 0.87 | tape2: 280.22 | 278.24 (0.50) | 0.000000 |
```

## The tape form through the engine (2026-11-05, branch `ad/tape-folds`)

Machine not recorded. The binaries of `fd083e3` ("before") and of the branch interleaved, three rounds of 50 reps each
on CPU 3, load average under 1.5, the median of the three medians, µs. Gradients not listed moved under 3%. `particle`
showed 5–7% against the previous day's baseline but under 3% interleaved, so comparing across days has about that much
noise.

| gradient | before | after | factor | hand-written tape |
|---|---:|---:|---:|---:|
| `llsq` n16 m128 | 118.8 | 70.5 | 0.59 | |
| `llsq` n64 m128 | 482 | 299 | 0.62 | |
| `gmm` d2 | 28.9 | 18.3 | 0.63 | 13 |
| `gmm` d10 | 192 | 96.2 | 0.50 | 58 |

The `llsq` rows are the closure form (`Llsq.gradientClosure`, defined in
`Tests/NumLeanADNumLeanTests/TapeEngine.lean`), improved by the `let`s under binders. `llsq`'s `gradient` is served
in tape form from this branch on (three rounds, medians): n16 m4 0.7 µs (was 2.7), n16 m128 7.4 (was 118.8), n64 m128
29.1 (was 482). That is 16× at the largest input and 3.2× the C++ (9.2 µs; it was 52×); the hand-written
`gradientTape` is 15.5 µs, so the engine's tape form is 1.9× of it.

Tried and not kept, each measured: `det` in tape form, l5 20.5 → 25.5 µs; `lstm` keeping its `let`s, +3%. `lstm`'s
`stepBody` taking `((W, E), s)` as one tuple (the loop's packed variable, so that its pullback accumulates in place):
about 1%.

The branch's head (`7739c61`) against `fd083e3`, quiet, interleaved, three rounds of 50, every gradient over 1 µs.
Moved: `llsq` n64 m128 481 → 28.6, `gmm` d10 191 → 98, `gmm` d2 28.8 → 18.5, `kmeans` k2 1.2 → 1.1 and k3 2.7 → 2.6
(near the printed resolution). Within 3%: `ode`, `det`, `lstm`, `ba`, `ht`, `saddle`, and `particle` (one of its four
functions, `fr`, at 1.03).

## Idiomatic programs (2026-11-05, branch `ad/gradbench-pass`)

Machine not recorded; not quiet (load average about 2, a browser and an editor running): read within about 3%. Every
benchmark became a primal with `@[autodiff …]` annotations; `det` and `particle` differentiate a recursion. CPU 3,
30–50 reps, against the last quiet column (`fd083e3` and the `ad/tape-folds` rows):

| function | input | before µs | after µs | C++ µs | after / C++ | why |
|---|---|---:|---:|---:|---:|---|
| `ba` objective | ba1 | 8144 | 4549 | 613 | 7.4 | one projection per observation |
| `ba` jacobian | ba1 | 42861 | 44386 | 4016 | 11.1 | within the noise of the load |
| `det` gradient | l5 | 20.5 | 20.8 | 2.7 | 7.7 | the recursion instead of unrolling costs nothing |
| `lse` gradient | n128 | 1.0 | 1.6 | 0.4 | 4.0 | worse: the program computed the primal the gradient drops |
| `llsq` gradient | n64 m128 | 29.1 | 28.6 | 9.2 | 3.1 | |
| `gmm` jacobian | d10 | 96.2 | 96.3 | 4.2 | 22.9 | |
| `lstm` jacobian | l4 c16 | 140.9 | 142.5 | 116.2 | 1.2 | |
| `ht` jacobian | simple, small | 18442 | 18182 | 249 | 73.0 | |

`saddle` and `particle`, the binaries interleaved, µs. A first rewrite was about 2× slower than the code before it:
its value ran the primal twice, and each gradient decided again what the value had already decided. In the fix, the
solver's objective returns what it decided (the steps before the crossing, the inner maximiser) and the gradient is
taken at that.

| function | code before | first rewrite | fixed |
|---|---:|---:|---:|
| `saddle` rr | 2956 | 5576 | 2817 |
| `saddle` ff | 3906 | 6781 | 3400 |
| `particle` rr | 9050 | 16656 | 11015 |
| `particle` ff | 6500 | 13770 | 7870 |

`particle` stayed about 20% over the hand-written derivative driver it replaced (not investigated: the recursion's
closure per level is a candidate). The later runs, from 2026-11-06, are in `docs/performance/primals.md`.

## The fast primals on `main`, at GradBench's default sizes (2026-12-09, indicative)

12th Gen Intel Core i7-1280P, **loaded** (load average 17–28 on 20 threads: other jobs ran), so the ratios are
indicative, not quiet results. Commit `855290b` (Lean v4.37.0-rc2, NumLean `07e8dc8e`; the bone transforms of `ht`
were then still written out, before `batchMatMul`). The old tool and `tools/manual` are the minima of a
`gradbench repo run` of both tools in Docker (the old tool at `b2d710f`); the new tool is
`gradbench_replay.py --runs 5 --cpu 7` on the same `evaluate` messages, minimum. Ratios per evaluation, the range
over the eval's inputs:

| eval | function | inputs | old ÷ C++ | new ÷ C++ | old ÷ new |
|---|---|---:|---:|---:|---:|
| gmm | objective | 25 | 0.9–17.5 | 0.2–6.7 | 1.4–14.8 |
| gmm | jacobian | 25 | 3.4–36.7 | 0.4–17.3 | 1.6–11.7 |
| ht | objective | 12 | 1.4–52.0 | 0.3–2.2 | 1.3–50.5 |
| ht | jacobian | 12 | 14.4–318.4 | 0.9–7.0 | 2.5–343.2 |
| kmeans | cost | 12 | 1.7–7.6 | 0.6–1.4 | 2.8–10.0 |
| kmeans | dir | 12 | 2.5–12.3 | 0.8–3.4 | 2.0–9.2 |
| ba | objective | 14 | 0.8–3.0 | 0.3–1.1 | 1.9–3.3 |
| ba | jacobian | 14 | 0.8–3.4 | 0.8–3.4 | 0.8–1.2 |

Where the new tool is still slower than the C++: `gmm` at `d = 2` (objective 4–7×, Jacobian 12–17×: the `O(n k d)`
part and the log-sum-exp per point dominate when the product is small), `ht`'s Jacobian at the small inputs (2–7×),
`kmeans`'s `dir` at `k = 10` (2–4×), and `ba`'s Jacobian (2–3×, unchanged: the engine's pullback per observation).
The `ht` row includes `hand1`–`hand4`, whose times varied most under the load.
