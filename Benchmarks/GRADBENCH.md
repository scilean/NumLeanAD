# GradBench evals in NumLeanAD

Primals: `Benchmarks/NumLeanADGradBench/<Eval>.lean` (`lean_lib NumLeanADGradBench`), generic over the scalar
(`{R Rs : Type} [RealModelOps R Rs]`, no `ToReal`), in the surface `data_synth` differentiates. Reference
checks: `lake build NumLeanADGradBenchTests` (through the tool's decoders, pinned with `#guard_msgs`;
`Benchmarks/gradbench/reference/*.json`, GradBench `tools/manual` 4bac478 or the evals' own constants).
Tool: `lake build gradbench` → `.lake/build/bin/gradbench`; shim `Benchmarks/scripts/gradbench_run.py`; timing
`lake build gradbench-time && taskset -c 3 .lake/build/bin/gradbench-time`. Notes on the tool, the shim and
the decisions: `ai/notes/gradbench_tool.md`; NumLean gaps: `ai/notes/numlean_gaps.md`.

| eval | primal signature | reference check | primal µs (quiet) | gradient | gaps |
|---|---|---|---:|---|---|
| hello | `square (x : R) : R` | ok (2 files) | 0.1 | `gradient` synthesized (`x + x`), checked | — |
| llsq | `primal (x : R^[m]) (n : Nat) : R` | ok (12 files, n ∈ {16, 64}, m ∈ {4…128}) | 0.2 – 8.5 | `gradient` synthesized, checked (12 files) | G1, G4 |
| lse | `primal (x : R^[n+1]) : R` (`Tensor.logSumExp`) | ok (3 files, n ∈ {4, 16, 128}) | 0.1 – 0.7 | `gradient` synthesized (`softmax`), checked (3 files) | — |
| ode | `primal (x : R^[n]) (s : Nat) : R^[n]` | ok (4 files, n ∈ {4, 16}, s ∈ {1, 10}) | 0.1 – 1.8 | `gradient` through `autodiff rk4Step in x y`, `autodiff odeFun in x y`, checked (4 files) | — |
| det | `primal (ell : Nat) (A : R^[ell, ell]) : R` | ok (3 files, ell ∈ {2, 3, 5}) | 0.2 – 6.5 | not yet | G5 |
| kmeans | `cost (points : R^[n, d]) (centroids : R^[k+1, d]) : R` | ok (2 files) | 0.2 – 0.6 | not yet | G1, G2, G12 |
| gmm | `objective (alpha : R^[k+1]) (mu q : R^[k+1, d]) (l : R^[k+1, LTri d]) (x : R^[n, d]) (m : Nat) (gamma : R) : R` | ok (2 files, d ∈ {2, 10}, k = 5, n = 10) | 2.5 – 15.3 | not yet | G1, G2, G6, G12 |
| lstm | `objective (W : R^[l, 2, 4, b]) (E : R^[3, b]) (state0 : R^[l, 2, b]) (seq : R^[c+1, b]) : R` | ok (3 files, l ∈ {2, 4}, c ∈ {4, 16}, b = 7) | 3.5 – 40.0 | not yet | G1, G7, G11, G12 |
| ba | `objective (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p]) (feats : R^[p, 2]) (obs : Obs n m p) : R^[p, 2] × R^[p]` | ok (ba1: n = 49, m = 7776, p = 31843) | 8910 | not yet | G8, G12 |
| ht | `objectiveSimple (theta : R^[26]) (model : Model R Rs nv nt) (corr : LookupMap np nv) (points : R^[np, 3]) : R^[np, 3]`, `objectiveComplicated … (us : R^[np, 2]) … (corr : LookupMap np nt)` | ok (hand1 small, simple and complicated) | 581 | not yet | G9, G12 |
| particle | `primal (w₀ : R) : R` | ok (w₀ = 0, the eval's constant) | 5478 | inner derivatives hand-written (stand-ins) | G10 |
| saddle | `primal (s : R^[2]) : R^[2] × R^[2]` | ok (s = (1, 1), the eval's constant) | 1087 | inner derivatives hand-written (stand-ins) | G10 |

Primal µs: medians of the quiet table below (`gradbench-time`, 50 reps, computation only); ranges span the files of the eval.

## Kernels, `TriangularIndex` and sparse skinning (2026-11-26)

On NumLean `fb851c2f` (the kernel language in `NumLean/Kernel/`). What changed:

* **`Float64` fast paths on NumLean's kernel language** (`NumLeanADGradBench/Kernel.lean`).
  `Tensor.ofFnK` compiles its body to C only at a concrete `Float32`/`Float64` when the term is
  elaborated, and the primals are generic in `R`, so a fast path is a second definition at
  `Float64` over the primal's body. Each one is proved equal to the generic primal, and the tool
  (`prepare`) serves it. The derivatives stay the engine's programs over the generic primals.
  `@[kernel_rewrite]` equations: `sum` as `Fin.foldl`, and a read at a `TriangularIndex` as a read
  of the storage at `toFin`. The library is `precompileLibrary`, so `#eval` in the reference tests
  runs the compiled kernels.
  * kmeans: `minDistsK` (the minimum over the centroids is a loop of the kernel) for `cost`, and
    `sqDistsK` (all distances) for `dir`'s assignment. `costK_eq` and `dirK_eq` are equalities at
    `Float64`.
  * gmm (removed in the second pass, below): `mainTermsK`, every `main_term[ix, ik]` in one launch over `Fin n × Fin (k + 1)`.
    `mainTerm_eq_compTerm` holds at a lawful scalar; at `Float64` the results differ in the last
    bits (`dot` is NumLean's dispatch) and pass the reference checks.
  * ht: `baryResidualsK`, the residuals of the complicated variant in one launch over
    `Fin np × Fin 3`, with the vertices read through the lookup maps. `objectiveComplicatedK_eq`
    is an equality at `Float64`.
* **gmm on `TriangularIndex`**: `l : R^[k + 1, LTri d]`, with `LTri d = TriangularIndex d 1 .lower
  .colMajor` (a notation, E20), so the reads are `l[ik, ltri j i _]`. `compTerm` reads the
  entries where it uses them (no copy of a row, G35) and the prior takes `‖l‖²`.
* **ht skinning as one sparse product** (`Rules/NumLean/SparseMatMul.lean`: forward and vectorized
  forward rules of `A *ᵥ B` for a constant `SparseMatrix A`). `pos = model.skin *ᵥ boneTransforms
  abs`, where `model.skin` holds `weight_vb · p_vk` for the nonzero weights (about 7 of the 88
  entries per vertex), built once when the model is loaded, as the lookup maps are. The
  complicated Jacobian's θ columns now come from one vectorized pass.

`gradbench-time --message` on GradBench's default inputs (the `evaluate` messages of the
2026-11-17 run, `Benchmarks/scripts/gradbench_messages.py`), CPU 3, medians of 10 runs (5 for the
largest). Base and new binary ran back to back, load average 3–5 (other jobs on the machine), so
these are indicative, not quiet. C++: the medians of GradBench's `manual` in that run (load 2–3.8).

| eval | function | input | `origin/main` | now | speed-up | C++ | now ÷ C++ |
|---|---|---|---:|---:|---:|---:|---:|
| kmeans | cost | k=10,n=1000,d=8 | 69 µs | 19 µs | 3.7× | 12 µs | 1.6 |
| kmeans | cost | k=100,n=10000,d=16 | 6.84 ms | 4.00 ms | 1.7× | 2.26 ms | 1.8 |
| kmeans | cost | k=1000,n=10000,d=16 | 68.31 ms | 34.26 ms | 2.0× | 22.51 ms | 1.5 |
| kmeans | dir | k=10,n=1000,d=8 | 175 µs | 138 µs | 1.3× | 13 µs | 10.8 |
| kmeans | dir | k=100,n=10000,d=16 | 8.89 ms | 6.57 ms | 1.4× | 2.97 ms | 2.2 |
| kmeans | dir | k=1000,n=10000,d=16 | 73.41 ms | 52.69 ms | 1.4× | 23.90 ms | 2.2 |
| gmm | objective | 2_5_1000 | 266 µs | 65 µs | 4.1× | 52 µs | 1.2 |
| gmm | objective | 10_25_1000 | 5.12 ms | 1.98 ms | 2.6× | 1.16 ms | 1.7 |
| gmm | objective | 64_10_1000 | 60.41 ms | 29.04 ms | 2.1× | 3.21 ms | 9.0 |
| gmm | objective | 64_100_1000 | 609.97 ms | 294.83 ms | 2.1× | 33.47 ms | 8.8 |
| gmm | jacobian | 2_5_1000 | 1.85 ms | 1.33 ms | 1.4× | 88 µs | 15.0 |
| gmm | jacobian | 10_25_1000 | 39.39 ms | 30.74 ms | 1.3× | 1.98 ms | 15.5 |
| gmm | jacobian | 64_10_1000 | 345.83 ms | 247.44 ms | 1.4× | 10.05 ms | 24.6 |
| ht | objective | hand1_t26_c100 | 1.95 ms | 250 µs | 7.8× | 1.09 ms | 0.2 |
| ht | objective | hand8_t26_c6400 | 2.96 ms | 301 µs | 9.8× | 1.11 ms | 0.3 |
| ht | objective | hand12_t26_c100000 | 17.84 ms | 1.05 ms | 17.0× | 1.28 ms | 0.8 |
| ht | jacobian | hand1_t26_c100 | 110.03 ms | 20.83 ms | 5.3× | 4.63 ms | 4.5 |
| ht | jacobian | hand8_t26_c6400 | 249.62 ms | 71.44 ms | 3.5× | 6.50 ms | 11.0 |
| ht | jacobian | hand12_t26_c100000 | 2338.44 ms | 854.58 ms | 2.7× | 33.23 ms | 25.7 |

What was left after this pass, gmm's Jacobian and objective at large `d` and ht's Jacobian, is the
next section.

## gmm and ht by matrix products (2026-11-26, second pass)

* **gmm** (`objective`, `jacobian`): `(Q_k (x_i − μ_k))_r = (x Q_kᵀ)_{i,r} − (Q_k μ_k)_r`, so all
  the `n (k + 1) d` entries are one product `x *ᵥ W`, `W[j, (k, r)] = Q_k[r, j]` (`qBlocksT`), as
  JAX's GradBench tool does. The `O(n k d²)` work runs in NumLean's matrix kernels, its pullback too
  (`xᵀ *ᵥ dXW`). `matMul`'s rules now also exist for block columns `Fin a × Fin b`. The loop form
  stays as `objectiveLoops`/`jacobianLoops` (TapeGmm's reference). `objectiveK`, the `Float64`
  kernel of the loop form, is gone: the product form is faster at every size except `d = 2`.
* **ht** (`jacobian`). Profiled by stage: vectorized forward mode of an entrywise `ofFn` allocates
  one `R^[26]` per entry. The fixes:
  * `pos = skin *ᵥ (B M) + 1 tᵀ`: the mirroring, rotation and scale fold into a `3 × 3` matrix `M`
    applied to the `88 × 3` bone transforms, the translation is a rank-one product;
  * the θ columns of the residuals are `points − bary *ᵥ pos`, `bary` the sparse barycentric matrix
    (a constant in θ);
  * the `us` columns are two whole-tensor forward passes (residual `i` depends on `us_i` only);
  * the vectorized rule of a product with a constant left factor (sparse or dense) reads the batch
    as a matrix and does one product (`getElem_reindex_assoc`);
  * the θ block is returned in the batch's layout.

Same setup as above (load average 3–4):

| eval | function | input | `origin/main` | now | speed-up | C++ | now ÷ C++ |
|---|---|---|---:|---:|---:|---:|---:|
| gmm | objective | 2_5_1000 | 274 µs | 78 µs | 4× | 52 µs | 1.50 |
| gmm | objective | 10_25_1000 | 5.17 ms | 446 µs | 12× | 1.16 ms | 0.38 |
| gmm | objective | 64_10_1000 | 60.71 ms | 1.57 ms | 39× | 3.21 ms | 0.49 |
| gmm | objective | 64_100_1000 | 604.92 ms | 14.47 ms | 42× | 33.47 ms | 0.43 |
| gmm | jacobian | 2_5_1000 | 1.91 ms | 360 µs | 5× | 88 µs | 4.09 |
| gmm | jacobian | 10_25_1000 | 39.58 ms | 2.74 ms | 14× | 1.98 ms | 1.38 |
| gmm | jacobian | 64_10_1000 | 343.41 ms | 8.06 ms | 43× | 10.05 ms | 0.80 |
| gmm | jacobian | 64_100_1000 | 3447.53 ms | 79.57 ms | 43× | 109.55 ms | 0.73 |
| ht | objective | hand1_t26_c100 | 1.96 ms | 182 µs | 11× | 1.09 ms | 0.17 |
| ht | objective | hand8_t26_c6400 | 2.98 ms | 235 µs | 13× | 1.11 ms | 0.21 |
| ht | objective | hand12_t26_c100000 | 17.98 ms | 982 µs | 18× | 1.28 ms | 0.77 |
| ht | jacobian | hand1_t26_c100 | 109.41 ms | 4.50 ms | 24× | 4.63 ms | 0.97 |
| ht | jacobian | hand8_t26_c6400 | 258.50 ms | 6.61 ms | 39× | 6.50 ms | 1.02 |
| ht | jacobian | hand12_t26_c100000 | 2404.24 ms | 35.41 ms | 68× | 33.23 ms | 1.07 |

kmeans is unchanged from the table above. What is left: gmm's Jacobian at small `d` (`2_5_1000`:
4×, the `O(n k d)` part of the program and `log-sum-exp` per point), ht's Jacobian is at the C++'s
speed, kmeans' `dir` (2.2×) waits for the index cast in `compile_ofFn` (G36).

## Gradients

`def gradient` in `Benchmarks/NumLeanADGradBench/<Eval>.lean`: `assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R :=
rclikeOfOps R) in (revFDeriv R f x).2 1 rewrite_by simp -zeta only [f, revFDeriv_simproc, ops_simp]`, a program over
`[RealModelOps R Rs]` only, served by the tool (`registry`/`prepare`) and checked against the reference gradients
(`outputs.gradient` of the JSON files) by `lake build NumLeanADGradBenchTests`. Elaboration: `lake env lean --profile`
on the eval's file (the `simp` line covers the `rewrite_by` of every definition of the file; a `gradient` is the only
simp call of its file unless said otherwise). Size: the `let` bindings of `#print gradient`. Run time: the quiet
`gradbench-time` tables below (the gradients are registered there with the primals).

| eval | rules added for it | synthesized pullback (shape) | reference check | elaboration (simp) | size | commit |
|---|---|---|---|---:|---:|---|
| hello | `ops_simp` set (`conj x = x`, `a • b = a * b`, units) | `x + x` | ok, 2 files (`double`) | 18 ms whole file | 0 lets | |
| llsq | `getElem` (`x[i]`, proved: one-hot adjoint, `set` update), engine: lambda arguments as holes, `assuming` runs the conv under the let-bound instance, a throwing discharger is a failing one | two `Fin.foldl` tapes (sum over `n`, Horner over `m`); each `x[j]` read pulls back as `dx + (0).set j da`; `(sign t − horner)` computed twice (no `let` under the sum's binder) | ok, 12 files | 17 ms simp, 29 ms sym typeclass (whole file 0.15 s) | 44 `have`s (60 lines of `#print`) | 6c688e8 |
| lse | `Tensor.logSumExp` (`NumLeanAD/Rules/NumLean/LogSumExp.lean`, proved); `rclikeOfOps`; `one_smul` in `ops_simp` | `x.softmax` (the primal is `x.logSumExp`; the maximum's shift cancels in the rule) | ok, 3 files | 1.3 ms simp, 135 ms typeclass (whole file) | 0 lets (`x.softmax`) | dd3d70f |
| ode | `Tensor.ofFn` (pi form, the eval's one `sorry`: ofFn as a CLM with adjoint `dy ↦ (dy[i])ᵢ`, composed with the pre-existing sorry'd `pi_rule`); engine: instance copies from the conclusion's codomain (`Rule.hasCod`) | `dsimp` inlines `rk4Step`'s four stages (`k₄ ⊃ k₃ ⊃ k₂ ⊃ k₁`, no `let` under the fold's binder); the `s` steps taped by the fold; each `ofFn` pulled back entry by entry with one-hot adds | not finished: `OdeTest` stopped after 10.9 h, definition not committed | 155 ms simp (whole file; `revFDeriv_simproc` interpretation 0.7 s) | 213 `have`s (280 lines of `#print`) | |

Run time against GradBench's hand-written C++ (`tools/manual`), same inputs, both pinned to CPU 3, 50 runs each,
quiet machine (load 0.85 0.89 1.00, 2026-11-04 08:41, commit 54fdbea; NumLean: `gradbench-time`, computation only, the JSON
encoding timed apart; C++: `Benchmarks/scripts/gradbench_manual_time.py`, the protocol's `evaluate` nanoseconds, which also exclude the
output). Medians, µs; the full tables are below.

| eval, function | input | NumLean | C++ | ratio |
|---|---|---:|---:|---:|
| llsq primal | n64 m128 | 8.8 | 4.5 | 2.0 |
| llsq gradient | n16 m4 | 2.9 (5.0 before the restriction step) | 0.1 | 29 |
| llsq gradient | n64 m128 | 479 (1955 before the restriction step) | 9.2 | 52 |
| lse primal | n128 | 0.6 | 0.6 | 1.0 |
| lse gradient (`softmax`) | n128 | 1.0 | 0.4 | 2.5 |
| ode primal | n16 s10 | 1.8 (1.3 before the `autodiff` reformulation of `rk4Step`) | 0.4 | 4.5 |
| ode gradient (`autodiff rk4Step`, `odeFun`) | n16 s10 | 6.1 | 0.0 (closed form) | — |
| det primal | ell 5 | 6.3 | 0.5 | 12.6 |
| kmeans cost | k3 n16 d4 | 0.9 | 0.1 | 9 |
| gmm objective | d10 k5 n10 | 15.4 | 2.6 | 5.9 |
| lstm objective | l4 c16 | 41.3 | 13.1 | 3.2 |
| ba objective | ba1 | 8910 | 613 | 14.5 |
| ht objective | simple | 581 | 60 | 9.7 |

Reading. The llsq gradient is the AD side. Until 34c19ce each `x[j]` read inside the folds was `getElem xa.1 j` on the
fold rule's pair `xa : X × A`, not at the engine's variable, so it went through `comp`, whose `f` premise is the plain
`HasRevFDeriv` form of `getElem`: a one-hot `(0).set j dr` per read, added into `dx.1` by the projection's update (`O(m)`
per read, `O(m²)` per Horner), 1955 µs at n64 m128. The restriction step (`HasRevFDerivUpdate.restrict_fst`/`restrict_snd`,
`tryRule` applying a simple rule at a projection chain of the variable) makes every read one `dx.set j (dx[j] + dr)`:
479 µs at n64 m128, 2.9 at n16 m4 (quiet, 09:56, commit 3afc948; n16: m4 2.9, m8 4.7, m16 9.3, m32 24.7, m64 55.8,
m128 118.8 µs, linear in `m`). The remaining 29–52× over C++ is the tape: the reverse `Fin.foldl` rule stores one closure
per iteration of each fold (`m` per Horner, `n` outer), each a heap allocation, where C++ runs two loops over scalars. The lse gradient (`x.softmax`) is within
2.5× once the encoding is timed apart. The primals are NumLean's own cost: 2–15×, largest where the code reads tensors with
pair indices (`A[i, j]`) in inner loops (det, kmeans, ba, ht). The microbenchmark below attributes it: a product index
costs 4× over a flat index in both `Tensor.ofFn` and `getElem` (`IndexType.instProd`'s `toFin`/`fromFin` run in boxed
`Nat`: `usize_to_nat`, `nat_div`, `nat_mod`, `nat_mul`, `nat_add`, `unbox` per element), `Fin.foldl`'s counter is a boxed
`Nat` (1.5× over a `USize` loop), and an `ofFn` temporary costs about 12% over the fused loop. Flat-index NumLean code runs
within 1.5× of a raw `USize` loop.

`ode` (`autodiff rk4Step in x y`, `autodiff odeFun in x y`, `NumLeanAD/Meta/Autodiff.lean`): the fold body is one
`rk4Step.revDeriv` call per step, the four stages shared inside it (a function boundary makes them top-level `let`s, which
reverse mode takes; inlined into the fold's binder they had blown up: a Float64 check of that form ran 10.9 h and was
stopped). Whole `NumLeanADGradBenchTests` build with the ode checks: 17 s. Quiet run (11:26, commit 90e277d): gradient
0.5 / 0.7 / 3.7 / 6.1 µs on n4-s1 / n16-s1 / n4-s10 / n16-s10 against the primal's 0.1 / 0.3 / 1.1 / 1.8; GradBench's C++
`gradient` is a closed form (0.0 µs), so no ratio. `rk4Step` is written with tensor sums and scalings (`y + (h/2) • k`):
entrywise `ofFn` stages hit E10 and a division by `2` the side-condition limit E9. `det`, `kmeans`, `gmm`, `lstm` not started.

`for_all_fast` (0e87ee0, quiet 11:51, 50 reps, CPU 3): the primals' loops rewritten from `Fin.foldl` to NumLean's
`for_all_fast` (`sum`, Horner, kmeans, ht, det and lstm with two `mut`s as `MProd`), rules for `ForAllIn'.forAllIn'`
through `forAllInAcc` and the `for_all_simp` set; reference outputs bit-identical. Run time unchanged within noise: det l5
6.3 → 5.5 µs, llsq gradient n64 m128 479 → 474, llsq primal n64 m128 8.6 → 8.6, gmm d10 15.4 → 15.4, lstm l4 c16 41.3 →
41.1, kmeans k3 0.9 → 0.9, ht 582 → 598. The counter's boxed `Nat` (1.5× in the microbenchmark on a two-operation body)
is not what these loops pay for; the pair-index reads inside the bodies are. `for_all_fast` stays as the primals' loop
(NumLean's intended surface, unboxed multi-variable state), not as a speed-up.

## NumLean per-element cost (`microbench`)

`lake build microbench && taskset -c 3 .lake/build/bin/microbench` (`Benchmarks/NumLeanADMicroBench.lean`): `Tensor` on `Float64`
against raw `FloatArray` loops, 20 reps after one warm-up, quiet machine (load 0.85 0.89 1.00, 2026-11-04 08:41). "ok":
the tensor result's sum equals the raw loop's bit for bit. `for` loops have a boxed `Nat` counter; the `USize` rows are the
C-like baseline.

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

## Run time at Float64, quiet machine

AMD Ryzen 9 9950X3D, `taskset -c 3`, nothing else running, 2026-11-04 08:41, commit 54fdbea. NumLean: the compiled
`gradbench-time` driver, 50 reps after one warm-up, the computation (`median`, `min`) and the JSON encoding (`encode`) timed
apart. C++: GradBench `tools/manual` (4bac478) through the protocol, `min_runs` 50, `evaluate` medians.

NumLean (`gradbench-time`):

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

C++ (`Benchmarks/scripts/gradbench_manual_time.py`):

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

## Quiet run after the `ad/ba-ht` merge and the `ofFn` sweep (2026-11-04 18:25, commit 45275eb)

Replaces the smoke numbers above for these inputs. `gradbench-time --reps 50`, load 0.36 1.16 0.96 at the start, 0.46 1.16 0.96 at
the end, CPU 3, no other `lean`/`lake`; C++ `Benchmarks/scripts/gradbench_manual_time.py --reps 50`. `ode`'s C++ gradient is a closed form, so
no ratio; C++ values under about 1 µs are at the clock's resolution, so read those ratios as orders of magnitude.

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

**A regression, from E15's stored pairs.** Reference checks cannot see it: the results are unchanged.
`gradbench-time --inputs ode,kmeans,gmm,lstm --reps 50`, CPU 3, each commit built then timed under the quiet rule (load 0.67 to 1.43 at
the start of each, higher than the run above because of the build just before):

| commit | ode n16 s10 | kmeans k3 n16 d4 dir | gmm d10 jacobian | lstm l4 c16 jacobian |
|---|---:|---:|---:|---:|
| before E16 (5c4e00c) | 6.1 | 3.1 | 274.4 | 235.2 |
| E16 (97e3e9e) | 5.9 | 3.1 | 271.0 | 144.9 |
| E17 (10a4a5d) | 6.0 | 2.6 | 266.8 | 139.6 |
| tape form (e1b3c3b) | 5.9 | 2.6 | 268.3 | 140.0 |
| `ad/ba-ht` merged, sweep (45275eb) | 34.2 | 4.6 | 194.5 | 373.0 |

So E16 gives lstm 1.6×, E17 gives kmeans 1.2×, and E15 gives gmm 1.4× but costs ode 5.7×, lstm 2.7×, kmeans 1.8×: every `ofFn` entry
now allocates a closure into a `Vector`, which pays only when the entry's forward pass is expensive. The attribution to E15 rests on
the printed `odeFun.revDeriv`, the pinned `sqDist` change and the fact that the sweep does not touch these evals; E15 was not timed
alone. It also explains `tapebench`'s `ode`, where the tape form now wins 5× against the 0.95 of `ai/notes/tape_reverse_mode.md`: the
closure form got slower, the tape form did not.

`tapebench`, same commit, 50 reps:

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

## Current numbers: recompute default, `gmm` opting in (2026-11-04 18:35)

Replaces the 45275eb tables above, which stay as the record of the regression. The stored rules (E15) are opt-in now. `gradbench-time
--reps 50` and `tapebench`, CPU 3, no other `lean`/`lake`, load 0.74 1.49 1.26 at the start (the 5-minute figure only just inside the
rule) and 0.78 1.48 1.26 at the end. Timed on the working tree that became this commit, before its comment-only edits. C++ values from the 45275eb run, unchanged binaries.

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

Against the 45275eb column: `ode` n16 s10 35.1 → 6.0, `lstm` l4 c16 377 → 141, `kmeans` k3 4.6 → 2.7, `det` l5 39.0 → 20.5, `ba` jacobian
65349 → 42861, llsq n64 m128 506 → 478; `gmm` d10 192 → 188 and `ht` (forward mode) unchanged within noise. C++ values under about 1 µs
are at the clock's resolution. `ht`'s jacobian at 74–97× is the largest gap left.

`tapebench`, same run:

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

## Tape form through the engine (2026-11-05, `ad/tape-folds`)

Old (`fd083e3`) and new binaries interleaved, three rounds of 50 reps each on CPU 3, load under 1.5, medians of the three medians, µs. Unlisted gradients moved under 3%.
`particle` showed 5-7% against yesterday's baseline, but under 3% interleaved, so comparing across days has about that much noise.

| gradient | before | now | factor | hand-written tape |
|---|---:|---:|---:|---:|
| `llsq` n16 m128 | 118.8 | 70.5 | 0.59 | |
| `llsq` n64 m128 | 482 | 299 | 0.62 | |
| `gmm` d2 | 28.9 | 18.3 | 0.63 | 13 |
| `gmm` d10 | 192 | 96.2 | 0.50 | 58 |

`llsq`'s line is the closure form (`Llsq.gradientClosure`), improved by the `let`s under binders. `llsq` is now served in tape form (`Llsq.gradient`, the reference checks pass): three rounds, medians,
n16 m4 0.7 µs (was 2.7), n16 m128 7.4 (was 118.8), n64 m128 **29.1** (was 482): 16× at the largest input, and 3.2× C++ (9.2, was 52×). Hand-written `gradientTape` 15.5, so 1.9× of that.

Tried and not kept, each measured: `det` in tape form, l5 20.5 → 25.5 µs; `lstm` keeping its `let`s, +3%.

`lstm`'s `stepBody` takes `((W, E), s)` as one tuple, the loop's packed variable (structure eta, `Fwd.etaPair`), so its pullback accumulates in place: about 1% (below).

Head (7739c61) against `fd083e3`, quiet, interleaved, three rounds of 50, every gradient over 1 µs. Moved: `llsq` n64 m128 481 → 28.6, `gmm` d10 191 → 98, `gmm` d2 28.8 → 18.5, `kmeans` k2 1.2 → 1.1 and k3 2.7 → 2.6
(values near the printed resolution). Within 3%: `ode`, `det`, `lstm`, `ba`, `ht`, `saddle` and `particle` (one of its four pairings, `fr`, at 1.03).

## Idiomatic programs (2026-11-05, `ad/gradbench-pass`)

Every benchmark is now a primal with `@[autodiff …]` annotations; `det` and `particle` differentiate a recursion. CPU 3, 30-50 reps, load about 2 (a browser and an editor running), so not quiet: read within about 3%. Against the last quiet column:

| function | input | before µs | now µs | C++ µs | now / C++ | why |
|---|---|---:|---:|---:|---:|---|
| `ba` objective | ba1 | 8144 | 4549 | 613 | 7.4 | one projection per observation |
| `ba` jacobian | ba1 | 42861 | 44386 | 4016 | 11.1 | within noise of the load |
| `det` gradient | l5 | 20.5 | 20.8 | 2.7 | 7.7 | recursion instead of unrolling: no cost |
| `lse` gradient | n128 | 1.0 | 1.6 | 0.4 | 4.0 | **worse**: the program computes the primal the gradient drops |
| `llsq` gradient | n64 m128 | 29.1 | 28.6 | 9.2 | 3.1 | |
| `gmm` jacobian | d10 | 96.2 | 96.3 | 4.2 | 22.9 | |
| `lstm` jacobian | l4 c16 | 140.9 | 142.5 | 116.2 | 1.2 | |
| `ht` jacobian | simple, small | 18442 | 18182 | 249 | 73.0 | |

`saddle` and `particle`, old and new binaries interleaved, µs. **A first rewrite was about 2× slower than the previous code and reached `master`**: its value ran the primal twice and each gradient decided again what the value had already decided. The solver's objective now returns what it decided (`A`: the steps before the crossing, the inner maximiser) and the gradient is taken at that.

| function | previous code | first rewrite | now |
|---|---:|---:|---:|
| `saddle` rr | 2956 | 5576 | 2817 |
| `saddle` ff | 3906 | 6781 | 3400 |
| `particle` rr | 9050 | 16656 | 11015 |
| `particle` ff | 6500 | 13770 | 7870 |

`particle` stays about 20% over the hand-written derivative driver it replaced (not investigated: the recursion's closure per level is a candidate).

What is expected to block the rest, read off the programs and not profiled (`perf` is not permitted here): `ba`, `gmm` and `kmeans` build gathers with `ofFn` (slices of a row, a camera), which want views in NumLean (G22); the pair-index read cost is measured (`microbench`). `ht`'s jacobian wants vectorized forward mode and sparsity (Tomas: low priority); about a third of it is the primal recomputed per column. `lstm` is at 1.2×.
