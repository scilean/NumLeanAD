# Why SciLean (NumLeanAD) is slower than GradBench's `manual`: the investigation of 2026-11-17

A running report, written as the work goes. It follows `performance.md` (2026-11-06, reference inputs)
on NumLean `master` (`6ed62af`) and at GradBench's **default sizes**, which are far larger than the
reference inputs and change the picture.

## Summary (read this first)

Integrated into `master` on 2026-11-18: `SmallTensor` AD and `ba` on it (E6), gmm's `qTimesX` on rows
(E2), `HoistProj` (E3), the investigation tools and `FinIndexBench`, with their tests. The scratch
experiments (`Scratch/`, E5's benchmark) stay on `perf/investigation`.

Where SciLean's time goes against GradBench's C++ `manual`, at GradBench's default sizes, and what
was tried overnight on the branch `perf/investigation` (worktree `~/Documents/NumLeanAD-perf`;
nothing on `master`, nothing pushed, NumLean untouched). Ranked by size of the gap they explain:

1. **`Nat` loop counters and `Nat` row-major offsets (NumLean, G27): the dominant cost of every
   loop-heavy primal** (kmeans 14×, det 8.5×, gmm at large d, llsq, ode). A kmeans-shaped triple loop
   is 7× faster with `USize` counters and offsets, even on a raw `FloatArray` (`microbench`); NumLean's
   own int-index work (2026-11-16) found the new `Idx64` indices no faster than `Fin` for the same
   reason. Fix in NumLean: offsets and counters in `USize` end to end (`Tensor.offset`,
   `IndexType.toFin`, `for_all` over `0...n`). Not fixable from NumLeanAD idiomatically.
2. **Small tensors on the heap (G28): the whole of ba's primal gap, and much of ht.** With NumLean's
   `SmallTensor`, ba's reprojection errors are 7.25× faster, as fast as the C++ (E5). Done on the
   branch (E6): AD rules for `SmallTensor` (instances, `⊞`, reads, `dot`, `cross₃`, `•`; all proved,
   checked at `Float64` against finite differences) and ba ported: **objective 2.3×, Jacobian 1.65×
   faster** (ba: objective 7.4× → 3.2× the C++, Jacobian 8.0× → 4.9×), the reference check passing.
   The rest of the 7.25× is the assembly into `Tensor` outputs and the pullback of `⊞` over reads of
   the 11-vector (next: a rule for contiguous reads).
3. **gmm's Jacobian grew with k (F2, F3): fixed on the branch, 1.2–1.4×.** `qTimesX` took the
   parameters of every component, so its pullback allocated and added full-size zero cotangents per
   (point, component) (E2: pass the component's rows), and pullbacks projected a tuple cotangent
   after updating a component, copying the tensor (E3: an engine pass that projects tuples first,
   `HoistProj.lean`, applied to every `autodiff` program; definitionally equal). What remains is
   allocation of small per-(point, component) objects (G28 again).
4. **No views, whole-tensor rewrites (G22):** det copies every minor (the C++ keeps index lists;
   the idiomatic remedy is blocked by `autodiff`'s recursion, E4/E38), lstm's `writeLayer` rewrites
   the whole state per layer (O(l²b) per step: the primal gap grows 2.3× → 3.6× with l).
5. **No fusion (G29):** ode's RK4 stages as fused entrywise passes make the primal 1.42× faster but
   the gradient 1.28× slower (E7, reverted); a fused kernel or a better reverse rule for elementwise
   `ofFn` would give both.
6. Not levers: `-march=native` (E1: 0.9–1.0×, ode 1.14×); the hand-checked copies left in gmm are
   one per `ofFn` (the first write into a shared constant), not per update.

Not like for like in GradBench's own numbers: manual's `ode` gradient is the closed form of the
exact solution (independent of the steps); our AD of the RK4 steps is 3.0 primals, its fair ratio.

## Setup

- Timings: GradBench's own runner, `tools/scilean` (NumLeanAD `bf02fc4`) and `tools/manual` Docker
  images, each tool container pinned to CPU 2 (`--cpuset-cpus=2`, a 3D-V-cache core of the AMD Ryzen 9
  9950X3D), load average 2–3.8 of 32; every evaluation valid for both tools (234). The local site:
  `Benchmarks/scripts/gradbench_site.py` over `~/Documents/gradbench/run/bench`.
- Replay (`Benchmarks/scripts/gradbench_replay.py`): one evaluation of a GradBench log, the exact
  input, sent to a tool binary through the protocol; reproduces the GradBench numbers (kmeans cost
  k=100,n=1000,d=8: 1624 µs replayed, 1630 µs in the run).
- Profiles: `perf` is not permitted (`perf_event_paranoid = 4`); `Benchmarks/scripts/prof/sampler.c`
  (an `LD_PRELOAD` `SIGPROF` sampler of the program counter) and `prof/symbolize.py` (flat profile
  through `nm`), the sampler preloaded into the tool only (`PROF_PRELOAD`).
- The C++: `-O3 -march=native -fopenmp` (one thread when pinned), GCC contracts `a*b+c` into FMA by
  default. NumLean: `-O3 -mfma -ffp-contract=off`, no `-march=native`.

## The gaps at GradBench's sizes (median SciLean ÷ median manual)

| eval | primal | derivative | derivative ÷ primal: SciLean / manual |
|---|---|---|---|
| lse | 1.5–1.7× | 2.0–2.4× | 1.5 / 1.0–1.2 |
| llsq | 1.8–1.9× | 2.9–3.0× | 3.2 / 2.0 |
| lstm | 2.2–3.6× | 0.6–1.2× | 2.8 / 6–16 |
| ht | 3.5× (c=100) – 17× (c=100000) | 45–79× | 55–118 / 4–26 |
| ode | 1.8× (n=10⁵, s=1) – 11× (n=10³) | not comparable | 3.0 / closed form |
| ba | 6.7–7.5× | 4.9–8.3× | 5.6 / 5–8 |
| det | 7.9–8.6× | 4.1–7.1× | 4.4–5.2 / 5–11 |
| gmm | 3.8× (d=2) – 26× (d=64) | 15–153× | 5–20 / 2–3 |
| kmeans | 13–15× | 10–24× | 1.0–1.8 / 1.1–2.5 |

Two kinds of gap: (1) the primals, before any AD: kmeans, det, ba, gmm at large d, ht at large c,
ode at small n; (2) the derivative's overhead over the primal: gmm (grows with k) and ht.

## Findings

### F1. `Nat` loop counters and `Nat` row-major offsets in the innermost loops (G27)

kmeans `cost`, k=100, n=1000, d=8 (1625 µs; manual 112 µs): 79% in the `sqDist` loop, 5% in
`lean_float_isnan` (`ROps.min`). The loop's C (`.lake/build/ir/NumLeanADGradBench/Json.c`, the
`foldRcoNativeLoop` specialized at `sqDist`): the counter `i` is a boxed `Nat`; per iteration
`lean_nat_dec_lt`, `lean_nat_add` (the step), and per read `lean_nat_mul(d, i)`, `lean_nat_add`,
`lean_dec`, `lean_unbox`, so two `Nat` products and four `Nat` sums per `r * r`; about 2 ns per
coordinate against the C++'s 0.14 ns.

How much is the `Nat` arithmetic (`microbench`, NumLean `6ed62af`, pinned, ns per element):

| case | NumLean idiomatic | raw `FloatArray`, `Nat` loop | raw `FloatArray`, `USize` loop |
|---|---:|---:|---:|
| 2D sum | 2.20 (pair index) / 0.55 (flat index) | 0.55 | 0.36 |
| kmeans' triple loop (`n·k·d`) | 2.03–2.14 | 2.33 | 0.30 |

The kmeans-shaped loop is 7× faster with `USize` counters and offsets even on a raw `FloatArray`;
with `Nat` counters the raw array is as slow as the tensor. So `Nat` arithmetic in the hot loop
(`i·d + l` with overflow checks, boxing, `lean_dec`) is about 7× of kmeans' 14×; the rest is
scalar Lean against vectorized C (`-O3 -march=native`). NumLean's own `int_index_findings.md`
(2026-11-16) agrees: the new `Idx64`/`Int64` indices are within 1.1× of `Fin` (no faster), every
style 15–53× C in 2D, because the offset still goes through `Nat` (`lean_uint64_to_nat`,
`lean_unbox`) and nothing vectorizes. The fix is NumLean's (G27): offsets and counters in
`USize` end to end (`Tensor.offset` is `(toFin i).1 * nX : Nat`, every `IndexType.toFin` a `Nat`).

### E1. `-march=native` on NumLeanAD's C (rejected)

A/B against `base` (`bf02fc4`), 2 interleaved rounds: 0.91–1.01 on 17 of 19 messages (lse primal
0.91, ht 0.91, lstm 0.94), 1.14/1.06 on ode. The scalar `Nat` code does not vectorize either way;
not a lever. (`-ffp-contract=off` kept: results stay exact.)

### F2 / E2. gmm: `qTimesX` over the parameters of every component (the Jacobian's growth in k)

`qTimesX qdiag l ik xc` took `qdiag : R^[k, d]`, `l : R^[k, triSize d]`: three named arguments, so
no accumulating form, and its pullback returned fresh zero cotangents of the whole `R^[k, d]` and
`R^[k, triSize d]` on every (point, component), `O(k·d²)` each, added into the parameters'
cotangent: `O(n·k²·d²)` against the primal's `O(n·k·d²)` (printed `qTimesX.revDerivPullback`).
E2: `qTimesX qrow lrow xc` on the component's rows (as the C++ passes row pointers), `compTerm`
copying the rows by `ofFn` (their pullback writes row `ik` of the cotangent in place). Jacobian
1.35× (10_25), 1.24× (2_100), 1.16× (64_10), objective 1.05–1.12×; 0.78× at 2_5_1000 (the row
copies dominate when d = 2, k = 5).

The same pullback also re-runs the forward inner sum of every row to rebuild a tape, allocating a
`TapeStack` per row (`qTimesX.revDerivPullback`, the `forAllInAcc₂ … TapeStack.empty (R × R) i`):
the tape of the `ofFn`'s entries does not keep the inner fold's tape. Not addressed yet.

### F3 / E3. The pullbacks project a tuple cotangent after updating one of its components

`restrict.Prod.fst`'s `(dg dz dxy.1, dxy.2)` is emitted as `let a := dxy.1; let a' := a.set …;
let b := dxy.2`: `dxy` is alive at the `set`, so `a` has two references and the update copies the
tensor. Seen in `compTerm`'s accumulating pullback (the `R^[k+1]` of `alpha`) and in its fold over
`d` (the `R^[k+1, d]` of `mu` at every step). E3: `NumLeanAD/Meta/Tactic/DataSynth/HoistProj.lean`,
a pass over every `autodiff` program (`addDefinition`) that moves the projections (chains) of a
variable used only through projections to right after its binding; definitionally equal (the
theorems unchanged, the pins of Gmm, KMeans, Lstm change only in the order of lets). Measured with
E2: gmm Jacobian 1.39× (E2 alone 1.35×), ode primal 1.13×, the rest within noise. In gmm most of
the remaining `lean_copy_sarray` calls (gdb on a `-g -fno-omit-frame-pointer` build, 55k copies at
2_5_1000) are the first write into a buffer initialized from a shared closed constant (the zero
tensor or `ofFn`'s initial buffer, a closed term of the compiler): one copy per `ofFn` or
zero-seeded fold, the cost of an allocation, not a copy per update.

What remains in gmm's Jacobian (2_100_1000, 31 ms against manual 1.4 ms; objective 3.5 against 0.65):
allocation and freeing of small objects per (point, component), `lean_dec_ref_cold` + `mi_free` +
`lean_del_core_other` about 28%: the tapes (tuples of rows), the row copies, the row-size
cotangents of `qTimesX`'s pullback, the `TapeStack` per row. G28 (small tensors on the heap).

### E4. det: the minor as a column selection, not a copy (blocked)

`det`'s primal copies every minor (`minor`: `Tensor.ofFn` over a pair index, an `if`, an out-of-line
`Fin.succ` per entry; 40% `ofUFn` + 13% the loop + 9% `minor`, profiled) and its gradient writes
`O(m²)` entries per minor through `minor`'s pullback. The C++ (`det_of_minor`) copies nothing: the
minor is the lists of remaining rows and columns, updated in place, `O(m)` per minor. The idiomatic
equivalent, `detCols m A rows cols` with `cols : Vector (Fin ell) (m + 1)` (a read
`A[rows[0], cols[j]]` whose derivative is one entry of `dA`, `cols` minus `j` by `Fin.succAbove`), is
not accepted by `autodiff`: a recursive primitive's other binders must not depend on the level `m`
(`Autodiff.lean`, "A structural recursion"). A level-independent `Vector (Fin ell) ell` would need
unchecked index arithmetic (rejected by the rules of this repository). Engine limit (new, E38 in
`numlean_gaps.md`): data binders whose type depends on the recursion variable. Until then `det` is G22 + G27.

### E5. ba: `SmallTensor` for the 2-, 3- and 11-vectors: 7.25×, the whole primal gap

`Scratch/BaSmall.lean` (`lake build babench`): `ba1`'s 31843 reprojection errors (`Ba.reprojErr`,
summed) against the same computation with NumLean's `SmallTensor Float64 h(3)` (`⊞`, `dot`,
`cross₃`, `•`, `+`, `-`), cameras and points gathered by `⊞ k => cams[obs.cam.get i, k]`:

| representation | µs (min of 30) | sum |
|---|---:|---|
| `Tensor` (`R^[3]`, `R^[11]`, the primal served) | 4420 | -5121541.140855 |
| `SmallTensor` | 609 | -5121541.140855 |
| GradBench `manual` (C++, ba1 objective) | 611 | |

Bit-identical, 7.25× faster, as fast as the C++: G28 is the whole of ba's primal gap, and NumLean
already has the representation. What is missing is NumLeanAD's: the analytic hierarchy of
`SmallTensor R s` at a lawful `R` (NumLean has `AddCommGroup`, `Module R`, `Inner R`; NumLeanAD
needs `NormedAddCommGroup`, `NormedSpace`, `AdjointSpace` as for `Tensor` in
`Rules/NumLean/Basic.lean`) and the rules of `⊞`/`ofFn`, `getElem`, `dot`, `cross₃` (the generic
`+ − • neg` rules then apply). `ht` (3×3 rotations, 4×4 bone transforms) would use the same.

### E6. AD for `SmallTensor`, and `ba` on it: objective 2.3×, Jacobian 1.65×

New on the branch (`perf/investigation`):
- `NumLeanAD/Rules/NumLean/SmallTensor/Basic.lean`: `SmallTensor R s` at an `RCLike R` in the
  analytic hierarchy: the inner product pulled back from `EuclideanSpace R (FinHTuple s)` along
  `linearEquivFun` (`core`), `NormedAddCommGroup`, `InnerProductSpace`, `FiniteDimensional`;
  `AdjointSpace` by NumLeanAD's generic instance. Pinned: at `letI := rclikeOfOps R` NumLean's `+`,
  `•` are the module's at reducible-and-instances transparency; `inner_eq_dot`. NumLean declares
  its own `Inner R (SmallTensor R h(n))` (`dot`), not definitionally the hierarchy's: the lemmas
  name `instInnerOfAdjointSpace` explicitly, and a rule that emitted the hierarchy's `inner` would
  fail `assuming` (the generic `•` rule did: hence the rules of `•` below).
- `SmallTensor/Rules.lean`, every rule proved: `ofFn1` (`⊞ i => …`, the `pi_rule` shape: entries'
  pullbacks folded), reads `x[k]` at a `Nat` index (bound a side condition) and at a `Fin` index
  (none), `dot` and `cross₃` (bounded bilinear, `cross₃` through Mathlib's `⨯₃` and the triple
  product), `•` at a real scalar with `dot` in the pullback (priority 1100); forward, closure and
  accumulating forms. `Scratch/SmallAD.lean` (`lake build smallcheck`): two programs at `Float64`
  equal to central differences.
- `autodiff` accepts `SmallTensor R s` arguments (`isModuleType`); the default discharger gained a
  `decide` stage for closed conditions (`2 < 3`, the bound of a read `x[2]`).
- `Ba.lean` ported: the observation's vectors are `SmallTensor R h(11)`, `h(3)`, `h(2)`, gathered
  from the `Tensor` data (`gather`); the reference check (`BaTest`, `Float64` against GradBench's
  reference) passes.

A/B against `base` (2 interleaved rounds, pinned): objective ba1 4505 → 1954 µs (2.31×), ba5
2.35×, ba14 2.31×; Jacobian ba1 24163 → 14736 µs (1.64×), ba5, ba14 1.62–1.65×. Against the C++:
objective 7.4× → 3.2×, Jacobian 8.0× → 4.9×.

Tried and reverted: a `Tensor (SmallTensor R h(2)) (Fin p)` (flat storage, `toTensors`, no copy) for
the objective's assembly, and a `SmallTensor R h(2, 15)` block for the Jacobian's: slower (Jacobian
2× slower), a `SmallTensor` of 30 entries at `Float64` is not unrolled, every access decodes the
index (`HTuple.rowMajorUnflatten`, `rowMajorIndex`: 28%). `SmallTensor` pays only for really small
shapes. The objective's remaining gap to E5's 609 µs is the assembly: a 2-entry `Tensor` per
observation (`ofFnBlocks`, allocation and free: about half of the 1.95 ms).

What remains in the Jacobian (profiled): the pullbacks of `⊞` (`Fin.foldl`, the entries' pullbacks
folded): a read `cam[k]` of the 11-vector pulls back as `dcam + ⊞ j => if j = k then dr else 0`, 11
operations per read (a small vector is a value: no in-place one-entry update), and the gathers
read the camera three entries at a time. Next: a rule for `⊞ i => x[off + i]` (a contiguous
read) whose pullback adds the slice at once.

### E7. ode: the RK4 stages as fused entrywise passes (reverted: primal 1.42×, gradient 0.78×)

`rk4Step` with one `Tensor.ofFn` per stage in the C++'s order (`y[i] + h * k1[i] / 2`, …,
`y[i] + h * (k1[i] + 2 k2[i] + 2 k3[i] + k4[i]) / 6`) instead of `y + (h / 2) • k1`: no temporaries
(G29), and it now elaborates in 16 s (the docstring's E13 limit is gone with the linear kernel
check of 2026-11-10). Primal 1.38–1.46× faster on every size; gradient 0.77–0.79× (slower): the
reverse `ofFn` rule folds over the entries with the tuple cotangent `(dy, dk)` and one-entry
`set`s, more than the tensor form's kernels. One definition serves both, so it is reverted; a
fused NumLean kernel (G29: `axpy`-shaped `y + c • k` in place) or a reverse `ofFn` rule for
elementwise bodies that pulls back by whole-tensor operations would give both.

### GradBench run of the branch (`tool-scilean-perf`, ba and gmm)

The branch's image (`ffedd63`: E2, E3, E6) through GradBench's runner, pinned to CPU 2 as the run
of the released image, every evaluation valid. Geometric means over the default sizes:

| eval · function | released ÷ manual | branch ÷ manual | branch speedup |
|---|---:|---:|---:|
| ba · objective | 7.1× | 3.1× | 2.24× |
| ba · jacobian | 5.7× | 3.3× | 1.72× |
| gmm · objective | 10.2× | 9.9× | 1.03× |
| gmm · jacobian | 41.6× | 27.3× | 1.52× |

Caveat: load average 4–6 during this run against 2–3 during the released and manual runs (the
machine was busier); the `gradbench-time` A/B numbers above (interleaved, same conditions) are the
reliable ones. Also, the branch's `Tests/NumLeanADNumLeanTests/TapeGmm.lean` still calls the old
`qTimesX` signature (E2) and does not build; the GradBench libraries and the reference checks do.

The investigation stopped here at about 22:30 on 2026-11-17: a wait loop of mine (`pgrep -f` on a
pattern contained in its own command line) never ended, so nothing ran overnight after this run.
Next, in order: the contiguous-read rule for `⊞` (ba's Jacobian), `Tensor.set` rules and lstm's
`writeLayer` as a loop of `set`s (G22), gmm's `qTimesX` pullback re-running its inner sums, ht on
`SmallTensor` (3×3 and 4×4 matrices need `matMul` rules and vectorized forward rules).

### E8. ht: the complicated Jacobian in one vectorized pass (branch `perf/ht`, not merged)

`jacobianComplicated` computed its 26 `theta` columns as 26 forward passes (`fwdDeriv` per unit
direction, the primal recomputed each time); `jacobianSimple` already used `vecFwdDeriv` at `eye26`.
With `objectiveComplicated.vecFwdDeriv` (it has `vfwd` rules), reference check passing, A/B against
`base` on a quiet machine: hand1–hand4 (c = 100–400) 0.66–0.68×, hand6–hand8 0.74–0.94×, hand9–hand12
(c = 12800–100000) 1.15–1.94×; the geometric mean over the 12 sizes about 0.93×, the total time
lower. The batched pass is slower on the fixed part (skeleton, skinning of every vertex): its
elementwise `ofFn`s run over three-level indices (`R^[nv, 3, 26]`), whose `Nat` decode is the
offset problem of `FinIndexBench` (42% in `ofFn` loops, 31% in small `gemm`s). Decision (Tomas,
2026-11-18): ht waits for NumLean's sparse tensors (in progress elsewhere), with which it will be
rewritten as a sparse computation; re-measure `perf/ht` then.

### E9. gmm: `qTimesX` as `q ⊙ x + L *ᵥ x` with `L` unpacked (reverted: 0.44–0.70×)

`qTimesX`'s tape form wastes work twice (printed programs on master `843d34c`): the forward pass
builds, per row, a `TapeStack` of the `(l, x)` pairs of the inner sum (reads of the inputs) that
`qTimesX.Tape = Unit` then drops, and the pullback re-runs each row's inner sum to rebuild it. The
cause is the file-wide `forAllInAcc` stack rule (`Gmm.lean`'s local attribute), a storage policy of
the program (memory: the policy is the program's, not the engine's). Tried: the strict lower triangle
unpacked into `L : R^[d, d]` (`ofFn` with a `dite` on the index and `triIdx`) and `Qx = q ⊙ x +
L *ᵥ x`, whose derivative is kernels only. Reference check passes; A/B against master: Jacobian
0.54–0.70×, objective 0.44–0.45×. Building `L` per (point, component) entry by entry costs more
than it saves (the index arithmetic of `FinIndexBench`). Better candidates: the C++ order (columns
of `L` outer, `res[j] += l[p] · x[i]` with a running position `p`) with in-place `set`s and their
rule (step 3: `Tensor.set` rules), or keeping the loop but without the stack rule for this one
loop, once the closure form of the loop rule is measured on it.

### E10. `Tensor.set` rules, and lstm's `writeLayer` as a loop of `set`s: objective 1.3–2.1×

New: `NumLeanAD/Rules/NumLean/Set.lean`, the rules of `(x, v) ↦ x.set i v` (forward, closure,
accumulating; the adjoint `dz ↦ (dz.set i 0, dz[i])`), with `SetRuleTest` and `SetTest` (`Float64`
against the exact gradient and central differences). `writeLayer` writes the layer's `2 b` entries
with `set` in a `for_all_fast` loop instead of rebuilding the whole state `R^[l, 2, b]` with `ofFn`
(`l · 2 b` entries per layer and step: the primal's `O(l² b)` per step). Reference check passes;
A/B against master `21e069e`, quiet machine:

| lstm | l = 2 | l = 4 | l = 6 |
|---|---:|---:|---:|
| objective | 1.28–1.30× | 1.68–1.70× | 2.08–2.09× |
| Jacobian | 1.02–1.08× | 1.24–1.25× | 1.36–1.58× |

Against the C++: the objective from 2.3–3.6× to about 1.7–1.8× (and no longer growing with `l`); the
Jacobian was already faster. The new `writeLayer.revDeriv` is a closure-form loop (a closure per
entry) that ends with a zero-seeded full-state add (`df dy (0, 0)`, then `dx' + da`): still `O(l b)`
per call in the pullback; the accumulating form through the caller's rule would remove it.

### E11. gmm: `qTimesX` column by column with `set` loops (reverted: objective 1.2–1.6×, Jacobian 0.16–0.66×)

`qTimesX` in the C++'s order: `res := q ⊙ x`, then per column `i` a primitive `colUpdate` writing
`res_j += l_{start + (j − i − 1)} · x_i` for `j > i` with `set`, the column's start computed once
(`i (2d − i − 1) / 2`, its bound an argument, discharged at the call from the loop's membership), so
no `triIdx` (a `Nat` product and quotient) per entry. Reference check passes. A/B against master:
objective 1.22× (10_25), 1.48× (32_25), 1.61× (64_10), 0.97× (2_5); Jacobian 0.16–0.66×: the reverse
pass of the per-entry `set` loop tapes (the file's stack rule) and replays per entry. Two engine
limits met on the way: a `let` whose value a later proof's type needs was emitted as a `have`
(`start`, then the bound proof ill-typed in the kernel; E39), and a `have` of a proof inside a loop
body is "not supported yet".

The right granularity is the view (Tomas, 2026-11-18): column `i` is one axpy from a contiguous slice
of `lrow` into a contiguous slice of `res`, `res[i+1 : d]& += x_i • lrow[start : start + d−i−1]&`,
whose pullback is whole-slice kernels (`dres` unchanged, `dlrow[slice'] += x_i • dres[slice]`,
`dx_i += dres[slice] · lrow[slice']`). Needed in NumLean (G22): `InjectiveView.axpy a src` (the
kernel `tensorAxpy a` exists; the API has only `+`, i.e. `a = 1`) and the entry-wise specification of
`+=`/axpy into a view (inside and outside the slice); then in NumLeanAD the rules of a slice update,
stated over the tensors (views never the differentiated variable, G22's design).

### E12. Aliases of the variable inlined at the top level of the reverse engine

A primitive over the tuple of its arguments sees `let mut s := st` as `have s := p.1`; the reverse
engine's top level made it a level of the chain, with a cotangent of its own seeded with `0` and
added back into `p.1`'s at the end: in `writeLayer.revDerivUpdate` the call `df dz (0, dx)` and two
whole-state adds per call. `Rev.inlineDiscrete` now also substitutes a value that is a variable or a
projection chain of one (`isAliasValue`), as `visit` already did under binders for a bare variable:
one add left (`dx.1 + da`, the genuine accumulation). Pins changed only in names and in
`let y := x; y + y` accumulating `dx + dy + dy` (PortedTest, NotationTest). A/B against master
`1d19542`: lstm Jacobian 1.02–1.05×, ode primal 1.12×, gradient 1.03×, the rest 0.97–1.01×; ba's
objective 0.89× reproducibly, but its generated C (`Ba.c`, `Json.c`) is byte-identical between the
two builds: a code-layout effect of the large executable, not the change (keep it in mind when a
gain or loss of about 10% shows on code that did not change).

### NumLean `132b211`: machine-word offsets and a machine counter for `Nat` loops (2026-11-18)

NumLean's fix of G27 (`IndexType.toUSize`, `HasFlatRepr.uget`/`uset`, `Tensor.get`/`set` by proved
`@[csimp]`, a `UInt64` counter for `for_all` over `Nat`); NumLeanAD builds unchanged, every eval
valid. `FinIndexBench` (÷ raw `USize`, before → after): 1D `Fin` 1.52 → 0.99, 2D `A[i, j]` 5.98 →
1.00 (`Fin` and `Idx64`), kmeans distance 5.79 → 1.47 (`Idx64` 7.05 → 1.85), `ofFn` over a product
2.16 → 1.96 (still open: the decode of `ofFn`), 2D `setElem` 2.19 → 0.75. GradBench suite A/B
(before → after, quiet): kmeans cost 2.98×, dir 2.62×; lstm objective 1.43×, Jacobian 1.10×; gmm
objective 1.14–1.20×, Jacobian 1.02×; ht 1.16–1.19×; det primal 1.14×, gradient 1.05×; ba
1.06–1.08×; llsq, lse 1.00× (1D loops, already fast); ode primal 0.94×.
