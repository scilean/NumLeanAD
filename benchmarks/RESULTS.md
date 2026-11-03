## fast

Lean 4.34.1, sizes #[64, 128, 256, 512, 1024], modes forward, reverse, families all, 20000000,000 heartbeats per run, load average at start 0.16, 0.77, 1.86, at end 1.08, 1.06, 1.28, governor performance, pinned to CPUs 0-7, BENCH_DEEP_MAX = 512. ms: the timed region (synthesis plus the kernel check of the theorem), median of `BENCH_REPS` runs (`–`: a synthesis-only cell above `BENCH_DEEP_MAX`, a deep-product family measured by its synthesis alone, with no kernel check; `error`: a failure that is not the budget, its message on stderr); statement check: the kernel check of the statement alone, without a proof, outside the timed region, per completed size, median of `BENCH_REPS`; synthesis: the synthesizer call alone, per completed size, median of `BENCH_REPS`; normalization: the part of it spent in let normalization on emit, as the synthesizer reports it (`–` if it reports none), per completed size, median of `BENCH_REPS`; gate: the quantity the exponents and ms/binding (at the largest completed size) are computed on, `net` = ms minus the statement check, or `synthesis` for the deep-product families (left product, wide projections), where that difference is noise; exponent: fitted between n = 64 and 512 (the two largest completed sizes if either is missing); exponent 512→max: fitted between n = 512 and the largest completed size above 512 (`–` if there is none).
Machine: AMD Ryzen 9 9950X3D (16 cores / 32 threads, 91 GB RAM), CPUs 0-7 = one core complex with the 96 MB V-cache and no hyper-thread siblings; run 2026-11-03 16:57–17:16 (19 min), nothing else running; sizes 64…1024 (2048 dropped by the owner as unrealistic); all cells completed.

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | ms n=1024 | statement check | synthesis | normalization | gate | exponent | exponent 512→max | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| forward | let chain | 21.9 | 39.9 | 76.1 | 150.5 | 305.6 | 1.1 / 1.3 / 1.7 / 2.5 / 4.1 | 13.0 / 24.2 / 46.0 / 91.0 / 182.7 | 0.9 / 1.2 / 1.7 / 2.9 / 5.3 | net | 0.94 | 1.03 | 0.29 | 0 | 0 | 2048 |
| forward | left product | 197.1 | 1113.4 | 7593.3 | 59553.2 | – | 158.5 / 1016.6 / 7322.1 / 58831.2 / – | 18.1 / 31.7 / 61.7 / 121.0 / 235.4 | 2.4 / 4.1 / 7.8 / 15.0 / 29.0 | synthesis | 0.91 | 0.96 | 0.23 | 0 | 0 | 10 |
| forward | balanced product | 20.4 | 28.1 | 43.3 | 75.7 | 153.0 | 5.9 / 11.0 / 21.8 / 47.2 / 112.3 | 8.8 / 9.9 / 11.2 / 12.4 / 13.8 | 0.9 / 1.1 / 1.2 / 1.3 / 1.5 | net | 0.33 | 0.51 | 0.04 | 0 | 0 | 10 |
| forward | diamond | 22.0 | 39.6 | 75.5 | 147.7 | 295.4 | 1.1 / 1.2 / 1.5 / 2.2 / 3.5 | 13.2 / 24.2 / 46.4 / 90.9 / 182.2 | 0.9 / 1.2 / 1.8 / 2.9 / 5.4 | net | 0.93 | 1.00 | 0.29 | 0 | 0 | 2048 |
| forward | repeated squaring | 20.2 | 37.1 | 71.3 | 139.9 | 282.2 | 1.0 / 1.2 / 1.5 / 2.1 / 3.4 | 11.5 / 21.9 / 42.8 / 84.3 / 170.1 | 0.5 / 0.8 / 1.4 / 2.5 / 4.8 | net | 0.95 | 1.02 | 0.27 | 0 | 0 | 2048 |
| forward | wide projections | 259.9 | 1299.7 | 8311.3 | 62381.5 | – | 157.8 / 1038.7 / 7476.8 / 59232.8 / – | 46.7 / 94.1 / 204.0 / 476.7 / 1529.2 | 6.5 / 13.0 / 26.3 / 53.4 / 111.8 | synthesis | 1.12 | 1.68 | 1.49 | 0 | 0 | 6138 |
| forward | composition chain | 15.7 | 27.0 | 50.4 | 98.0 | 194.7 | 1.0 / 1.1 / 1.3 / 1.7 / 2.6 | 9.6 / 17.1 / 32.2 / 63.0 / 125.2 | 0.6 / 0.8 / 1.3 / 2.3 / 4.3 | net | 0.90 | 1.00 | 0.19 | 0 | 0 | 2048 |
| forward | let chain const | 26.3 | 45.8 | 86.0 | 166.3 | 331.9 | 1.1 / 1.3 / 1.7 / 2.4 / 3.9 | 15.7 / 27.0 / 49.9 / 95.9 / 189.0 | 2.6 / 3.0 / 3.8 / 5.4 / 8.7 | net | 0.90 | 1.00 | 0.32 | 6 | 2 | 1878 |
| forward | diamond const | 26.6 | 45.9 | 85.3 | 164.3 | 326.0 | 1.1 / 1.2 / 1.6 / 2.2 / 3.4 | 15.9 / 27.4 / 50.3 / 96.1 / 191.0 | 2.8 / 3.2 / 4.0 / 5.6 / 9.1 | net | 0.89 | 0.99 | 0.31 | 6 | 2 | 1878 |
| forward | repeated squaring const | 24.5 | 43.8 | 83.4 | 161.6 | 321.7 | 1.1 / 1.2 / 1.5 / 2.1 / 3.4 | 13.8 / 25.0 / 47.3 / 91.6 / 183.2 | 1.9 / 2.3 / 3.2 / 4.8 / 8.3 | net | 0.92 | 1.00 | 0.31 | 4 | 2 | 2048 |
| forward | balanced product const | 31.0 | 48.3 | 79.7 | 126.3 | 221.6 | 6.0 / 10.9 / 22.1 / 48.0 / 114.1 | 16.0 / 22.6 / 31.7 / 39.5 / 47.3 | 2.7 / 3.0 / 3.6 / 4.5 / 5.5 | net | 0.55 | 0.46 | 0.11 | 6 | 2 | 13 |
| forward | zero chain | 26.9 | 49.4 | 96.9 | 201.0 | 457.0 | 0.9 / 1.0 / 1.1 / 1.3 / 1.8 | 14.2 / 25.3 / 47.5 / 91.7 / 181.0 | 2.3 / 2.9 / 4.0 / 6.2 / 10.8 | net | 0.98 | 1.19 | 0.44 | 6 | 2 | 0 |
| forward | sum chain | 45.2 | 81.9 | 158.0 | 312.2 | 644.6 | 1.1 / 1.3 / 1.6 / 2.2 / 3.6 | 31.1 / 57.1 / 109.9 / 216.7 / 439.8 | 9.9 / 17.8 / 34.1 / 66.8 / 135.1 | net | 0.94 | 1.05 | 0.63 | 4 | 2 | 2050 |
| reverse | let chain | 243.7 | 569.6 | 1557.5 | 4835.6 | 17506.0 | 1.4 / 1.7 / 2.3 / 3.5 / 6.2 | 147.2 / 291.7 / 588.2 / 1199.9 / 2533.2 | 53.5 / 108.0 / 219.2 / 441.4 / 901.8 | net | 1.44 | 1.86 | 17.09 | 2 | 14 | 3072 |
| reverse | diamond | 258.4 | 592.6 | 1613.3 | 5134.5 | 18936.3 | 1.4 / 1.7 / 2.3 / 3.5 / 7.2 | 148.0 / 292.4 / 593.5 / 1213.7 / 2585.5 | 53.5 / 108.1 / 219.3 / 447.7 / 912.6 | net | 1.44 | 1.88 | 18.49 | 2 | 14 | 3072 |
| reverse | repeated squaring | 251.0 | 590.5 | 1617.0 | 5181.6 | 19214.8 | 1.5 / 1.8 / 2.5 / 4.1 / 7.7 | 150.5 / 295.2 / 600.2 / 1253.3 / 2692.9 | 75.9 / 152.2 / 308.5 / 631.5 / 1310.2 | net | 1.46 | 1.89 | 18.76 | 2 | 11 | 4096 |
| reverse | composition chain | 49.9 | 146.6 | 484.6 | 1798.6 | 7103.1 | 1.0 / 1.2 / 1.4 / 2.1 / 3.5 | 18.8 / 35.1 / 68.5 / 141.4 / 282.3 | 7.1 / 13.5 / 26.4 / 53.5 / 106.6 | net | 1.73 | 1.98 | 6.93 | 2 | 1 | 2048 |
| reverse | sum chain | 94.6 | 180.4 | 362.7 | 787.1 | 1830.4 | 1.5 / 1.8 / 2.3 / 3.4 / 6.1 | 70.4 / 134.4 / 263.9 / 535.0 / 1090.0 | 43.4 / 85.0 / 168.4 / 342.3 / 693.1 | net | 1.02 | 1.22 | 1.78 | 0 | 0 | 4100 |

## fix-check

phase-6/s4 (2026-10-16): the check of the fix (the lift's `hp₁` proved by the engine, `clmProof`), the step's dry run merged by hand; before = the `### current` rows of `## ab-phase4` (the same tree before the fix, load 0.95 → 2.20). This is the second run, quiet (load 1.47 → 2.26); a first run of the same tree started at load 8.75 (the harness's own rebuild of the tests finishing and another project's builds, decaying to 2.47) and gave 29.67 / 29.07 / 30.02 ms per binding at 512 on the three rows, exponents 1.57 / 1.41 / 1.46.

Lean 4.34.1, sizes #[64, 128, 256, 512], modes reverse, families let chain, diamond, repeated squaring, load average at start 1.47, 4.12, 6.85, at end 2.26, 3.51, 6.05, governor powersave, pinned to CPUs 0-11, BENCH_DEEP_MAX = 512. ms: the timed region (synthesis plus the kernel check of the theorem), median of `BENCH_REPS` runs (`–`: a synthesis-only cell above `BENCH_DEEP_MAX`, a deep-product family measured by its synthesis alone, with no kernel check; `error`: a failure that is not the budget, its message on stderr); statement check: the kernel check of the statement alone, without a proof, outside the timed region, per completed size, median of `BENCH_REPS`; synthesis: the synthesizer call alone, per completed size, median of `BENCH_REPS`; normalization: the part of it spent in let normalization on emit, as the synthesizer reports it (`–` if it reports none), per completed size, median of `BENCH_REPS`; gate: the quantity the exponents and ms/binding (at the largest completed size) are computed on, `net` = ms minus the statement check, or `synthesis` for the deep-product families (left product, wide projections), where that difference is noise; exponent: fitted between n = 64 and 512 (the two largest completed sizes if either is missing); exponent 512→max: fitted between n = 512 and the largest completed size above 512 (`–` if there is none).

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | statement check | synthesis | normalization | gate | exponent | exponent 512→max | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| reverse | let chain | 615.5 | 1372.3 | 5060.7 | 15380.6 | 3.3 / 4.7 / 7.8 / 8.5 | 375.0 / 722.6 / 1842.7 / 3726.7 | 131.4 / 255.5 / 652.1 / 1333.7 | net | 1.55 | – | 30.02 | 2 | 14 | 1536 |
| reverse | diamond | 926.4 | 3444.6 | 6536.2 | 16893.6 | 5.6 / 7.2 / 9.4 / 7.6 | 547.0 / 1781.6 / 2573.6 / 3293.8 | 189.9 / 652.8 / 826.5 / 1184.2 | net | 1.40 | – | 32.98 | 2 | 14 | 1536 |
| reverse | repeated squaring | 614.6 | 2241.9 | 4654.8 | 14251.3 | 3.5 / 6.0 / 5.7 / 11.3 | 362.8 / 1081.5 / 1899.4 / 3933.9 | 177.2 / 524.8 / 935.6 / 1915.3 | net | 1.51 | – | 27.81 | 2 | 11 | 2048 |

## profile

`benchmarks/Profile.lean` (phase-6/s3, 2026-10-16), one process per run, pinned to CPU 2 of a 12th Gen i7-1280P (performance core) unless said otherwise; the kernel column is `addDecl` as the consumer pays it (with `warn.sorry` on unless said otherwise). The runs with other cores busy are marked; their heartbeats are exact, their ms about 1.5× the quiet ones.

### reverse, quiet core, the kernel at the default maxRecDepth (512): the 1024 cells are the kernel's deep recursion

Profile: reverse, families let chain, diamond, sum chain, sizes #[512, 1024], 3 checks per cell (minimum), 2000000,000 heartbeats per run, Lean 4.34.1, load average at start 1.83 1.72 1.52, governor powersave, CPUs 2. Columns: synthesis ms, the emitter's ms and the engine's counters of one synthesis; output bindings = distinct `let` nodes of `f'`; f' objs, proof objs = distinct `Expr` objects by pointer (`Expr.numObjs`); kernel ms, kHb = the kernel check of `pre f' := proof`, minimum of 3 in ms with its thousands of heartbeats; statement ms, kHb = the check of `pre f'` alone, the same way; share = synthesis / kernel / statement in percent of their sum; an `exp n₁→n₂` row = the exponents between the family's last two completed sizes.

| mode | family | n | synthesis ms | emit ms | nodes | templates | rewrites | emit visits | isDefEq fallbacks | inst. syntheses | output bindings | f' objs | proof objs | kernel ms | kernel kHb | statement ms | statement kHb | share synthesis / kernel / statement |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| reverse | let chain | 512 | 2979.7 | 1054.6 | 2047 | 5 | 513 | 367639 | 2 | 4 | 1536 | 4632 | 1066944 | 13092.3 | 55373.0 | 7.6 | 60.0 | 19 / 81 / 0 % |
| reverse | let chain | 1024 | 6367.6 | 2160.8 | 4095 | 5 | 1025 | 735767 | 2 | 4 | 3072 | 9154 | 2133851 | error | error | 17.0 | 101.0 | – |
| reverse | let chain | exp 512→1024 | 1.10 | 1.03 | 1.00 | 0.00 | 1.00 | 1.00 | 0.00 | 0.00 | 1.00 | 0.98 | 1.00 | – | – | 1.16 | 0.76 | – |
| reverse | diamond | 512 | 4114.4 | 1432.2 | 2047 | 5 | 513 | 367639 | 2 | 4 | 1536 | 3702 | 1065518 | 13960.4 | 62631.0 | 7.8 | 58.0 | 23 / 77 / 0 % |
| reverse | diamond | 1024 | 7113.2 | 2311.3 | 4095 | 5 | 1025 | 735767 | 2 | 4 | 3072 | 7286 | 2130990 | error | error | 13.3 | 98.0 | – |
| reverse | diamond | exp 512→1024 | 0.79 | 0.69 | 1.00 | 0.00 | 1.00 | 1.00 | 0.00 | 0.00 | 1.00 | 0.98 | 1.00 | – | – | 0.77 | 0.75 | – |
| reverse | sum chain | 512 | 1467.4 | 965.1 | 515 | 3 | 0 | 327081 | 0 | 0 | 2052 | 5753 | 454889 | 598.7 | 3932.0 | 8.4 | 64.0 | 71 / 29 / 0 % |
| reverse | sum chain | 1024 | 2696.5 | 1703.5 | 1027 | 3 | 0 | 653225 | 0 | 0 | 4100 | 11326 | 907488 | 1675.1 | 9973.0 | 14.1 | 109.0 | 61 / 38 / 0 % |
| reverse | sum chain | exp 512→1024 | 0.88 | 0.82 | 1.00 | 0.00 | – | 1.00 | – | – | 1.00 | 0.98 | 1.00 | 1.48 | 1.34 | 0.74 | 0.77 | – |


load average at end 1.72 1.78 1.59

### reverse, the kernel at maxRecDepth 4096 (the harness since s3), another core busy

Profile: reverse, families let chain, diamond, sizes #[512, 1024], 3 checks per cell (minimum), 2000000,000 heartbeats per run, Lean 4.34.1, load average at start 4.22 3.96 3.51, governor powersave, CPUs 2. Columns: synthesis ms, the emitter's ms and the engine's counters of one synthesis; output bindings = distinct `let` nodes of `f'`; f' objs, proof objs = distinct `Expr` objects by pointer (`Expr.numObjs`); kernel ms, kHb = the kernel check of `pre f' := proof`, minimum of 3 in ms with its thousands of heartbeats; statement ms, kHb = the check of `pre f'` alone, the same way; share = synthesis / kernel / statement in percent of their sum; an `exp n₁→n₂` row = the exponents between the family's last two completed sizes.

| mode | family | n | synthesis ms | emit ms | nodes | templates | rewrites | emit visits | isDefEq fallbacks | inst. syntheses | output bindings | f' objs | proof objs | kernel ms | kernel kHb | statement ms | statement kHb | share synthesis / kernel / statement |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| reverse | let chain | 512 | 4902.1 | 1775.3 | 2047 | 5 | 513 | 367639 | 2 | 4 | 1536 | 4632 | 1066944 | 21734.5 | 55374.0 | 10.1 | 60.0 | 18 / 82 / 0 % |
| reverse | let chain | 1024 | 8066.4 | 2774.4 | 4095 | 5 | 1025 | 735767 | 2 | 4 | 3072 | 9154 | 2133851 | 83794.2 | 197818.0 | 17.6 | 101.0 | 9 / 91 / 0 % |
| reverse | let chain | exp 512→1024 | 0.72 | 0.64 | 1.00 | 0.00 | 1.00 | 1.00 | 0.00 | 0.00 | 1.00 | 0.98 | 1.00 | 1.95 | 1.84 | 0.80 | 0.76 | – |
| reverse | diamond | 512 | 3949.6 | 1378.6 | 2047 | 5 | 513 | 367639 | 2 | 4 | 1536 | 3702 | 1065518 | 16949.5 | 62632.0 | 9.8 | 58.0 | 19 / 81 / 0 % |
| reverse | diamond | 1024 | 7889.9 | 2720.2 | 4095 | 5 | 1025 | 735767 | 2 | 4 | 3072 | 7286 | 2130990 | 77654.5 | 226228.0 | 16.7 | 98.0 | 9 / 91 / 0 % |
| reverse | diamond | exp 512→1024 | 1.00 | 0.98 | 1.00 | 0.00 | 1.00 | 1.00 | 0.00 | 0.00 | 1.00 | 0.98 | 1.00 | 2.20 | 1.85 | 0.77 | 0.75 | – |


load average at end 2.82 3.83 3.91

### the same with warn.sorry off (no sorry scan in addDecl)

Profile: reverse, families let chain, diamond, sizes #[512, 1024], 3 checks per cell (minimum), warn.sorry off, 2000000,000 heartbeats per run, Lean 4.34.1, load average at start 2.61 3.71 3.87, governor powersave, CPUs 2. Columns: synthesis ms, the emitter's ms and the engine's counters of one synthesis; output bindings = distinct `let` nodes of `f'`; f' objs, proof objs = distinct `Expr` objects by pointer (`Expr.numObjs`); kernel ms, kHb = the kernel check of `pre f' := proof`, minimum of 3 in ms with its thousands of heartbeats; statement ms, kHb = the check of `pre f'` alone, the same way; share = synthesis / kernel / statement in percent of their sum; an `exp n₁→n₂` row = the exponents between the family's last two completed sizes.

| mode | family | n | synthesis ms | emit ms | nodes | templates | rewrites | emit visits | isDefEq fallbacks | inst. syntheses | output bindings | f' objs | proof objs | kernel ms | kernel kHb | statement ms | statement kHb | share synthesis / kernel / statement |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| reverse | let chain | 512 | 3697.4 | 1304.9 | 2047 | 5 | 513 | 367639 | 2 | 4 | 1536 | 4632 | 1066944 | 10392.3 | 39226.0 | 9.4 | 60.0 | 26 / 74 / 0 % |
| reverse | let chain | 1024 | 7912.2 | 2751.0 | 4095 | 5 | 1025 | 735767 | 2 | 4 | 3072 | 9154 | 2133851 | 47121.2 | 142919.0 | 16.7 | 101.0 | 14 / 86 / 0 % |
| reverse | let chain | exp 512→1024 | 1.10 | 1.08 | 1.00 | 0.00 | 1.00 | 1.00 | 0.00 | 0.00 | 1.00 | 0.98 | 1.00 | 2.18 | 1.87 | 0.82 | 0.76 | – |
| reverse | diamond | 512 | 4128.4 | 1424.3 | 2047 | 5 | 513 | 367639 | 2 | 4 | 1536 | 3702 | 1065518 | 11091.0 | 46465.0 | 9.8 | 58.0 | 27 / 73 / 0 % |
| reverse | diamond | 1024 | 8193.8 | 2855.5 | 4095 | 5 | 1025 | 735767 | 2 | 4 | 3072 | 7286 | 2130990 | 51523.1 | 171291.0 | 16.5 | 98.0 | 14 / 86 / 0 % |
| reverse | diamond | exp 512→1024 | 0.99 | 1.00 | 1.00 | 0.00 | 1.00 | 1.00 | 0.00 | 0.00 | 1.00 | 0.98 | 1.00 | 2.22 | 1.88 | 0.75 | 0.75 | – |


load average at end 2.84 3.15 3.55

### forward let chain, quiet core

Profile: forward, families let chain, sizes #[512, 1024], 3 checks per cell (minimum), 2000000,000 heartbeats per run, Lean 4.34.1, load average at start 3.19 2.09 1.69, governor powersave, CPUs 2. Columns: synthesis ms, the emitter's ms and the engine's counters of one synthesis; output bindings = distinct `let` nodes of `f'`; f' objs, proof objs = distinct `Expr` objects by pointer (`Expr.numObjs`); kernel ms, kHb = the kernel check of `pre f' := proof`, minimum of 3 in ms with its thousands of heartbeats; statement ms, kHb = the check of `pre f'` alone, the same way; share = synthesis / kernel / statement in percent of their sum; an `exp n₁→n₂` row = the exponents between the family's last two completed sizes.

| mode | family | n | synthesis ms | emit ms | nodes | templates | rewrites | emit visits | isDefEq fallbacks | inst. syntheses | output bindings | f' objs | proof objs | kernel ms | kernel kHb | statement ms | statement kHb | share synthesis / kernel / statement |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| forward | let chain | 512 | 276.2 | 9.3 | 513 | 2 | 0 | 464 | 0 | 0 | 1024 | 3656 | 133931 | 175.3 | 1080.0 | 7.3 | 49.0 | 60 / 38 / 2 % |
| forward | let chain | 1024 | 563.6 | 16.2 | 1025 | 2 | 0 | 464 | 0 | 0 | 2048 | 7240 | 267435 | 397.3 | 2133.0 | 13.4 | 83.0 | 58 / 41 / 1 % |
| forward | let chain | exp 512→1024 | 1.03 | 0.81 | 1.00 | 0.00 | – | 0.00 | – | – | 1.00 | 0.99 | 1.00 | 1.18 | 0.98 | 0.88 | 0.77 | – |


load average at end 3.25 2.12 1.70

### forward wide projections, one check per cell, heartbeat budget 20,000,000 kHb, on CPU 6 with other cores busy

Profile: forward, families wide projections, sizes #[512, 1024], 1 checks per cell (minimum), 20000000,000 heartbeats per run, Lean 4.34.1, load average at start 2.32 2.06 1.72, governor powersave, CPUs 6. Columns: synthesis ms, the emitter's ms and the engine's counters of one synthesis; output bindings = distinct `let` nodes of `f'`; f' objs, proof objs = distinct `Expr` objects by pointer (`Expr.numObjs`); kernel ms, kHb = the kernel check of `pre f' := proof`, minimum of 1 in ms with its thousands of heartbeats; statement ms, kHb = the check of `pre f'` alone, the same way; share = synthesis / kernel / statement in percent of their sum; an `exp n₁→n₂` row = the exponents between the family's last two completed sizes.

| mode | family | n | synthesis ms | emit ms | nodes | templates | rewrites | emit visits | isDefEq fallbacks | inst. syntheses | output bindings | f' objs | proof objs | kernel ms | kernel kHb | statement ms | statement kHb | share synthesis / kernel / statement |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| forward | wide projections | 512 | 2536.1 | 309.9 | 1534 | 5 | 0 | 21516 | 0 | 0 | 3066 | 5667 | 510976 | 269232.6 | 1227858.0 | 241896.3 | 1158682.0 | 0 / 52 / 47 % |
| forward | wide projections | 1024 | 5737.1 | 573.4 | 3070 | 5 | 0 | 43020 | 0 | 0 | 6138 | 11299 | 1284864 | 1702428.8 | 9286791.0 | 2477678.7 | 9016308.0 | 0 / 41 / 59 % |
| forward | wide projections | exp 512→1024 | 1.18 | 0.89 | 1.00 | 0.00 | – | 1.00 | – | – | 1.00 | 1.00 | 1.33 | 2.66 | 2.92 | 3.36 | 2.96 | – |


load average at end 3.05 9.33 11.01

### reverse at 512 after s4 (the lift's `hp₁` proved: no `sorry` term, no scan), quiet core

Before (the first subsection, the same core and settings): let chain 13092.3 ms / 55373 kHb, diamond 13960.4 ms / 62631 kHb; the `warn.sorry` off rows were 39226 / 46465 kHb. Instance syntheses 4 → 8: `Semiring`, `TopologicalSpace`, `AddCommMonoid` and `Module` of `ℝ` for the lemmas' leaves, constant in n.

Profile: reverse, families let chain, diamond, sizes #[512], 3 checks per cell (minimum), 2000000,000 heartbeats per run, Lean 4.34.1, load average at start 2.43 6.88 8.45, governor powersave, CPUs 2. Columns: synthesis ms, the emitter's ms and the engine's counters of one synthesis; output bindings = distinct `let` nodes of `f'`; f' objs, proof objs = distinct `Expr` objects by pointer (`Expr.numObjs`); kernel ms, kHb = the kernel check of `pre f' := proof`, minimum of 3 in ms with its thousands of heartbeats; statement ms, kHb = the check of `pre f'` alone, the same way; share = synthesis / kernel / statement in percent of their sum; an `exp n₁→n₂` row = the exponents between the family's last two completed sizes.

| mode | family | n | synthesis ms | emit ms | nodes | templates | rewrites | emit visits | isDefEq fallbacks | inst. syntheses | output bindings | f' objs | proof objs | kernel ms | kernel kHb | statement ms | statement kHb | share synthesis / kernel / statement |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| reverse | let chain | 512 | 2940.2 | 1046.3 | 2047 | 5 | 513 | 367639 | 2 | 8 | 1536 | 4632 | 1053294 | 10685.0 | 39230.0 | 7.4 | 60.0 | 22 / 78 / 0 % |
| reverse | diamond | 512 | 4455.5 | 1744.2 | 2047 | 5 | 513 | 367639 | 2 | 8 | 1536 | 3702 | 1051868 | 10080.8 | 46469.0 | 7.5 | 58.0 | 31 / 69 / 0 % |

load average at end 3.27 6.07 8.03

## ab-phase4

Reference 30ce847 (Phase 4), current fe0f6e0, sizes 64 128 256 512, rows: reverse let chain, diamond, repeated squaring, forward wide projections; `fast`, each tree run in turn per family, median of three; load average at start 0.95 1.41, at end 2.20 1.94, 1-minute load after each family 1.66 1.91 1.99 2.20; CPUs 0-11. Ratio: gate quantity (`net` = ms minus the statement check, `synthesis` for wide projections) and synthesis, current / reference.

### reference 30ce847

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | statement check | synthesis | normalization | gate | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| reverse | let chain | 499.1 | 1235.5 | 5556.8 | 17419.2 | 2.4 / 3.0 / 5.4 / 8.6 | 256.7 / 514.2 / 1503.5 / 3334.8 | 89.8 / 182.6 / 528.6 / 1082.9 | net | 1.71 | 34.01 | 2 | 10 | 1536 |
| reverse | diamond | 692.1 | 1725.6 | 5472.5 | 17845.5 | 3.4 / 4.0 / 5.3 / 8.2 | 350.2 / 707.0 / 1499.2 / 3098.0 | 122.0 / 251.4 / 520.3 / 1063.8 | net | 1.57 | 34.84 | 2 | 10 | 1536 |
| reverse | repeated squaring | 652.6 | 1673.3 | 4601.9 | 16296.4 | 3.5 / 4.3 / 7.1 / 9.8 | 347.3 / 692.9 / 1444.0 / 3229.2 | 169.0 / 340.0 / 700.0 / 1504.1 | net | 1.55 | 31.81 | 2 | 7 | 2048 |
| forward | wide projections | 620.2 | 3445.8 | 19858.9 | 146482.3 | 349.9 / 2306.1 / 18009.4 / 140842.2 | 107.1 / 247.4 / 482.1 / 1220.3 | 16.1 / 36.2 / 67.3 / 148.0 | synthesis | 1.17 | 2.38 | 0 | 0 | 3066 |

### current fe0f6e0

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | statement check | synthesis | normalization | gate | exponent | exponent 512→max | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| reverse | let chain | 708.3 | 1984.7 | 5104.3 | 17691.9 | 3.4 / 5.2 / 5.3 / 9.4 | 372.5 / 759.5 / 1619.6 / 3239.6 | 129.5 / 266.5 / 603.0 / 1110.4 | net | 1.55 | – | 34.54 | 2 | 10 | 1536 |
| reverse | diamond | 702.5 | 1886.8 | 5464.3 | 17785.0 | 3.7 / 4.8 / 5.5 / 10.4 | 362.3 / 766.1 / 1795.0 / 3147.5 | 127.6 / 269.4 / 606.6 / 1084.1 | net | 1.56 | – | 34.72 | 2 | 10 | 1536 |
| reverse | repeated squaring | 709.9 | 1636.1 | 5066.5 | 16619.6 | 3.7 / 5.5 / 5.6 / 9.9 | 387.5 / 735.1 / 1712.8 / 3256.8 | 191.3 / 365.5 / 812.6 / 1607.1 | net | 1.52 | – | 32.44 | 2 | 7 | 2048 |
| forward | wide projections | 596.1 | 3217.2 | 19894.9 | 146919.4 | 351.0 / 2413.5 / 17944.6 / 140061.6 | 113.6 / 239.0 / 534.1 / 1317.4 | 16.6 / 34.1 / 72.2 / 152.8 | synthesis | 1.18 | – | 2.57 | 0 | 0 | 3066 |

### ratio

| mode | benchmark | n | gate | reference (ms) | current (ms) | ratio | reference synthesis (ms) | current synthesis (ms) | ratio |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|
| reverse | let chain | 64 | net | 496.7 | 704.9 | 1.42 | 256.7 | 372.5 | 1.45 |
| reverse | let chain | 128 | net | 1232.5 | 1979.5 | 1.61 | 514.2 | 759.5 | 1.48 |
| reverse | let chain | 256 | net | 5551.4 | 5099.0 | 0.92 | 1503.5 | 1619.6 | 1.08 |
| reverse | let chain | 512 | net | 17410.6 | 17682.5 | 1.02 | 3334.8 | 3239.6 | 0.97 |
| reverse | diamond | 64 | net | 688.7 | 698.8 | 1.01 | 350.2 | 362.3 | 1.03 |
| reverse | diamond | 128 | net | 1721.6 | 1882.0 | 1.09 | 707.0 | 766.1 | 1.08 |
| reverse | diamond | 256 | net | 5467.2 | 5458.8 | 1.00 | 1499.2 | 1795.0 | 1.20 |
| reverse | diamond | 512 | net | 17837.3 | 17774.6 | 1.00 | 3098.0 | 3147.5 | 1.02 |
| reverse | repeated squaring | 64 | net | 649.1 | 706.2 | 1.09 | 347.3 | 387.5 | 1.12 |
| reverse | repeated squaring | 128 | net | 1669.0 | 1630.6 | 0.98 | 692.9 | 735.1 | 1.06 |
| reverse | repeated squaring | 256 | net | 4594.8 | 5060.9 | 1.10 | 1444.0 | 1712.8 | 1.19 |
| reverse | repeated squaring | 512 | net | 16286.6 | 16609.7 | 1.02 | 3229.2 | 3256.8 | 1.01 |
| forward | wide projections | 64 | synthesis | 107.1 | 113.6 | 1.06 | 107.1 | 113.6 | 1.06 |
| forward | wide projections | 128 | synthesis | 247.4 | 239.0 | 0.97 | 247.4 | 239.0 | 0.97 |
| forward | wide projections | 256 | synthesis | 482.1 | 534.1 | 1.11 | 482.1 | 534.1 | 1.11 |
| forward | wide projections | 512 | synthesis | 1220.3 | 1317.4 | 1.08 | 1220.3 | 1317.4 | 1.08 |

## spike-rev-full

Lean 4.34.1, sizes #[32, 64, 128], modes reverse, families all, 200000,000 heartbeats per run, load average at start 2.46, 3.01, 2.93. ms: the timed region (synthesis plus the kernel check of the theorem), median of three; statement check: the kernel check of the statement alone, without a proof, outside the timed region, per completed size, median of three; synthesis: the synthesizer call alone, per completed size, median of three; normalization: the part of it spent in let normalization on emit, as the synthesizer reports it (`–` if it reports none), per completed size, median of three; gate: the quantity the exponent (64→512) and ms/binding (at the largest completed size) are computed on, `net` = ms minus the statement check, or `synthesis` for the deep-product families (left product, wide projections), where that difference is noise.

| mode | benchmark | ms n=32 | ms n=64 | ms n=128 | statement check | synthesis | normalization | gate | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| reverse | let chain | 767.4 | 9748.3 | 83760.8 | 2.2 / 4.1 / 8.1 | 162.7 / 1587.3 / 13893.9 | – / – / – | net | 3.10 | 654.32 | – | – | 384 |
| reverse | diamond | 1626.3 | 9001.2 | 47106.1 | 8.1 / 3.2 / 6.7 | 455.9 / 2493.3 / 9361.9 | – / – / – | net | 2.39 | 367.96 | – | – | 384 |
| reverse | repeated squaring | 1532.9 | 6889.7 | 36394.2 | 4.8 / 5.0 / 3.9 | 352.5 / 1590.7 / 8017.5 | – / – / – | net | 2.40 | 284.30 | – | – | 512 |

## spike-rev-proj

Lean 4.34.1, sizes #[64, 128, 256, 512], modes reverse, families all, load average at start 3.24, 3.32, 3.01. ms: the timed region (synthesis plus the kernel check of the theorem), median of three; statement check: the kernel check of the statement alone, without a proof, outside the timed region, per completed size, median of three; synthesis: the synthesizer call alone, per completed size, median of three; normalization: the part of it spent in let normalization on emit, as the synthesizer reports it (`–` if it reports none), per completed size, median of three; gate: the quantity the exponent (64→512) and ms/binding (at the largest completed size) are computed on, `net` = ms minus the statement check, or `synthesis` for the deep-product families (left product, wide projections), where that difference is noise.

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | statement check | synthesis | normalization | gate | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| reverse | let chain | 503.1 | 1337.3 | 2068.2 | 7218.4 | 5.9 / 7.5 / 5.0 / 7.4 | 139.7 / 309.4 / 356.0 / 844.6 | – / – / – / – | net | 1.29 | 14.08 | – | – | 1536 |
| reverse | diamond | 308.6 | 746.6 | 2051.5 | 6559.2 | 3.9 / 4.1 / 5.0 / 7.5 | 84.0 / 165.1 / 347.6 / 803.1 | – / – / – / – | net | 1.48 | 12.80 | – | – | 1536 |
| reverse | repeated squaring | 311.5 | 771.1 | 3036.7 | 6639.1 | 3.9 / 4.3 / 5.5 / 6.6 | 81.5 / 163.8 / 536.5 / 798.4 | – / – / – / – | net | 1.48 | 12.95 | – | – | 2048 |

## spike-final

Lean 4.34.1, sizes #[64, 128, 256, 512], modes forward, families let chain const, diamond const, zero chain, load average at start 5.39, 8.45, 8.72. ms: the timed region (synthesis plus the kernel check of the theorem), median of three; statement check: the kernel check of the statement alone, without a proof, outside the timed region, per completed size, median of three; synthesis: the synthesizer call alone, per completed size, median of three; normalization: the part of it spent in let normalization on emit, as the synthesizer reports it (`–` if it reports none), per completed size, median of three; gate: the quantity the exponent (64→512) and ms/binding (at the largest completed size) are computed on, `net` = ms minus the statement check, or `synthesis` for the deep-product families (left product, wide projections), where that difference is noise.

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | statement check | synthesis | normalization | gate | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| forward | let chain const | 238.5 | 420.5 | 1396.1 | 4090.6 | 7.3 / 7.4 / 25.7 / 18.2 | 155.2 / 279.3 / 712.1 / 2833.7 | – / – / – / – | net | 1.38 | 7.95 | – | – | 939 |
| forward | diamond const | 334.0 | 660.7 | 1104.5 | 1912.6 | 9.7 / 11.0 / 7.7 / 9.8 | 216.3 / 427.0 / 648.4 / 1112.3 | – / – / – / – | net | 0.85 | 3.72 | – | – | 939 |
| forward | zero chain | 3062.5 | 13415.4 | 101214.1 | 411952.9 | 5.3 / 4.9 / 10.8 / 11.9 | 2242.7 / 9403.6 / 75032.8 / 274572.8 | – / – / – / – | net | 2.36 | 804.57 | – | – | 0 |

## fast-raw

Lean 4.34.1, sizes #[64, 128, 256, 512], modes forward, families all, load average at start 7.69, 7.31, 6.85, at the end 5.31, 4.45, 4.36 (other builds ran throughout: a loaded run, no gate verdict; the quiet-machine run is still owed). ms: the timed region (synthesis plus the kernel check of the theorem), median of three; statement check: the kernel check of the statement alone, without a proof, outside the timed region, per completed size, median of three; synthesis: the synthesizer call alone, per completed size, median of three; normalization: the part of it spent in let normalization on emit, as the synthesizer reports it (`–` if it reports none), per completed size, median of three; gate: the quantity the exponent (64→512) and ms/binding (at the largest completed size) are computed on, `net` = ms minus the statement check, or `synthesis` for the deep-product families (left product, wide projections), where that difference is noise.

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | statement check | synthesis | normalization | gate | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| forward | let chain | 39.0 | 69.6 | 139.3 | 302.4 | 2.9 / 4.0 / 6.5 / 10.3 | 19.8 / 35.2 / 73.6 / 152.7 | – / – / – / – | net | 1.01 | 0.57 | 0 | 0 | 2564 |
| forward | left product | 427.9 | 1989.2 | 38626.9 | 238526.6 | 305.4 / 4940.7 / 29072.2 / 154471.4 | 27.5 / 40.6 / 263.4 / 377.4 | – / – / – / – | synthesis | 1.26 | 0.74 | 0 | 0 | 3595 |
| forward | balanced product | 82.2 | 110.5 | 169.7 | 266.2 | 28.8 / 52.6 / 96.0 / 192.2 | 26.7 / 28.0 / 30.0 / 29.5 | – / – / – / – | net | 0.16 | 0.14 | 0 | 0 | 196 |
| forward | diamond | 84.4 | 163.0 | 338.7 | 659.6 | 6.7 / 9.3 / 16.2 / 20.9 | 41.3 / 82.5 / 180.3 / 307.4 | – / – / – / – | net | 1.01 | 1.25 | 0 | 0 | 532 |
| forward | repeated squaring | 77.9 | 131.7 | 252.6 | 407.6 | 6.4 / 7.9 / 11.1 / 14.5 | 37.7 / 66.3 / 126.5 / 206.0 | – / – / – / – | net | 0.82 | 0.77 | 0 | 0 | 522 |
| forward | wide projections | 821.3 | 2393.7 | 20051.0 | 219089.8 | 725.7 / 1781.0 / 17737.7 / 198300.9 | 94.2 / 133.9 / 356.0 / 757.9 | – / – / – / – | synthesis | 1.00 | 1.48 | 0 | 0 | 6640 |
| forward | composition chain | 46.6 | 78.4 | 152.6 | 303.6 | 5.1 / 6.6 / 9.6 / 25.5 | 23.4 / 40.4 / 80.8 / 157.8 | – / – / – / – | net | 0.91 | 0.54 | 0 | 0 | 527 |

## spike-packing

Lean 4.34.1, sizes #[64, 128, 256, 512], modes forward, families let chain, diamond, 200000,000 heartbeats per run

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| forward | let chain | 1610.5 | 12471.7 | 133958.7 | timeout | 3.43 | 523.28 | – | – | 36991 |
| forward | diamond | 651.0 | 3593.6 | 23307.5 | timeout | 2.70 | 91.04 | – | – | 4860 |

## spike-fnvars

Lean 4.34.1, sizes #[64, 128, 256, 512], modes forward, families let chain, diamond, 200000,000 heartbeats per run

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| forward | let chain | 31.0 | 63.7 | 161.0 | 485.3 | 1.32 | 0.95 | – | – | 2564 |
| forward | diamond | 26.2 | 45.7 | 85.2 | 169.0 | 0.90 | 0.33 | – | – | 532 |

## spike-fnvars-eq

Lean 4.34.1, sizes #[64, 128, 256, 512], modes forward, families let chain, diamond, 200000,000 heartbeats per run

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| forward | let chain | 36.9 | 67.8 | 132.2 | 270.1 | 0.96 | 0.53 | – | – | 2564 |
| forward | diamond | 36.3 | 66.2 | 129.6 | 260.3 | 0.95 | 0.51 | – | – | 532 |

## naive

Lean 4.34.1, sizes #[8, 16, 32, 64], modes forward, reverse, families all

| mode | benchmark | ms n=8 | ms n=16 | ms n=32 | ms n=64 | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| forward | let chain | 120.7 | 576.4 | 3979.5 | 42332.9 | 3.41 | 661.45 | – | – | 2779 |
| forward | left product | 45.7 | 87.5 | 250.7 | 819.6 | 1.71 | 12.81 | – | – | 395 |
| forward | balanced product | 52.0 | 82.6 | 140.2 | 253.9 | 0.86 | 3.97 | – | – | 261 |
| forward | diamond | 159.9 | 318.4 | 1068.5 | 5832.7 | 2.45 | 91.14 | – | – | 766 |
| forward | repeated squaring | 82.9 | 194.7 | 769.8 | 3739.7 | 2.28 | 58.43 | – | – | 516 |
| forward | wide projections | 325.6 | 1726.6 | 37357.2 | 187055.2 | 2.32 | 2922.74 | – | – | 5352 |
| forward | composition chain | 41.4 | 66.0 | 114.6 | 218.0 | 0.93 | 3.41 | – | – | 75 |
| reverse | let chain | 269.0 | 1616.6 | 19257.1 | 297969.9 | 3.95 | 4655.78 | – | – | 15327 |
| reverse | diamond | 203.5 | 830.6 | 5854.7 | 50847.3 | 3.12 | 794.49 | – | – | 2090 |
| reverse | repeated squaring | 84.1 | 247.1 | 1446.1 | 34572.8 | 4.58 | 540.20 | – | – | 1469 |
| reverse | composition chain | 16.1 | 28.3 | 61.3 | 158.4 | 1.37 | 2.48 | – | – | 77 |
