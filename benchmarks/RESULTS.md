## fast

Lean 4.34.1, sizes #[64, 128, 256, 512], modes forward, families all, load average at start 3.90, 4.37, 5.69. ms: the timed region (synthesis plus the kernel check of the theorem), median of three; statement check: the kernel check of the statement alone, without a proof, outside the timed region, per completed size, median of three; synthesis: the synthesizer call alone, per completed size, median of three; gate: the quantity the exponent (64→512) and ms/binding (at the largest completed size) are computed on, `net` = ms minus the statement check, or `synthesis` for the deep-product families (left product, wide projections), where that difference is noise.

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | statement check | synthesis | gate | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| forward | let chain | 106.8 | 195.6 | 444.8 | 812.2 | 8.3 / 16.8 / 16.5 / 38.9 | 56.9 / 94.8 / 194.8 / 363.4 | net | 0.99 | 1.51 | 0 | 0 | 2564 |
| forward | left product | 1238.8 | 4153.5 | 55801.9 | 238574.8 | 668.6 / 6561.2 / 35995.2 / 351697.0 | 71.2 / 76.1 / 357.8 / 363.5 | synthesis | 0.78 | 0.71 | 0 | 0 | 3595 |
| forward | balanced product | 230.4 | 270.8 | 496.9 | 882.0 | 68.6 / 212.9 / 315.7 / 742.5 | 75.1 / 69.2 / 87.0 / 96.1 | net | 0.93 | 0.27 | 0 | 0 | 196 |
| forward | diamond | 239.4 | 486.4 | 732.9 | 864.7 | 15.4 / 20.8 / 28.1 / 40.0 | 131.5 / 302.0 / 350.0 / 361.9 | net | 0.63 | 1.61 | 0 | 0 | 532 |
| forward | repeated squaring | 175.2 | 262.3 | 331.6 | 655.3 | 13.5 / 11.9 / 13.7 / 29.1 | 88.2 / 130.0 / 168.7 / 321.6 | net | 0.65 | 1.22 | 0 | 0 | 522 |
| forward | wide projections | 2043.3 | 8293.2 | 70130.2 | 565557.0 | 1330.5 / 6285.7 / 60217.7 / 519228.3 | 188.0 / 387.3 / 809.4 / 3374.3 | synthesis | 1.39 | 6.59 | 0 | 0 | 6640 |
| forward | composition chain | 53.9 | 76.2 | 133.1 | 274.2 | 5.8 / 6.3 / 8.7 / 14.9 | 26.9 / 38.7 / 70.8 / 132.8 | net | 0.81 | 0.51 | 0 | 0 | 527 |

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
