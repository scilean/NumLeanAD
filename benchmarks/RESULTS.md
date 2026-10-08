## fast

Partial section of the Phase 3 s6 spike run (three constant families only; the full `fast` run is owed to s8). Lean 4.34.1, sizes #[64, 128, 256, 512], modes forward, families let chain const, diamond const, zero chain, load average at start 5.39, 8.45, 8.72. ms: the timed region (synthesis plus the kernel check of the theorem), median of three; statement check: the kernel check of the statement alone, without a proof, outside the timed region, per completed size, median of three; synthesis: the synthesizer call alone, per completed size, median of three; normalization: the part of it spent in let normalization on emit, as the synthesizer reports it (`–` if it reports none), per completed size, median of three; gate: the quantity the exponent (64→512) and ms/binding (at the largest completed size) are computed on, `net` = ms minus the statement check, or `synthesis` for the deep-product families (left product, wide projections), where that difference is noise.

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | statement check | synthesis | normalization | gate | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| forward | let chain const | 176.8 | 324.2 | 424.7 | 834.7 | 8.8 / 8.9 / 8.6 / 14.7 | 112.2 / 206.6 / 234.9 / 438.5 | 17.7 / 24.2 / 18.9 / 26.5 | net | 0.76 | 1.60 | 6 | 2 | 939 |
| forward | diamond const | 141.4 | 268.5 | 443.7 | 916.6 | 5.6 / 7.9 / 13.0 / 10.9 | 85.6 / 133.9 / 260.3 / 512.1 | 14.6 / 15.6 / 24.5 / 30.6 | net | 0.91 | 1.77 | 6 | 2 | 939 |
| forward | zero chain | 135.4 | 276.7 | 601.3 | 1350.4 | 6.1 / 5.1 / 7.6 / 7.3 | 67.9 / 139.4 / 276.5 / 483.6 | 11.7 / 16.5 / 23.7 / 31.9 | net | 1.13 | 2.62 | 6 | 2 | 0 |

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
