## fast

Lean 4.34.1, sizes #[64, 128, 256, 512], modes forward, reverse, families all, load average at start 6.11, 4.94, 4.33. ms: the timed region (synthesis plus the kernel check of the theorem), median of three; statement check: the kernel check of the statement alone, without a proof, outside the timed region, per completed size, median of three; synthesis: the synthesizer call alone, per completed size, median of three; normalization: the part of it spent in let normalization on emit, as the synthesizer reports it (`–` if it reports none), per completed size, median of three; gate: the quantity the exponent (64→512) and ms/binding (at the largest completed size) are computed on, `net` = ms minus the statement check, or `synthesis` for the deep-product families (left product, wide projections), where that difference is noise.

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | statement check | synthesis | normalization | gate | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| forward | let chain | 150.5 | 235.2 | 426.2 | 798.6 | 7.0 / 6.1 / 10.3 / 10.9 | 89.6 / 143.1 / 252.0 / 443.7 | 6.6 / 7.1 / 9.6 / 14.7 | net | 0.82 | 1.54 | 0 | 0 | 1024 |
| forward | left product | 709.1 | 5283.8 | 36728.8 | 150262.7 | 650.6 / 5511.8 / 27379.5 / 174079.8 | 70.2 / 140.7 / 158.3 / 183.2 | 9.4 / 18.8 / 21.1 / 23.3 | synthesis | 0.46 | 0.36 | 0 | 0 | 10 |
| forward | balanced product | 55.9 | 78.1 | 119.5 | 204.3 | 16.7 / 30.6 / 57.8 / 168.5 | 23.8 / 27.2 / 30.4 / 32.8 | 2.6 / 3.0 / 3.4 / 3.7 | net | 0.96 | 0.07 | 0 | 0 | 10 |
| forward | diamond | 74.7 | 128.8 | 237.7 | 382.1 | 3.7 / 4.0 / 4.4 / 6.0 | 42.7 / 75.6 / 143.6 / 224.4 | 2.9 / 3.9 / 5.5 / 7.5 | net | 0.80 | 0.73 | 0 | 0 | 1024 |
| forward | repeated squaring | 56.8 | 113.1 | 243.7 | 503.3 | 3.2 / 3.9 / 5.5 / 6.8 | 31.1 / 63.3 / 137.7 / 288.8 | 1.5 / 2.5 / 4.5 / 8.9 | net | 1.07 | 0.97 | 0 | 0 | 1024 |
| forward | wide projections | 761.1 | 2673.0 | 13250.8 | 120766.0 | 366.2 / 1550.5 / 14668.5 / 157151.5 | 150.0 / 214.1 / 337.3 / 827.9 | 22.7 / 32.6 / 47.2 / 96.6 | synthesis | 0.82 | 1.62 | 0 | 0 | 3066 |
| forward | composition chain | 30.6 | 53.3 | 100.9 | 192.0 | 2.1 / 2.3 / 2.8 / 3.6 | 18.0 / 32.1 / 60.7 / 118.3 | 1.2 / 1.7 / 2.7 / 4.7 | net | 0.91 | 0.37 | 0 | 0 | 1024 |
| forward | let chain const | 56.0 | 91.7 | 173.1 | 338.6 | 2.4 / 2.8 / 3.5 / 5.1 | 32.3 / 52.2 / 97.0 / 185.7 | 5.4 / 6.0 / 8.0 / 11.5 | net | 0.88 | 0.65 | 6 | 2 | 939 |
| forward | diamond const | 52.1 | 92.6 | 182.8 | 391.0 | 2.3 / 2.6 / 3.7 / 5.2 | 30.8 / 53.5 / 101.0 / 217.4 | 5.5 / 6.6 / 8.7 / 13.6 | net | 0.98 | 0.75 | 6 | 2 | 939 |
| forward | repeated squaring const | 56.9 | 94.9 | 169.9 | 383.0 | 2.6 / 2.7 / 3.2 / 6.5 | 31.3 / 51.8 / 92.6 / 197.0 | 4.5 / 5.2 / 6.8 / 10.5 | net | 0.93 | 0.74 | 4 | 2 | 1024 |
| forward | balanced product const | 96.5 | 149.4 | 270.3 | 407.6 | 19.3 / 34.1 / 82.0 / 149.7 | 49.2 / 68.2 / 104.1 / 129.4 | 8.6 / 9.6 / 12.5 / 15.4 | net | 0.58 | 0.50 | 6 | 2 | 13 |
| forward | zero chain | 81.2 | 149.4 | 296.1 | 675.9 | 2.9 / 3.3 / 3.7 / 5.1 | 41.7 / 74.7 / 141.2 / 282.3 | 7.1 / 9.0 / 12.4 / 19.5 | net | 1.03 | 1.31 | 6 | 2 | 0 |
| reverse | let chain | 1088.1 | 2330.5 | 6753.9 | 18878.1 | 4.8 / 6.6 / 7.9 / 7.7 | 566.1 / 929.0 / 2093.1 / 3971.2 | 191.7 / 323.5 / 697.0 / 1321.3 | net | 1.37 | 36.86 | 2 | 10 | 1536 |
| reverse | diamond | 676.9 | 2658.6 | 7415.9 | 17317.3 | 3.1 / 6.2 / 8.0 / 15.2 | 324.9 / 840.7 / 2109.6 / 4093.4 | 111.2 / 300.3 / 704.9 / 1431.2 | net | 1.56 | 33.79 | 2 | 10 | 1536 |
| reverse | repeated squaring | 1110.6 | 2339.7 | 6925.9 | 14878.8 | 5.1 / 6.5 / 8.7 / 14.3 | 583.5 / 1028.6 / 2051.7 / 2762.5 | 270.3 / 491.0 / 954.5 / 1283.0 | net | 1.25 | 29.03 | 2 | 7 | 2048 |
| reverse | composition chain | 169.8 | 472.2 | 1717.6 | 5841.9 | 3.8 / 4.3 / 5.2 / 6.7 | 61.3 / 108.2 / 248.8 / 426.2 | 23.4 / 42.4 / 97.6 / 163.0 | net | 1.71 | 11.40 | 2 | 1 | 1024 |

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
