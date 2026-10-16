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

## fast

Lean 4.34.1, sizes #[64, 128, 256, 512], modes forward, reverse, families all, load average at start 3.16, 4.40, 4.74, at the end 2.74, 3.25, 3.44 (another project's tests ran on one core throughout: a loaded run, load average above 2, so no gate verdict; the quiet-machine run is still owed). ms: the timed region (synthesis plus the kernel check of the theorem), median of three; statement check: the kernel check of the statement alone, without a proof, outside the timed region, per completed size, median of three; synthesis: the synthesizer call alone, per completed size, median of three; normalization: the part of it spent in let normalization on emit, as the synthesizer reports it (`–` if it reports none), per completed size, median of three; gate: the quantity the exponent (64→512) and ms/binding (at the largest completed size) are computed on, `net` = ms minus the statement check, or `synthesis` for the deep-product families (left product, wide projections), where that difference is noise.

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | statement check | synthesis | normalization | gate | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| forward | let chain | 70.4 | 125.2 | 238.8 | 552.0 | 3.5 / 4.3 / 5.3 / 9.4 | 42.0 / 75.5 / 144.2 / 327.1 | 2.8 / 3.6 / 5.5 / 10.2 | net | 1.01 | 1.06 | 0 | 0 | 1024 |
| forward | left product | 717.8 | 3484.4 | 23411.6 | 181971.0 | 510.0 / 3247.0 / 17512.3 / 176776.8 | 70.3 / 103.6 / 194.5 / 313.7 | 9.3 / 13.6 / 25.2 / 38.8 | synthesis | 0.72 | 0.61 | 0 | 0 | 10 |
| forward | balanced product | 67.2 | 98.1 | 156.2 | 283.2 | 20.6 / 39.1 / 82.8 / 181.2 | 29.4 / 35.0 / 41.4 / 49.0 | 3.2 / 3.8 / 4.6 / 5.3 | net | 0.38 | 0.20 | 0 | 0 | 10 |
| forward | diamond | 89.8 | 157.6 | 258.8 | 498.0 | 4.2 / 4.7 / 4.8 / 6.7 | 54.1 / 95.9 / 162.8 / 309.4 | 3.5 / 4.6 / 6.3 / 10.1 | net | 0.84 | 0.96 | 0 | 0 | 1024 |
| forward | repeated squaring | 63.4 | 112.2 | 222.3 | 423.6 | 3.3 / 3.7 / 4.4 / 6.3 | 36.3 / 66.7 / 132.7 / 253.4 | 1.8 / 2.6 / 4.3 / 7.5 | net | 0.93 | 0.82 | 0 | 0 | 1024 |
| forward | wide projections | 819.2 | 3845.5 | 24200.1 | 193297.7 | 461.1 / 3111.9 / 22359.5 / 183351.2 | 152.5 / 326.0 / 686.7 / 1781.8 | 22.1 / 47.1 / 91.3 / 206.6 | synthesis | 1.18 | 3.48 | 0 | 0 | 3066 |
| forward | composition chain | 52.8 | 85.8 | 155.5 | 297.9 | 3.3 / 3.4 / 4.0 / 5.1 | 31.8 / 54.8 / 99.4 / 191.2 | 2.0 / 2.7 / 4.1 / 7.1 | net | 0.85 | 0.57 | 0 | 0 | 1024 |
| forward | let chain const | 83.7 | 145.4 | 284.9 | 543.2 | 3.6 / 4.0 / 5.9 / 7.5 | 49.9 / 85.8 / 164.6 / 310.0 | 8.3 / 9.5 / 12.7 / 18.0 | net | 0.91 | 1.05 | 6 | 2 | 939 |
| forward | diamond const | 81.8 | 141.0 | 266.6 | 542.8 | 3.3 / 4.0 / 4.9 / 7.9 | 49.3 / 83.5 / 155.6 / 316.2 | 8.7 / 9.8 / 12.8 / 19.0 | net | 0.92 | 1.04 | 6 | 2 | 939 |
| forward | repeated squaring const | 90.7 | 163.2 | 332.5 | 617.0 | 4.0 / 4.8 / 5.8 / 6.6 | 51.6 / 92.8 / 189.4 / 359.5 | 7.1 / 8.8 / 12.9 / 19.9 | net | 0.94 | 1.19 | 4 | 2 | 1024 |
| forward | balanced product const | 97.6 | 145.0 | 270.0 | 363.3 | 18.3 / 35.8 / 66.4 / 131.8 | 51.2 / 69.2 / 111.8 / 120.5 | 8.8 / 9.5 / 13.0 / 14.1 | net | 0.51 | 0.45 | 6 | 2 | 13 |
| forward | zero chain | 80.8 | 148.8 | 298.4 | 739.6 | 2.9 / 3.1 / 3.4 / 5.2 | 43.0 / 77.2 / 146.5 / 310.7 | 7.1 / 9.0 / 12.3 / 20.5 | net | 1.08 | 1.43 | 6 | 2 | 0 |
| forward | sum chain | 177.3 | 329.3 | 538.2 | 1033.6 | 4.7 / 5.3 / 5.0 / 7.2 | 119.7 / 226.0 / 377.3 / 702.5 | 37.2 / 69.5 / 112.5 / 210.0 | net | 0.86 | 2.00 | 4 | 2 | 1026 |
| reverse | let chain | 892.1 | 2282.2 | 7222.1 | 23288.8 | 4.9 / 6.7 / 6.9 / 11.3 | 470.5 / 955.3 / 2051.2 / 4147.0 | 163.0 / 332.7 / 733.3 / 1421.8 | net | 1.57 | 45.46 | 2 | 10 | 1536 |
| reverse | diamond | 1044.0 | 2805.6 | 7231.9 | 24121.1 | 4.7 / 6.4 / 9.8 / 13.2 | 495.4 / 1107.5 / 2207.5 / 4758.8 | 172.2 / 385.5 / 741.8 / 1680.6 | net | 1.51 | 47.09 | 2 | 10 | 1536 |
| reverse | repeated squaring | 1157.9 | 2472.3 | 6676.8 | 21668.4 | 6.0 / 6.0 / 7.8 / 15.5 | 585.0 / 1075.6 / 2206.6 / 4301.0 | 285.3 / 526.0 / 1044.6 / 2070.5 | net | 1.41 | 42.29 | 2 | 7 | 2048 |
| reverse | composition chain | 201.7 | 570.0 | 1672.3 | 5844.3 | 4.6 / 4.7 / 5.3 / 8.0 | 75.0 / 139.4 / 227.8 / 441.0 | 27.9 / 52.6 / 86.4 / 163.0 | net | 1.63 | 11.40 | 2 | 1 | 1024 |
| reverse | sum chain | 374.7 | 770.5 | 1253.5 | 2645.0 | 6.7 / 6.2 / 7.4 / 11.6 | 270.8 / 541.4 / 844.0 / 1686.5 | 164.2 / 332.7 / 516.6 / 1041.3 | net | 0.95 | 5.14 | 0 | 0 | 2052 |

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
