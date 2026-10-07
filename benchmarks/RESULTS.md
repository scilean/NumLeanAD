## fast-raw

Lean 4.34.1, sizes #[64, 128, 256, 512], modes forward, families all, load average at start 5.38, 5.16, 5.11, at the end 6.06, 6.77, 6.26 (other builds ran throughout: a loaded run, no gate verdict; the quiet-machine run is still owed). ms: the timed region (synthesis plus the kernel check of the theorem), median of three; statement check: the kernel check of the statement alone, without a proof, outside the timed region, per completed size, median of three; synthesis: the synthesizer call alone, per completed size, median of three; normalization: the part of it spent in let normalization on emit, as the synthesizer reports it (`–` if it reports none), per completed size, median of three; gate: the quantity the exponent (64→512) and ms/binding (at the largest completed size) are computed on, `net` = ms minus the statement check, or `synthesis` for the deep-product families (left product, wide projections), where that difference is noise.

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | statement check | synthesis | normalization | gate | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| forward | let chain | 78.5 | 132.5 | 259.4 | 693.2 | 6.2 / 7.7 / 16.0 / 18.1 | 40.4 / 70.0 / 132.2 / 344.8 | – / – / – / – | net | 1.07 | 1.32 | 0 | 0 | 2564 |
| forward | left product | 645.0 | 3495.0 | 31042.1 | 235871.7 | 484.6 / 3279.5 / 26467.9 / 208125.2 | 37.1 / 61.9 / 235.3 / 330.2 | – / – / – / – | synthesis | 1.05 | 0.64 | 0 | 0 | 3595 |
| forward | balanced product | 72.4 | 88.5 | 128.9 | 246.2 | 26.4 / 35.8 / 78.8 / 157.3 | 22.9 / 23.1 / 21.6 / 26.6 | – / – / – / – | net | 0.32 | 0.17 | 0 | 0 | 196 |
| forward | diamond | 49.8 | 86.8 | 163.0 | 413.7 | 3.7 / 4.9 / 7.2 / 16.0 | 25.7 / 45.7 / 85.9 / 204.5 | – / – / – / – | net | 1.04 | 0.78 | 0 | 0 | 532 |
| forward | repeated squaring | 59.1 | 103.4 | 165.4 | 453.1 | 4.7 / 5.9 / 7.5 / 26.2 | 28.6 / 52.0 / 85.3 / 218.0 | – / – / – / – | net | 0.99 | 0.83 | 0 | 0 | 522 |
| forward | wide projections | 1327.8 | 5539.9 | 34569.2 | 234217.8 | 781.8 / 2259.4 / 31724.3 / 254585.1 | 155.4 / 241.1 / 470.9 / 940.7 | – / – / – / – | synthesis | 0.87 | 1.84 | 0 | 0 | 6640 |
| forward | composition chain | 51.2 | 76.8 | 130.6 | 318.8 | 5.3 / 6.2 / 8.6 / 25.0 | 25.6 / 39.8 / 68.4 / 164.1 | – / – / – / – | net | 0.89 | 0.57 | 0 | 0 | 527 |

## fast

Lean 4.34.1, sizes #[64, 128, 256, 512], modes forward, families all, load average at start 5.38, 5.16, 5.11, at the end 6.06, 6.77, 6.26 (other builds ran throughout: a loaded run, no gate verdict; the quiet-machine run is still owed). ms: the timed region (synthesis plus the kernel check of the theorem), median of three; statement check: the kernel check of the statement alone, without a proof, outside the timed region, per completed size, median of three; synthesis: the synthesizer call alone, per completed size, median of three; normalization: the part of it spent in let normalization on emit, as the synthesizer reports it (`–` if it reports none), per completed size, median of three; gate: the quantity the exponent (64→512) and ms/binding (at the largest completed size) are computed on, `net` = ms minus the statement check, or `synthesis` for the deep-product families (left product, wide projections), where that difference is noise.

| mode | benchmark | ms n=64 | ms n=128 | ms n=256 | ms n=512 | statement check | synthesis | normalization | gate | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| forward | let chain | 165.1 | 311.0 | 494.9 | 1017.4 | 6.9 / 7.4 / 8.2 / 10.6 | 108.8 / 212.9 / 353.8 / 558.3 | 43.1 / 88.0 / 155.9 / 224.3 | net | 0.89 | 1.97 | 0 | 0 | 1024 |
| forward | left product | 1024.5 | 4506.9 | 28165.1 | 235081.8 | 720.1 / 3982.5 / 32049.2 / 189231.9 | 98.1 / 253.0 / 479.0 / 1418.1 | 40.0 / 140.0 / 318.4 / 991.1 | synthesis | 1.28 | 2.77 | 0 | 0 | 10 |
| forward | balanced product | 117.6 | 129.1 | 269.5 | 713.7 | 28.9 / 51.7 / 164.9 / 350.9 | 41.9 / 43.2 / 73.4 / 159.1 | 7.6 / 12.5 / 28.2 / 76.7 | net | 0.68 | 0.71 | 0 | 0 | 10 |
| forward | diamond | 157.7 | 361.2 | 509.7 | 746.7 | 7.1 / 10.1 / 6.5 / 8.2 | 103.5 / 240.0 / 365.5 / 490.9 | 40.3 / 92.5 / 151.3 / 206.1 | net | 0.76 | 1.44 | 0 | 0 | 1024 |
| forward | repeated squaring | 95.9 | 175.6 | 339.0 | 718.0 | 3.7 / 4.3 / 5.2 / 5.3 | 65.2 / 122.4 / 230.5 / 497.4 | 32.3 / 62.2 / 118.2 / 257.4 | net | 0.98 | 1.39 | 0 | 0 | 1024 |
| forward | wide projections | 669.7 | 3634.7 | 31836.7 | 280892.9 | 327.6 / 3780.7 / 23388.3 / 293826.9 | 95.9 / 202.4 / 547.2 / 1691.7 | 20.7 / 40.7 / 96.1 / 243.6 | synthesis | 1.38 | 3.30 | 0 | 0 | 3066 |
| forward | composition chain | 67.9 | 123.5 | 254.4 | 524.2 | 4.5 / 5.4 / 6.5 / 7.7 | 40.5 / 74.0 / 161.6 / 318.1 | 9.7 / 19.3 / 42.8 / 85.8 | net | 1.01 | 1.01 | 0 | 0 | 1024 |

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
