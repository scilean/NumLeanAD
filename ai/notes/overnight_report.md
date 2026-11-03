# Overnight report

In progress. Started 2026-11-03 on the Ryzen 9 9950X3D machine (16 cores, 32 threads, 91 GB RAM).

## 1. Result per goal

- Goal 1: in progress. s5 pre-flight passed on 2026-11-03: no `error` on let chain and sum chain at n = 2048 in both
  modes, so `maxRecDepth` stays 4096. It ran at load 6-8, so its times are not results. The s5 timed run has not
  started; it waits for the owner's go signal and a quiet machine.
- Goal 2: not started.
- Goal 3: not started.

## 5. `sorry` count

Before: 65 in `NumLeanAD/AD/*` (20 in `HasFwdFDeriv.lean`, 45 in `HasRevFDeriv.lean`).

## 6. Decisions

See `ai/notes/overnight_decisions.md`.
