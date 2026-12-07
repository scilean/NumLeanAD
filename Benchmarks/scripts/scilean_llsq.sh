#!/usr/bin/env bash
# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Runs Benchmarks/scilean/LLSQ.lean (the `llsq` example through SciLean's `data_synth`, plan step s7)
# against a read-only, prebuilt SciLean checkout and prints its output: the Markdown table
# `| m | forward ms | reverse ms | forward bindings | reverse bindings |` on stdout, every other
# stdout line prefixed `scilean_llsq:` (this script adds the checkout's commit and toolchain).
# Run from the repository root. Environment (all optional):
#   SCILEAN_DIR      the SciLean checkout (default $HOME/Documents/SciLean); it must be built with its
#                    own toolchain, leanprover/lean4:v4.28.0-rc1, which is passed to lake explicitly
#                    (the project's toolchain cannot read its oleans); `lake env lean` builds nothing
#   BENCH_TASKSET    CPU list for `taskset -c` (e.g. "0-7"): the run is pinned to it
#   LLSQ_SIZES       space-separated m (default "4 8 16 32 64 128")
#   LLSQ_HEARTBEATS  heartbeat budget of one run in thousands (default 2000000); over it: `timeout`
#   LLSQ_REPS        runs per cell, medians over them (default 3)
# SciLean is never modified: `git status --porcelain` of the checkout is recorded before and after
# and the script fails if they differ (a locally modified lakefile.lean is expected and allowed, it
# is the same before and after).
set -euo pipefail
cd "$(dirname "$0")/../.."
dir=${SCILEAN_DIR:-$HOME/Documents/SciLean}
toolchain=leanprover/lean4:v4.28.0-rc1
file=$PWD/benchmarks/scilean/LLSQ.lean
if [ ! -f "$dir/lakefile.lean" ] || [ ! -d "$dir/.lake/build" ]; then
  echo "scilean_llsq.sh: $dir is not a built SciLean checkout" >&2
  exit 1
fi
if [ "$(cat "$dir/lean-toolchain")" != "$toolchain" ]; then
  echo "scilean_llsq.sh: $dir/lean-toolchain is $(cat "$dir/lean-toolchain"), expected $toolchain" >&2
  exit 1
fi
before=$(git -C "$dir" status --porcelain)
pin=()
if [ -n "${BENCH_TASKSET:-}" ]; then
  pin=(taskset -c "$BENCH_TASKSET")
fi
echo "scilean_llsq: SciLean $(git -C "$dir" rev-parse --short HEAD) at $dir, toolchain $toolchain\
$( [ -n "$before" ] && echo ", local modifications: $(echo "$before" | awk '{print $2}' | paste -sd' ')" )\
${BENCH_TASKSET:+, pinned to CPUs $BENCH_TASKSET}"
"${pin[@]}" lake +"$toolchain" -d "$dir" env lean "$file"
after=$(git -C "$dir" status --porcelain)
if [ "$before" != "$after" ]; then
  echo "scilean_llsq.sh: the SciLean checkout changed during the run:" >&2
  diff <(echo "$before") <(echo "$after") >&2 || true
  exit 1
fi
