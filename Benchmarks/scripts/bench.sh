#!/usr/bin/env bash
# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Builds the library and tests, runs the benchmark driver and updates Benchmarks/RESULTS.md.
# Run from the repository root. Environment (all optional):
#   BENCH_SYNTH     space-separated synthesizer names (default "fast"; `naive` and the spikes are still selectable)
#   BENCH_SIZES     space-separated sizes (default: the synthesizer's defaultSizes)
#   BENCH_FAMILIES  comma-separated family names (default: all)
#   BENCH_MODES     "forward", "reverse" (default: both)
#   BENCH_HEARTBEATS  heartbeat budget of one run in thousands (default 2000000); a run over it is a `timeout`
#   BENCH_REPS      runs per cell, all medians are over them (default 3)
#   BENCH_DEEP_MAX  the families whose gate is the synthesis (left product, wide projections) are measured
#                   synthesis-only above this size: no kernel check, `–` in the `ms` column (default 512)
#   BENCH_SECTION   with exactly one synthesizer, the name of the section (`## <name>` instead of
#                   `## <synthesizer>`), so a probe does not replace the synthesizer's section
#   BENCH_TASKSET   CPU list for `taskset -c` (e.g. "2"): the driver runs pinned to it; the header line records it
#   BENCH_DRY=1     print the sections and leave Benchmarks/RESULTS.md alone
# RESULTS.md consists of `## <name>` sections; a run replaces the sections it produced, appends new
# ones and keeps the others (so the `naive` and spike sections stay); see Benchmarks/scripts/merge_results.sh.
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build NumLeanAD NumLeanADTests
new=$(mktemp)
trap 'rm -f "$new"' EXIT
pin=()
if [ -n "${BENCH_TASKSET:-}" ]; then
  pin=(taskset -c "$BENCH_TASKSET")
fi
"${pin[@]}" lake env lean Benchmarks/Run.lean > "$new"
if [ "${BENCH_DRY:-0}" = 1 ]; then
  cat "$new"
  exit 0
fi
Benchmarks/scripts/merge_results.sh "$new"
cat Benchmarks/RESULTS.md
