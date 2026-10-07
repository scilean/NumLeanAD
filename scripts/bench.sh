#!/usr/bin/env bash
# Builds the library and tests, runs the benchmark driver and updates benchmarks/RESULTS.md.
# Run from the repository root. Environment (all optional):
#   BENCH_SYNTH     space-separated synthesizer names (default "fast"; `naive` and the spikes are still selectable)
#   BENCH_SIZES     space-separated sizes (default: the synthesizer's defaultSizes)
#   BENCH_FAMILIES  comma-separated family names (default: all)
#   BENCH_MODES     "forward", "reverse" (default: both)
#   BENCH_HEARTBEATS  heartbeat budget of one run in thousands (default 2000000); a run over it is a `timeout`
#   BENCH_DRY=1     print the sections and leave benchmarks/RESULTS.md alone
# RESULTS.md consists of `## <synthesizer>` sections; a run replaces the sections of the
# synthesizers it ran, appends new ones and keeps the others (so the `naive` and spike sections stay).
set -euo pipefail
cd "$(dirname "$0")/.."
lake build NumLeanAD NumLeanADTests
new=$(mktemp)
merged=$(mktemp)
trap 'rm -f "$new" "$merged"' EXIT
lake env lean benchmarks/Run.lean > "$new"
if [ "${BENCH_DRY:-0}" = 1 ]; then
  cat "$new"
  exit 0
fi
touch benchmarks/RESULTS.md
awk '
  function flush() {
    if (name == "") return
    if (!(name in text)) { order[++n] = name; text[name] = buf }
    else if (!(name in fresh)) text[name] = buf
    name = ""; buf = ""
  }
  # first file: the sections of this run, then the existing file
  FNR == 1 { flush(); file++ }
  file == 2 && FNR == 1 { for (k in text) fresh[k] = 1 }
  /^## / { flush(); name = substr($0, 4) }
  name != "" { buf = buf $0 "\n" }
  END {
    flush()
    for (i = 1; i <= n; i++) {
      t = text[order[i]]; sub(/\n+$/, "\n", t)
      printf "%s%s", (i > 1 ? "\n" : ""), t
    }
  }
' "$new" benchmarks/RESULTS.md > "$merged"
mv "$merged" benchmarks/RESULTS.md
trap 'rm -f "$new"' EXIT
cat benchmarks/RESULTS.md
