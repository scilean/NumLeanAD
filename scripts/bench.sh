#!/usr/bin/env bash
# Builds the library and tests, runs the benchmark driver and writes benchmarks/RESULTS.md.
# Run from the repository root. BENCH_SIZES (default "8 16 32 64") selects the sizes.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build NumLeanAD NumLeanADTests
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean benchmarks/Run.lean > "$out"
mv "$out" benchmarks/RESULTS.md
trap - EXIT
cat benchmarks/RESULTS.md
