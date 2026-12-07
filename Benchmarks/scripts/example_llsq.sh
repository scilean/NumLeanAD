#!/usr/bin/env bash
# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# The `llsq` example side by side: our driver (`BENCH_SECTION="example llsq"`, dry, as in s6) and
# SciLean's `data_synth` on the same function (Benchmarks/scripts/scilean_llsq.sh), composed into one
# `## example llsq` section of Benchmarks/RESULTS.md (replacing s6's), plan step s7.
# Run from the repository root, on a quiet machine, pinned. Environment (all optional):
#   BENCH_TASKSET   CPU list for `taskset -c` of both runs (default 0-7)
#   LLSQ_SIZES      space-separated m for both runs (default "4 8 16 32 64 128"; e.g. "4 8" to smoke-test)
#   SCILEAN_DIR, LLSQ_HEARTBEATS, LLSQ_REPS  passed to Benchmarks/scripts/scilean_llsq.sh
#   BENCH_HEARTBEATS, BENCH_REPS             passed to Benchmarks/scripts/bench.sh (the driver)
#   EX_DRY=1        print the section and leave Benchmarks/RESULTS.md alone
# The section: a header line (both toolchains, the loads, the pinning), the formula and the source of
# llsq₄, `### NumLeanAD` (the driver's table, verbatim, under its own header paragraph), `### SciLean`
# (the SciLean table), and one line comparing, at the largest m both finished in a mode, the ms
# (ours / SciLean's) and the bindings (our `output bindings` column is at our largest completed size,
# which the line names when it differs).
set -euo pipefail
cd "$(dirname "$0")/../.."
cpus=${BENCH_TASKSET:-0-7}
sizes=${LLSQ_SIZES:-"4 8 16 32 64 128"}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

load() { cut -d' ' -f1,2,3 /proc/loadavg | sed 's/ /, /g'; }
load_start=$(load)
echo "example_llsq.sh: NumLeanAD driver, sizes $sizes, CPUs $cpus" >&2
BENCH_DRY=1 BENCH_SECTION="example llsq" BENCH_FAMILIES=llsq BENCH_SIZES="$sizes" \
  BENCH_MODES="forward reverse" BENCH_TASKSET="$cpus" Benchmarks/scripts/bench.sh > "$work/ours.md"
load_mid=$(load)
echo "example_llsq.sh: SciLean data_synth, sizes $sizes, CPUs $cpus" >&2
LLSQ_SIZES="$sizes" BENCH_TASKSET="$cpus" Benchmarks/scripts/scilean_llsq.sh > "$work/scilean.md"
load_end=$(load)

# the driver's section: its header paragraph (between `## example llsq` and the table) and its table
ours_header=$(awk '/^## example llsq/ { on = 1; next } on && /^\|/ { exit } on && NF { printf "%s%s", (h ? " " : ""), $0; h = 1 }' "$work/ours.md")
ours_table=$(grep '^|' "$work/ours.md" || true)
scilean_table=$(grep '^|' "$work/scilean.md" || true)
scilean_header=$(grep '^scilean_llsq: ' "$work/scilean.md" | grep -v '^scilean_llsq: source m=4' |
  sed 's/^scilean_llsq: //' | paste -sd';' | sed 's/;/; /g')
if [ -z "$ours_table" ] || [ -z "$scilean_table" ]; then
  echo "example_llsq.sh: a run printed no table (ours: $work/ours.md, SciLean: $work/scilean.md)" >&2
  cat "$work/ours.md" "$work/scilean.md" >&2
  exit 1
fi

# the comparison at the largest m both finished, per mode
compare=$(awk '
  function trim(s) { sub(/^ +/, "", s); sub(/ +$/, "", s); return s }
  function num(s) { return s ~ /^[0-9]/ }
  FNR == 1 { src++ }
  /^\|[-: |]+$/ { next }
  src == 1 && /^\| mode \|/ {
    nc = split($0, h, "|")
    for (i = 2; i < nc; i++) {
      col = trim(h[i])
      if (col ~ /^ms n=/) { sub(/^ms n=/, "", col); ourCol[col] = i; ourSizes[++ns] = col }
      if (col == "output bindings") bcol = i
    }
    next
  }
  src == 1 && /^\|/ {
    nc = split($0, c, "|")
    mode = trim(c[2])
    if (trim(c[3]) != "llsq") next
    for (j = 1; j <= ns; j++) ours[mode, ourSizes[j]] = trim(c[ourCol[ourSizes[j]]])
    ourB[mode] = trim(c[bcol])
    # the largest completed size, where the bindings column is measured
    for (j = 1; j <= ns; j++) if (num(ours[mode, ourSizes[j]])) ourMax[mode] = ourSizes[j]
    next
  }
  src == 2 && /^\| m \|/ { next }
  src == 2 && /^\|/ {
    nc = split($0, c, "|")
    m = trim(c[2])
    sl["forward", m] = trim(c[3]); sl["reverse", m] = trim(c[4])
    slB["forward", m] = trim(c[5]); slB["reverse", m] = trim(c[6])
    ms[++nm] = m
  }
  END {
    split("forward reverse", modes, " ")
    for (k = 1; k <= 2; k++) {
      mode = modes[k]; best = ""
      for (j = 1; j <= nm; j++) if (num(ours[mode, ms[j]]) && num(sl[mode, ms[j]])) best = ms[j]
      if (best == "") { parts[k] = mode ": no size both finished"; continue }
      note = (ourMax[mode] != best) ? sprintf(" (ours at m = %s)", ourMax[mode]) : ""
      parts[k] = sprintf("%s at m = %s: %s ms vs %s ms (NumLeanAD / SciLean %.2f), bindings %s%s vs %s",
        mode, best, ours[mode, best], sl[mode, best], ours[mode, best] / sl[mode, best], ourB[mode], note, slB[mode, best])
    }
    printf "At the largest m both finished, NumLeanAD vs SciLean: %s; %s.\n", parts[1], parts[2]
  }
' <(printf '%s\n' "$ours_table") <(printf '%s\n' "$scilean_table"))

{
  echo "## example llsq"
  echo
  echo "GradBench's \`llsq\` through our \`data_synth\` (NumLeanAD, Lean $(cat lean-toolchain | sed 's/.*://'), \
$(git rev-parse --short HEAD)) and through SciLean's (SciLean's own toolchain and checkout, see below), \
sizes m = $sizes, both runs pinned to CPUs $cpus; load average at start $load_start, between the runs \
$load_mid, at end $load_end. Reference only, not a gate: the two engines differ in rules and in what the \
timed region contains (both: synthesis plus the kernel check of the theorem, medians over the runs each header states)."
  echo
  echo "Formula: y(x) = ½ ∑_{i<N} (s_i − ∑_{j<m} x_j t_i^j)² with t_i = −1 + 2i/(N−1), s_i = sign(t_i), \
N = 1024, m the size; x is the right-nested product ℝ × (ℝ × … × ℝ) (x_j the projection chain \
\`x.2.….1\`), the inner sum is unrolled as \`x₀ + x₁ * t + x₂ * t ^ 2 + …\` (left-nested \`+\`), the \
square is \`d * d\` with \`d\` repeated, \`t\` written in full at every occurrence."
  echo
  echo "Source of llsq₄ (m = 4; Tests/NumLeanADTests/DataSynth/LLSQTest.lean, and SciLean's \`llsq_4\` is the same text): \
\`noncomputable def llsq₄ (x : ℝ × ℝ × ℝ × ℝ) : ℝ := ∑ i : Fin 1024, (1/2 : ℝ) * \
((Real.sign (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) - (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) + \
x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) ^ 2 + x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) ^ 3)) * \
(Real.sign (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) - (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) + \
x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) ^ 2 + x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) ^ 3)))\`"
  echo
  echo "### NumLeanAD"
  echo
  echo "$ours_header"
  echo
  echo "$ours_table"
  echo
  echo "### SciLean"
  echo
  echo "$scilean_header. ms: \`elabCommand\` of \`theorem … : ∃ f', R ℝ llsq_m f' := ⟨_, by unfold llsq_m; \
data_synth⟩\` (synthesis plus the declaration's kernel check), median over the runs stated above; bindings: the \`letE\` \
nodes of the witness (SciLean's \`have\`s), counted as our \`output bindings\`; \`timeout\`: over the \
budget, later sizes of that mode \`skipped\`."
  echo
  echo "$scilean_table"
  echo
  echo "$compare"
} > "$work/section.md"

if [ "${EX_DRY:-0}" = 1 ]; then
  cat "$work/section.md"
else
  Benchmarks/scripts/merge_results.sh "$work/section.md"
  cat "$work/section.md"
fi
