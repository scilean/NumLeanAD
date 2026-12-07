#!/usr/bin/env bash
# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# A/B of the current checkout against an older commit on a few benchmark rows, interleaved per
# family on one quiet machine; writes the section `## ab-phase4` of Benchmarks/RESULTS.md.
# Run from the repository root. Environment (all optional):
#   AB_REF          the reference commit (default 30ce847, "Phase 4: Reverse mode: passed the gate
#                   review"); its lake-manifest.json, lakefile.lean and lean-toolchain must equal HEAD's
#   AB_DIR          where the reference is exported and built (default /tmp/numleanad-ab/<commit>);
#                   created empty, reused if it already holds an export (and its build)
#   BENCH_TASKSET   CPU list for `taskset -c` of both drivers (default 0-11, the P-cores)
#   AB_WAIT         seconds to wait after the build for the 1- and 5-minute load averages to fall
#                   below AB_MAX_LOAD (default 1800), then the script aborts
#   AB_MAX_LOAD     load average that counts as quiet (default 1.5)
#   AB_SIZES        space-separated sizes (default "64 128 256 512")
#   AB_DRY=1        print the section and leave Benchmarks/RESULTS.md alone
# The load average at the end includes the run's own core (about 1.0), so a quiet run ends near 1
# plus the background.
# The reference is exported with `git archive` (no git command changes anything), its `.lake/packages`
# is a symlink to the checkout's (the prebuilt Mathlib, which must be up to date: `lake build Mathlib
# --no-build` has to succeed, and nothing of Mathlib is compiled). Rows, `BENCH_SYNTH=fast`, sizes
# 64 128 256 512: reverse `let chain`, `diamond`, `repeated squaring`, forward `wide projections`.
# The reference driver has no BENCH_SECTION / BENCH_TASKSET: `taskset` is applied here and its
# `## fast` header is dropped. The section has the reference's rows and the current rows (each with
# its own column set, verbatim) and a `### ratio` table (gate quantity and synthesis, current /
# reference) computed from both.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
# the benchmark driver of a tree: `Benchmarks/Run.lean`, `benchmarks/Run.lean` before 2026-11-06
driver() { if [ -f "$1/Benchmarks/Run.lean" ]; then echo Benchmarks/Run.lean; else echo benchmarks/Run.lean; fi; }
ref=$(git rev-parse --short "${AB_REF:-30ce847}")
cur=$(git rev-parse --short HEAD)
dir=${AB_DIR:-/tmp/numleanad-ab/$ref}
cpus=${BENCH_TASKSET:-0-11}
maxload=${AB_MAX_LOAD:-1.5}
wait_s=${AB_WAIT:-1800}
sizes=${AB_SIZES:-"64 128 256 512"}
rows=("reverse|let chain" "reverse|diamond" "reverse|repeated squaring" "forward|wide projections")

# export and link the reference
if [ ! -f "$dir/benchmarks/Run.lean" ]; then
  mkdir -p "$dir"
  if [ -n "$(ls -A "$dir")" ]; then
    echo "ab.sh: $dir is not empty and holds no export of $ref" >&2
    exit 1
  fi
  git archive --format=tar "$ref" | tar -x -C "$dir"
fi
mkdir -p "$dir/.lake"
[ -e "$dir/.lake/packages" ] || ln -s "$(readlink -f .lake/packages)" "$dir/.lake/packages"

# build both trees: Mathlib must be up to date (`--no-build`), and the build stops at the first line
# that compiles a Mathlib module (the pipe closes, lake dies on its next write)
build() {
  lake build NumLeanAD NumLeanADTests 2>&1 |
    awk '/(Building|Built|Compiling) Mathlib/ { print "ab.sh: a Mathlib module is compiled, stopping" > "/dev/stderr"; exit 1 } { print }'
}
(
  cd "$dir"
  lake build Mathlib --no-build
  build
)
build

load() { cut -d' ' -f1,2 /proc/loadavg; }
quiet() { load | awk -v m="$maxload" '{ exit !($1 < m && $2 < m) }'; }
waited=0
until quiet; do
  if [ "$waited" -ge "$wait_s" ]; then
    echo "ab.sh: load average $(load) not below $maxload after ${wait_s}s, not running loaded" >&2
    exit 3
  fi
  sleep 20
  waited=$((waited + 20))
done
load_start=$(load)
echo "ab.sh: load $load_start; other lean/lake processes:" >&2
pgrep -fa '(^|/)(lean|lake)( |$)' | grep -v "^$$ " >&2 || true

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
: > "$work/ref.md"
: > "$work/cur.md"

# one driver run, the table lines appended to $3 (the header and separator once)
drive() { # tree mode family out
  local tree=$1 mode=$2 fam=$3 out=$4 res
  res=$(cd "$tree" && BENCH_SYNTH=fast BENCH_SIZES="$sizes" BENCH_FAMILIES="$fam" BENCH_MODES="$mode" \
    taskset -c "$cpus" lake env lean "$(driver "$tree")" | grep '^|')
  if [ -s "$out" ]; then
    printf '%s\n' "$res" | tail -n +3 >> "$out"
  else
    printf '%s\n' "$res" >> "$out"
  fi
}
loads=()
for r in "${rows[@]}"; do
  mode=${r%%|*}
  fam=${r#*|}
  echo "ab.sh: $mode / $fam: reference" >&2
  drive "$dir" "$mode" "$fam" "$work/ref.md"
  echo "ab.sh: $mode / $fam: current" >&2
  drive "$root" "$mode" "$fam" "$work/cur.md"
  loads+=("$(load | cut -d' ' -f1)")
done
load_end=$(load)

# the ratio table: per row and size the gate quantity (net = ms minus statement check, or the
# synthesis for the families gated on it) and the synthesis, current / reference
ratio=$(awk -v sizes="$sizes" '
  function trim(s) { sub(/^ +/, "", s); sub(/ +$/, "", s); return s }
  FNR == 1 { src++ }
  /^\| mode \|/ { nc = split($0, h, "|"); for (i = 2; i < nc; i++) col[src, trim(h[i])] = i; next }
  /^\|[-: |]+$/ { next }
  /^\|/ {
    nc = split($0, c, "|")
    for (i = 1; i <= nc; i++) c[i] = trim(c[i])
    key = c[col[src, "mode"]] SUBSEP c[col[src, "benchmark"]]
    if (src == 1 && !(key in seen)) { seen[key] = 1; order[++n] = key }
    gate[key] = c[col[src, "gate"]]
    split(c[col[src, "statement check"]], st, " / ")
    split(c[col[src, "synthesis"]], sy, " / ")
    k = 0
    for (j = 1; j <= ns; j++) {
      ms = c[col[src, "ms n=" size[j]]]
      if (ms !~ /^[0-9]/) continue
      k++
      G[src, key, j] = (gate[key] == "synthesis") ? sy[k] : (st[k] ~ /^[0-9]/ ? ms - st[k] : "")
      S[src, key, j] = sy[k]
    }
  }
  BEGIN { ns = split(sizes, size, " ") }
  END {
    print "| mode | benchmark | n | gate | reference (ms) | current (ms) | ratio | reference synthesis (ms) | current synthesis (ms) | ratio |"
    print "|---|---|---:|---|---:|---:|---:|---:|---:|---:|"
    for (i = 1; i <= n; i++) {
      split(order[i], kk, SUBSEP)
      for (j = 1; j <= ns; j++) {
        g1 = G[1, order[i], j]; g2 = G[2, order[i], j]
        s1 = S[1, order[i], j]; s2 = S[2, order[i], j]
        if (g1 == "" && s1 == "") continue
        printf "| %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |\n", kk[1], kk[2], size[j], gate[order[i]],
          (g1 == "" ? "–" : sprintf("%.1f", g1)), (g2 == "" ? "–" : sprintf("%.1f", g2)),
          (g1 == "" || g2 == "" ? "–" : sprintf("%.2f", g2 / g1)),
          (s1 == "" ? "–" : sprintf("%.1f", s1)), (s2 == "" ? "–" : sprintf("%.1f", s2)),
          (s1 == "" || s2 == "" ? "–" : sprintf("%.2f", s2 / s1))
      }
    }
  }
' "$work/ref.md" "$work/cur.md")

{
  echo "## ab-phase4"
  echo
  echo "Reference $ref (Phase 4), current $cur, sizes $sizes, rows: reverse let chain, diamond, repeated squaring, \
forward wide projections; \`fast\`, each tree run in turn per family, median of three; load average at start $load_start, \
at end $load_end, 1-minute load after each family ${loads[*]}; CPUs $cpus. Ratio: gate quantity (\`net\` = ms minus the statement check, \`synthesis\` for wide \
projections) and synthesis, current / reference."
  echo
  echo "### reference $ref"
  echo
  cat "$work/ref.md"
  echo
  echo "### current $cur"
  echo
  cat "$work/cur.md"
  echo
  echo "### ratio"
  echo
  echo "$ratio"
} > "$work/section.md"

if [ "${AB_DRY:-0}" = 1 ]; then
  cat "$work/section.md"
else
  Benchmarks/scripts/merge_results.sh "$work/section.md"
  cat "$work/section.md"
fi
