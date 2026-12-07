#!/usr/bin/env bash
# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Merges the sections of a benchmark run into Benchmarks/RESULTS.md and prints nothing.
# Usage: Benchmarks/scripts/merge_results.sh <sections-file>
# RESULTS.md consists of `## <name>` sections; the sections named in <sections-file> replace the
# sections of the same name, new ones are appended and the others are kept.
set -euo pipefail
if [ $# -ne 1 ]; then
  echo "usage: $0 <sections-file>" >&2
  exit 2
fi
new=$(realpath "$1")
cd "$(dirname "$0")/../.."
merged=$(mktemp)
trap 'rm -f "$merged"' EXIT
touch Benchmarks/RESULTS.md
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
' "$new" Benchmarks/RESULTS.md > "$merged"
mv "$merged" Benchmarks/RESULTS.md
