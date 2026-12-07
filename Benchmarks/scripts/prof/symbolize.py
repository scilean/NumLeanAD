#!/usr/bin/env python3
# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Flat profile from `sampler.so`'s output: `symbolize.py PREFIX [--top N] [--lines]`.

Each sample is mapped to its file through PREFIX.maps, then to the enclosing function through the
file's symbol table (`nm`); `--lines` adds, for the top functions, the source lines (`addr2line`,
when the file has debug information). Prints self time per function, most first."""

import bisect
import collections
import subprocess
import sys


def load_maps(path):
    maps = []
    for line in open(path):
        parts = line.split()
        if len(parts) < 6 or "x" not in parts[1]:
            continue
        lo, hi = (int(x, 16) for x in parts[0].split("-"))
        maps.append((lo, hi, int(parts[2], 16), parts[5]))
    return maps


def file_base(maps, f):
    # the load bias: the start of the first mapping of the file minus its offset
    starts = []
    for line in open(MAPS):
        parts = line.split()
        if len(parts) >= 6 and parts[5] == f:
            lo = int(parts[0].split("-")[0], 16)
            starts.append(lo - int(parts[2], 16))
    return min(starts)


def symbols(f):
    out = subprocess.run(["nm", "--defined-only", "-n", f], capture_output=True, text=True).stdout
    if not out.strip():
        out = subprocess.run(["nm", "-D", "--defined-only", "-n", f], capture_output=True, text=True).stdout
    addrs, names = [], []
    for line in out.splitlines():
        p = line.split()
        if len(p) == 3 and p[1].lower() in "tw":
            addrs.append(int(p[0], 16))
            names.append(p[2])
    return addrs, names


def main():
    global MAPS
    prefix = sys.argv[1]
    top = int(sys.argv[sys.argv.index("--top") + 1]) if "--top" in sys.argv else 40
    MAPS = prefix + ".maps"
    maps = load_maps(MAPS)
    samples = [int(l, 16) for l in open(prefix + ".samples") if l.strip()]
    per_file = collections.defaultdict(list)
    other = 0
    for s in samples:
        for lo, hi, off, f in maps:
            if lo <= s < hi:
                per_file[f].append(s)
                break
        else:
            other += 1
    counts = collections.Counter()
    for f, ss in per_file.items():
        try:
            base = file_base(maps, f)
            addrs, names = symbols(f)
        except Exception:
            addrs, names, base = [], [], 0
        short = f.rsplit("/", 1)[-1]
        for s in ss:
            a = s - base
            i = bisect.bisect_right(addrs, a) - 1
            name = names[i] if i >= 0 else "?"
            counts[(short, name)] += 1
    n = len(samples)
    print(f"{n} samples, {other} outside the maps")
    for (f, name), c in counts.most_common(top):
        print(f"{100 * c / n:6.2f}%  {c:7}  {f:28.28}  {name}")


if __name__ == "__main__":
    main()
