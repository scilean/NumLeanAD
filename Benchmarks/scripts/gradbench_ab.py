#!/usr/bin/env python3
# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""A/B of two `gradbench-time` binaries on GradBench messages (`gradbench_messages.py`), interleaved.

    python3 -I Benchmarks/scripts/gradbench_ab.py A_BIN B_BIN MSG_DIR [--cpu 2] [--rounds 3]
        [--only substr,substr] [--budget-ms 300]

For each message of the suite (below, or `--only` filters it), both binaries run `--message` with
`reps` chosen so that one run takes about `--budget-ms`, alternating A, B for `--rounds` rounds, pinned
with `taskset`; the minimum over rounds of each binary's median is reported, with A/B (> 1: B faster)."""
import os, re, subprocess, sys

# a copied binary loses its `$ORIGIN` rpath to NumLean's native library
LIB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".lake", "packages", "NumLean", ".lake", "build", "lib")
ENV = dict(os.environ, LD_LIBRARY_PATH=LIB)

SUITE = [
    "llsq-primal-n=1024,m=128", "llsq-gradient-n=1024,m=128",
    "lse-primal-n=80000", "lse-gradient-n=80000",
    "det-primal-8", "det-gradient-8",
    "ode-primal-n=1000,s=10", "ode-gradient-n=1000,s=10",
    "kmeans-cost-k=100,n=1000,d=8", "kmeans-dir-k=100,n=1000,d=8",
    "gmm-objective-10_25_1000", "gmm-jacobian-10_25_1000", "gmm-objective-64_10_1000",
    "lstm-objective-l=2,c=1024", "lstm-jacobian-l=2,c=1024",
    "ba-objective-ba1_n49_m7776_p31843", "ba-jacobian-ba1_n49_m7776_p31843",
    "ht-objective-hand6_t26_c1600", "ht-jacobian-hand6_t26_c1600",
]

def run(bin_, msg, reps, cpu):
    out = subprocess.run(["taskset", "-c", cpu, bin_, "--message", msg, "--reps", str(reps)],
                         capture_output=True, text=True, env=ENV).stdout
    m = re.search(r"median ([0-9.]+) µs", out)
    return float(m.group(1)) if m else None

def main():
    a, b, d = sys.argv[1:4]
    args = sys.argv[4:]
    opt = lambda k, v: args[args.index(k) + 1] if k in args else v
    cpu, rounds, budget = opt("--cpu", "2"), int(opt("--rounds", "3")), float(opt("--budget-ms", "300"))
    only = opt("--only", None)
    import glob
    allm = [os.path.basename(f)[:-5] for f in sorted(glob.glob(d + "/*.json"))]
    pool = SUITE if not only else allm
    suite = [s for s in pool if not only or any(o in s for o in only.split(","))]
    print(f"| message | A µs | B µs | A/B |\n|---|---:|---:|---:|")
    for s in suite:
        msg = f"{d}/{s}.json"
        t = run(a, msg, 1, cpu)
        if t is None:
            print(f"| {s} | failed | | |"); continue
        reps = max(1, min(2000, int(budget * 1000 / max(t, 1))))
        ta, tb = [], []
        for _ in range(rounds):
            ta.append(run(a, msg, reps, cpu)); tb.append(run(b, msg, reps, cpu))
        ta = [x for x in ta if x]; tb = [x for x in tb if x]
        if not tb:
            print(f"| {s} | {min(ta):.1f} | failed | |"); continue
        print(f"| {s} | {min(ta):.1f} | {min(tb):.1f} | {min(ta) / min(tb):.2f} |", flush=True)

main()
