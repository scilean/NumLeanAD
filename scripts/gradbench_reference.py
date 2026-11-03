"""Generate GradBench-style inputs and reference outputs from the C++ tools/manual binaries.

NOTE: With custom (default) sizes the inputs are drawn freshly after
np.random.seed(31337) per eval, in the order given here (sorted by size product
for llsq/ode/kmeans, as GradBench's run.py does). They are NOT GradBench's
default inputs unless --gradbench-defaults is passed (then GradBench's default
size lists are used, which can be large).

Usage: python3 -I scripts/gradbench_reference.py --gradbench /path/to/gradbench
Output: benchmarks/gradbench/reference/<eval>-<size>.json and index.json
"""
import argparse, json, os, subprocess, sys, tempfile
import numpy as np

SOURCE = "tools/manual 4bac478"
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "benchmarks", "gradbench", "reference")

SMALL = dict(
    llsq_n=[16, 64], llsq_m=[4, 8, 16, 32, 64, 128],
    lse_n=[4, 16, 128], ode_n=[4, 16], ode_s=[1, 10], det_l=[2, 3, 5],
    kmeans=[(2, 8, 2), (3, 16, 4)], hello=[1.0, 3.5])
GB = dict(
    llsq_n=[16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8196, 16392], llsq_m=[128],
    lse_n=[2500, 5000, 10000, 20000, 40000, 80000, 160000, 320000, 640000, 1280000],
    ode_n=[1000, 10000, 100000], ode_s=[1, 10, 100], det_l=[5, 6, 7, 8, 9, 10, 11],
    kmeans=[(k, n, d) for k in [10, 100, 1000] for n in [1000, 10000] for d in [8, 16]],
    hello=[1.0])

def run(binary, inp, fn):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(inp, f); path = f.name
    try:
        p = subprocess.run([binary, path, fn], capture_output=True, text=True, timeout=120)
    finally:
        os.unlink(path)
    if p.returncode != 0:
        raise RuntimeError(f"{binary} {fn} exit {p.returncode}: {p.stderr[:300]}")
    return json.loads(p.stdout.splitlines()[0])

def shape(v):
    s = []
    while isinstance(v, list):
        s.append(len(v)); v = v[0] if v else None
    return "x".join(map(str, s)) or "scalar"

def first(v):
    while isinstance(v, list) and v: v = v[0]
    return v

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--gradbench", required=True)
    ap.add_argument("--gradbench-defaults", action="store_true")
    ap.add_argument("--llsq-n", nargs="+", type=int); ap.add_argument("--llsq-m", nargs="+", type=int)
    ap.add_argument("--lse-n", nargs="+", type=int)
    ap.add_argument("--ode-n", nargs="+", type=int); ap.add_argument("--ode-s", nargs="+", type=int)
    ap.add_argument("--det-l", nargs="+", type=int)
    ap.add_argument("--kmeans", nargs="+", help="k,n,d triples, e.g. 2,8,2")
    ap.add_argument("--hello", nargs="+", type=float)
    a = ap.parse_args()
    D = GB if a.gradbench_defaults else SMALL
    def pick(v, k): return v if v is not None else D[k]
    llsq_n, llsq_m = pick(a.llsq_n, "llsq_n"), pick(a.llsq_m, "llsq_m")
    lse_n = pick(a.lse_n, "lse_n")
    ode_n, ode_s = pick(a.ode_n, "ode_n"), pick(a.ode_s, "ode_s")
    det_l = pick(a.det_l, "det_l")
    km = [tuple(map(int, t.split(","))) for t in a.kmeans] if a.kmeans else D["kmeans"]
    hello = pick(a.hello, "hello")
    bindir = os.path.join(a.gradbench, "tools", "manual", "bin")
    os.makedirs(OUT, exist_ok=True)
    rand = np.random.rand

    jobs = []  # (eval, name, input, functions)
    np.random.seed(31337)
    for n, m in sorted([(n, m) for n in llsq_n for m in llsq_m], key=lambda v: v[0] * v[1]):
        jobs.append(("llsq", f"n{n}-m{m}", {"x": rand(m).tolist(), "n": n}, ["primal", "gradient"]))
    np.random.seed(31337)
    for n in lse_n:
        jobs.append(("lse", f"n{n}", {"x": rand(n).tolist()}, ["primal", "gradient"]))
    np.random.seed(31337)
    for n, s in sorted([(n, s) for n in ode_n for s in ode_s], key=lambda v: v[0] * v[1]):
        jobs.append(("ode", f"n{n}-s{s}", {"x": rand(n).tolist(), "s": s}, ["primal", "gradient"]))
    np.random.seed(31337)
    for l in det_l:
        jobs.append(("det", f"l{l}", {"A": rand(l * l).tolist(), "ell": l}, ["primal", "gradient"]))
    np.random.seed(31337)
    for k, n, d in sorted(km, key=lambda v: v[0] * v[1] * v[2]):
        pts = rand(n, d).tolist()
        jobs.append(("kmeans", f"k{k}-n{n}-d{d}", {"points": pts, "centroids": pts[-k:]}, ["cost", "dir"]))
    for x in hello:
        jobs.append(("hello", f"x{x}", x, ["square", "double"]))

    index, rows, failed = [], [], []
    for ev, name, inp, fns in jobs:
        binary = os.path.join(bindir, ev)
        full = inp if ev == "hello" else {**inp, "min_runs": 1, "min_seconds": 0}
        outs = {}
        try:
            for fn in fns:
                outs[fn] = run(binary, full, fn)
        except Exception as e:
            failed.append((ev, name, str(e))); continue
        fname = f"{ev}-{name}.json"
        with open(os.path.join(OUT, fname), "w") as f:
            json.dump({"eval": ev, "input": inp, "outputs": outs, "source": SOURCE}, f)
        index.append(fname)
        for fn in fns:
            rows.append((ev, name, fn, shape(outs[fn]), first(outs[fn])))
    with open(os.path.join(OUT, "index.json"), "w") as f:
        json.dump({"source": SOURCE, "files": index}, f, indent=1)
    print(f"{'eval':8}{'size':16}{'fn':10}{'shape':10}first")
    for r in rows: print(f"{r[0]:8}{r[1]:16}{r[2]:10}{r[3]:10}{r[4]!r}")
    for ev, name, e in failed: print("FAILED", ev, name, e, file=sys.stderr)
    sys.exit(1 if failed else 0)

main()
