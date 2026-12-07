# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Generate GradBench-style inputs and reference outputs from the C++ tools/manual binaries.

NOTE: With custom (default) sizes the inputs are drawn freshly after
np.random.seed(31337) per eval, in the order given here (sorted by size product
for llsq/ode/kmeans, as GradBench's run.py does). They are NOT GradBench's
default inputs unless --gradbench-defaults is passed (then GradBench's default
size lists are used, which can be large).

Usage: python3 -I Benchmarks/scripts/gradbench_reference.py --gradbench /path/to/gradbench
Output: Benchmarks/gradbench/reference/<eval>-<size>.json and index.json
"""
import argparse, json, os, subprocess, sys, tempfile
import numpy as np

SOURCE = "tools/manual 4bac478"
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, "Benchmarks", "gradbench", "reference")

SMALL = dict(
    llsq_n=[16, 64], llsq_m=[4, 8, 16, 32, 64, 128],
    lse_n=[4, 16, 128], ode_n=[4, 16], ode_s=[1, 10], det_l=[2, 3, 5],
    kmeans=[(2, 8, 2), (3, 16, 4)], hello=[1.0, 3.5],
    gmm=[(2, 5, 10), (10, 5, 10)], lstm=[(2, 4), (2, 16), (4, 16)],
    ba=[1], ht=[("simple", "small", 1), ("complicated", "small", 1)])
GB = dict(
    llsq_n=[16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8196, 16392], llsq_m=[128],
    lse_n=[2500, 5000, 10000, 20000, 40000, 80000, 160000, 320000, 640000, 1280000],
    ode_n=[1000, 10000, 100000], ode_s=[1, 10, 100], det_l=[5, 6, 7, 8, 9, 10, 11],
    kmeans=[(k, n, d) for k in [10, 100, 1000] for n in [1000, 10000] for d in [8, 16]],
    hello=[1.0],
    gmm=[(d, k, 1000) for d in [2, 10, 20, 32, 64] for k in [5, 10, 25, 50, 100]],
    lstm=[(l, c) for l in [2, 4, 6] for c in [1024, 4096, 8192]],
    ba=list(range(1, 15)), ht=[("complicated", "big", i) for i in range(1, 13)])

def gen_gmm(*, seed, d, k, n, m, gamma):
    """As python/gradbench/gradbench/evals/gmm/run.py `generate` (same draw order)."""
    rng = np.random.default_rng(seed=seed)
    return {
        "d": d, "k": k, "n": n,
        "x": [list(rng.normal(size=d)) for _ in range(n)],
        "m": m, "gamma": gamma,
        "alpha": list(rng.normal(size=k)),
        "mu": [list(rng.uniform(size=d)) for _ in range(k)],
        "q": [list(rng.normal(size=d)) for _ in range(k)],
        "l": [list(rng.normal(size=d * (d - 1) // 2)) for _ in range(k)],
    }

def parse_ba(path):
    """As python/gradbench/gradbench/evals/ba/run.py `parse`."""
    lines = iter(open(path).read().splitlines())
    n, m, p = [int(v) for v in next(lines).split()]
    cam = [float(v) for v in next(lines).split()]
    x = [float(v) for v in next(lines).split()]
    w = float(next(lines))
    feat = [float(v) for v in next(lines).split()]
    return {"n": n, "m": m, "p": p, "cam": cam, "x": x, "w": w, "feat": feat}

def load_ht(model_dir, fn, read_us):
    """As python/gradbench/gradbench/evals/ht/io.py `read_hand_instance(...).to_dict()`."""
    D = ":"
    triangles = np.loadtxt(os.path.join(model_dir, "triangles.txt"), int, delimiter=D)
    bones = os.path.join(model_dir, "bones.txt")
    bone_names = [line.split(D)[0] for line in open(bones)]
    parents = np.loadtxt(bones, int, usecols=[1], delimiter=D).flatten()
    rel = np.loadtxt(bones, usecols=range(2, 18), delimiter=D).reshape(len(parents), 4, 4)
    inv_abs = np.loadtxt(bones, usecols=range(18, 34), delimiter=D).reshape(len(parents), 4, 4)
    vlines = open(os.path.join(model_dir, "vertices.txt")).read().splitlines()
    nb, nv = len(bone_names), len(vlines)
    positions = np.zeros((nv, 3)); weights = np.zeros((nv, nb))
    for iv, line in enumerate(vlines):
        atoms = line.split(D)
        positions[iv] = [float(a) for a in atoms[:3]]
        for i in range(int(atoms[8])):
            weights[iv, int(atoms[9 + i * 2])] = float(atoms[9 + i * 2 + 1])
    base_positions = np.ones((nv, 4)); base_positions[:, :3] = positions
    fid = open(fn)
    npts, ntheta = [int(v) for v in fid.readline().split()]
    rows = [fid.readline().split() for _ in range(npts)]
    correspondences = [int(r[0]) for r in rows]
    points = [[float(v) for v in r[1:]] for r in rows]
    us = [[float(v) for v in fid.readline().split()] for _ in range(npts)] if read_us else []
    theta = [float(fid.readline()) for _ in range(ntheta)]
    model = {"bone_count": nb, "bone_names": bone_names, "parents": parents.tolist(),
             "base_relatives": rel.tolist(), "inverse_base_absolutes": inv_abs.tolist(),
             "base_positions": base_positions.tolist(), "weights": weights.tolist(),
             "triangles": triangles.tolist(), "is_mirrored": False}
    return {"theta": theta, "data": {"model": model, "correspondences": correspondences,
            "points": points}, "us": us}

def gen_lstm(full_text, layer_count, char_count):
    """As python/gradbench/gradbench/evals/lstm/run.py `gen_lstm` (global np.random; run.py does
    not seed it, this script seeds 31337 once before the lstm jobs)."""
    import math
    use_text = full_text[:char_count]
    char_bits = math.ceil(math.log2(max(ord(c) for c in use_text)))
    text_mat = np.array([[int(b) for b in bin(ord(c))[2:].zfill(char_bits)] for c in use_text],
                        dtype=np.double)
    state = np.random.random((2 * layer_count, char_bits))
    main_params = np.random.random((2 * layer_count, char_bits * 4))
    extra_params = np.random.random((3, char_bits))
    return {"main_params": main_params.tolist(), "extra_params": extra_params.tolist(),
            "state": state.tolist(), "sequence": text_mat.tolist()}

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
    ap.add_argument("--gmm", nargs="+", help="d,k,n triples, e.g. 2,5,10 (m = 0, gamma = 1)")
    ap.add_argument("--lstm", nargs="+", help="l,c pairs, e.g. 2,4 (b follows from the text)")
    ap.add_argument("--ba", nargs="+", type=int, help="ADBench instance numbers (evals/ba/data/ba<i>_*.txt)")
    ap.add_argument("--ht", nargs="+", help="variant,model,i triples, e.g. simple,small,1")
    a = ap.parse_args()
    D = GB if a.gradbench_defaults else SMALL
    def pick(v, k): return v if v is not None else D[k]
    llsq_n, llsq_m = pick(a.llsq_n, "llsq_n"), pick(a.llsq_m, "llsq_m")
    lse_n = pick(a.lse_n, "lse_n")
    ode_n, ode_s = pick(a.ode_n, "ode_n"), pick(a.ode_s, "ode_s")
    det_l = pick(a.det_l, "det_l")
    km = [tuple(map(int, t.split(","))) for t in a.kmeans] if a.kmeans else D["kmeans"]
    hello = pick(a.hello, "hello")
    gmm = [tuple(map(int, t.split(","))) for t in a.gmm] if a.gmm else D["gmm"]
    lstm = [tuple(map(int, t.split(","))) for t in a.lstm] if a.lstm else D["lstm"]
    ba = a.ba if a.ba else D["ba"]
    ht = [(v, m, int(i)) for v, m, i in (t.split(",") for t in a.ht)] if a.ht else D["ht"]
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
    for d, k, n in sorted(gmm, key=lambda v: v[0] * v[1]):
        inp = gen_gmm(seed=31337, d=d, k=k, n=n, m=0, gamma=1.0)
        jobs.append(("gmm", f"d{d}-k{k}-n{n}", inp, ["objective", "jacobian"]))
    np.random.seed(31337)
    with open(os.path.join(a.gradbench, "evals", "lstm", "data", "lstm_full.txt"), encoding="utf8") as f:
        full_text = f.read(max(c for _, c in lstm))
    for l, c in sorted(lstm, key=lambda v: v[0] * v[1]):
        jobs.append(("lstm", f"l{l}-c{c}", gen_lstm(full_text, l, c), ["objective", "jacobian"]))

    import glob
    for i in ba:
        files = glob.glob(os.path.join(a.gradbench, "evals", "ba", "data", f"ba{i}_*.txt"))
        if files:
            jobs.append(("ba", f"ba{i}", parse_ba(files[0]), ["objective", "jacobian"]))
    for variant, model, i in ht:
        ddir = os.path.join(a.gradbench, "evals", "ht", "data", f"{variant}_{model}")
        files = glob.glob(os.path.join(ddir, f"hand{i}_*.txt"))
        if files:
            inp = load_ht(os.path.join(ddir, "model"), files[0], variant == "complicated")
            jobs.append(("ht", f"{variant}-{model}-hand{i}", inp, ["objective", "jacobian"]))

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
    # particle and saddle: tools/manual has no binary; the evals validate against the constants of
    # their own run.py `expect` (python/gradbench/gradbench/evals/{particle,saddle}/run.py).
    for ev, name, inp, val in [
            ("particle", "w0", {"w": 0.0}, 0.2071918746486116),
            ("saddle", "s1", {"start": [1.0, 1.0]}, [8.246324826140356e-06] * 4)]:
        outs = {fn: val for fn in ["rr", "ff", "fr", "rf"]}
        fname = f"{ev}-{name}.json"
        with open(os.path.join(OUT, fname), "w") as f:
            json.dump({"eval": ev, "input": inp, "outputs": outs,
                       "source": f"evals/{ev}/run.py expect"}, f)
        index.append(fname)
        rows.append((ev, name, "rr", shape(val), first(val)))
    with open(os.path.join(OUT, "index.json"), "w") as f:
        json.dump({"source": SOURCE, "files": index}, f, indent=1)
    print(f"{'eval':8}{'size':16}{'fn':10}{'shape':10}first")
    for r in rows: print(f"{r[0]:8}{r[1]:16}{r[2]:10}{r[3]:10}{r[4]!r}")
    for ev, name, e in failed: print("FAILED", ev, name, e, file=sys.stderr)
    sys.exit(1 if failed else 0)

main()
