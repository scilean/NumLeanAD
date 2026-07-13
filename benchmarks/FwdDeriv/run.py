#!/usr/bin/env python3
"""Fresh- and warm-process scaling benchmarks for fwd_deriv.

Each measurement writes one small Lean source file and invokes `lake env lean`.
The generated sources and complete process logs are retained in the output directory.
This directory is deliberately outside the NumLeanAD library and is not imported by it.
"""

from __future__ import annotations

import argparse
import csv
import re
import statistics
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MODES = ("full", "skip-kernel", "synthetic", "data")
PROFILE_RE = re.compile(r"fwd_deriv profile: (.*)")
TACTIC_TIME_RE = re.compile(
    r"tactic execution of NumLean\.Tactic\.FwdDeriv\.fwdDeriv took ([0-9]+(?:\.[0-9]+)?)(ms|s)")


def left_mul(n: int) -> str:
    return " * ".join(["x"] * n)


def balanced_mul(n: int) -> str:
    nodes = ["x"] * n
    while len(nodes) > 1:
        nodes = [f"({nodes[i]} * {nodes[i + 1]})" for i in range(0, len(nodes), 2)]
    return nodes[0]


def nested_lets(n: int) -> str:
    lines = []
    previous = "x"
    for i in range(n):
        name = f"y{i}"
        lines.append(f"let {name} := {previous} * x")
        previous = name
    return "; ".join(lines + [previous])


def product_type(n: int) -> str:
    return "ℝ × (" * (n - 1) + "ℝ" + ")" * (n - 1)


def tuple_expr(names: list[str]) -> str:
    result = names[-1]
    for name in reversed(names[:-1]):
        result = f"({name}, {result})"
    return result


def projection_case(n: int, sparse: bool) -> tuple[str, str, str, str]:
    xs = [f"x{i}" for i in range(n)]
    dxs = [f"dx{i}" for i in range(n)]
    x = tuple_expr(xs)
    dx = tuple_expr(dxs)
    def access(index: int) -> str:
        return "z" + ".2" * index + (".1" if index < n - 1 else "")
    if sparse:
        y = f"({xs[0]}, {xs[n // 2]}, {xs[-1]})"
        body = f"({access(0)}, {access(n // 2)}, {access(n - 1)})"
    else:
        y = xs[-1]
        body = access(n - 1)
    binders = " ".join(xs + dxs)
    return product_type(n), binders, x, dx, y, body


def target(case: str, size: int) -> tuple[str, str]:
    """Return theorem binders and a HasFwdDeriv target with a generated output metavariable."""
    if case == "left-mul":
        y = left_mul(size)
        return "(x dx : ℝ)", f"HasFwdDeriv ℝ (fun x : ℝ => {y}) x ({y}) (x, dx) ?_"
    if case == "balanced-mul":
        y = balanced_mul(size)
        return "(x dx : ℝ)", f"HasFwdDeriv ℝ (fun x : ℝ => {y}) x ({y}) (x, dx) ?_"
    if case == "lets":
        y = nested_lets(size)
        return "(x dx : ℝ)", f"HasFwdDeriv ℝ (fun x : ℝ => {y}) x ({y}) (x, dx) ?_"
    if case == "pi":
        y = f"(fun _ : Fin {size} => x)"
        return "(x dx : ℝ)", f"HasFwdDeriv ℝ (fun x : ℝ => {y}) x {y} (x, dx) ?_"
    if case == "sum":
        y = f"(∑ _i : Fin {size}, x)"
        f = f"(∑ _i : Fin {size}, fun x : ℝ => x)"
        return "(x dx : ℝ)", f"HasFwdDeriv ℝ {f} x {y} (x, dx) ?_"
    if case in ("projection-one", "projection-sparse"):
        ty, binders, x, dx, y, body = projection_case(size, case.endswith("sparse"))
        return f"({binders} : ℝ)", f"HasFwdDeriv ℝ (fun z : {ty} => {body}) {x} {y} ({x}, {dx}) ?_"
    if case == "unsupported":
        y = left_mul(size)
        return "(x dx : ℝ) (unknown : ℝ → ℝ)", f"HasFwdDeriv ℝ (fun x : ℝ => unknown ({y})) x (unknown ({y})) (x, dx) ?_"
    raise ValueError(case)


def tactic_config(proof: str, product_projection: bool) -> str:
    return f"(proof := {proof}) (profile := true) (productProjection := {str(product_projection).lower()})"


def source(case: str, size: int, mode: str, profiler: str, trace_threshold: int,
           product_projection: bool) -> str:
    binders, proposition = target(case, size)
    profiler_options = ""
    if profiler == "lean":
        profiler_options = "set_option profiler true\n"
    elif profiler == "trace":
        profiler_options = (
            "set_option trace.profiler true\n"
            f"set_option trace.profiler.threshold {trace_threshold}\n"
        )
    prelude = f"import NumLeanAD.Tactic.FwdDeriv\n\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\nset_option synthInstance.maxSize 100000\n{profiler_options}\nopen NumLean\nopen scoped BigOperators\n\n"
    if mode == "data":
        return prelude + f"section\nvariable {binders}\n#fwd_deriv {tactic_config('synthetic', product_projection)} {proposition}\nend\n"
    proof = "synthetic" if mode == "synthetic" else "full"
    option = "set_option debug.skipKernelTC true in\n" if mode == "skip-kernel" else ""
    if case == "unsupported":
        body = f"example {binders} : True := by\n  fail_if_success\n    have : {proposition} := by fwd_deriv {tactic_config(proof, product_projection)}\n  trivial\n"
    else:
        # A declaration-header `_` is resolved before its proof. Keep the generated output in a
        # local `have`, exactly as clients of the tactic do, so the tactic can assign it.
        body = f"{option}example {binders} : True := by\n  have : {proposition} := by\n    fwd_deriv {tactic_config(proof, product_projection)}\n  trivial\n"
    return prelude + body


def warm_source(case: str, size: int, mode: str, product_projection: bool, runs: int) -> str:
    if case == "unsupported":
        raise ValueError("warm benchmarks do not support expected-failure cases")
    binders, proposition = target(case, size)
    proof = "synthetic" if mode == "synthetic" else "full"
    declaration_prefix = f"warm_{case.replace('-', '_')}_{size}_{mode.replace('-', '_')}"
    declarations = []
    for i in range(runs):
        if mode == "data":
            section_name = f"{declaration_prefix}_{i}"
            declarations.append(
                f"section {section_name}\n"
                f"variable {binders}\n"
                f"#fwd_deriv {tactic_config('synthetic', product_projection)} {proposition}\n"
                f"end {section_name}\n")
        else:
            option = "set_option debug.skipKernelTC true in\n" if mode == "skip-kernel" else ""
            declarations.append(
                f"{option}theorem {declaration_prefix}_{i} {binders} : True := by\n"
                f"  have : {proposition} := by\n"
                f"    fwd_deriv {tactic_config(proof, product_projection)}\n"
                "  trivial\n")
    return ("import NumLeanAD.Tactic.FwdDeriv\n\nset_option maxRecDepth 10000\n"
            "set_option maxHeartbeats 0\nset_option synthInstance.maxSize 100000\n"
            "set_option profiler true\n\nopen NumLean\nopen scoped BigOperators\n\n" +
            "\n".join(declarations))


def smoke_check_sources() -> None:
    full = warm_source("left-mul", 3, "full", True, 2)
    skip = warm_source("left-mul", 3, "skip-kernel", True, 2)
    synthetic = warm_source("left-mul", 3, "synthetic", True, 2)
    data = warm_source("left-mul", 3, "data", True, 2)
    checks = (
        ("(proof := full)" in full and "theorem warm_" in full, "full warm source"),
        ("set_option debug.skipKernelTC true in" in skip, "skip-kernel warm source"),
        ("(proof := synthetic)" in synthetic, "synthetic warm source"),
        (data.count("#fwd_deriv") == 2 and "theorem warm_" not in data, "data warm source"),
    )
    for valid, description in checks:
        if not valid:
            raise RuntimeError(f"invalid {description}")
    try:
        warm_source("unsupported", 17, "full", True, 2)
    except ValueError:
        pass
    else:
        raise RuntimeError("unsupported warm source was not rejected")


def parse_profile(output: str) -> str:
    matches = PROFILE_RE.findall(output)
    return matches[-1] if matches else ""


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--repetitions", type=int, default=3)
    parser.add_argument("--suite", choices=("core", "representative", "all"), default="all")
    parser.add_argument("--case", dest="only_case", help="run one family from the selected suite")
    parser.add_argument("--size", type=int, help="run one generated size (requires --case)")
    parser.add_argument("--mode", choices=MODES, help="run one mode")
    parser.add_argument("--product-projection", choices=("old", "new", "both"), default="new",
                        help="select explicit legacy false, default true, or both paths")
    parser.add_argument("--warm-runs", type=int, metavar="N",
                        help="run N distinct same-shape declarations in one Lean process")
    parser.add_argument("--smoke-check", action="store_true",
                        help="validate generated warm source semantics and exit")
    parser.add_argument("--output", type=Path, default=ROOT / "benchmarks/FwdDeriv/results")
    profiler_group = parser.add_mutually_exclusive_group()
    profiler_group.add_argument("--lean-profiler", action="store_true",
                                help="generate the benchmark with `set_option profiler true`")
    profiler_group.add_argument("--trace-profiler", action="store_true",
                                help="opt in to `set_option trace.profiler true`")
    parser.add_argument("--trace-threshold", type=int, default=50, metavar="MS",
                        help="trace profiler threshold in milliseconds (default: 50)")
    args = parser.parse_args()
    if args.smoke_check:
        smoke_check_sources()
        return
    if args.size is not None and not args.only_case:
        parser.error("--size requires --case")
    if args.trace_threshold <= 0:
        parser.error("--trace-threshold must be nonzero")
    if args.warm_runs is not None and args.warm_runs < 2:
        parser.error("--warm-runs must be at least 2")
    core = [("left-mul", n) for n in (3, 9, 17, 33, 65)]
    representative = [("balanced-mul", 32), ("lets", 16), ("pi", 16), ("sum", 16),
                      *(case for n in (8, 16, 32) for case in (("projection-one", n), ("projection-sparse", n))),
                      ("unsupported", 17)]
    cases = core if args.suite == "core" else representative if args.suite == "representative" else core + representative
    if args.only_case:
        cases = [item for item in cases if item[0] == args.only_case]
        if args.size is not None:
            cases = [item for item in cases if item[1] == args.size]
        if not cases:
            size = f" at size {args.size}" if args.size is not None else ""
            raise SystemExit(f"case {args.only_case!r}{size} is not in suite {args.suite!r}")
    modes = (args.mode,) if args.mode else MODES
    if args.warm_runs and any(case == "unsupported" for case, _ in cases):
        parser.error("--warm-runs does not support the expected-failure 'unsupported' case")
    paths = (("old", False), ("new", True)) if args.product_projection == "both" else (
        (args.product_projection, args.product_projection == "new"),)
    profiler = "trace" if args.trace_profiler else "lean" if args.lean_profiler else "off"
    if profiler == "trace":
        unsafe = [(case, size) for case, size in cases
                  if (case == "left-mul" and size >= 65)
                  or (case.startswith("projection-") and size >= 32)]
        if unsafe:
            parser.error("trace profiling is bounded: do not use left-mul-65 or projection-32 until a smaller trace is verified")
    args.output.mkdir(parents=True, exist_ok=True)

    rows: list[dict[str, object]] = []
    baseline = "import NumLeanAD.Tactic.FwdDeriv\n"
    jobs = [("import", 0, "baseline", "none", baseline)] + [
        (case, size, mode, path,
         warm_source(case, size, mode, enabled, args.warm_runs)
         if args.warm_runs else source(case, size, mode, profiler, args.trace_threshold, enabled))
        for case, size in cases for mode in modes for path, enabled in paths
    ]
    for case, size, mode, path, text in jobs:
        stem = f"{case}-{size}-{mode}" + (f"-{path}" if path != "none" else "")
        lean_file = args.output / f"{stem}.lean"
        lean_file.write_text(text)
        elapsed = []
        profile = ""
        repetitions = args.repetitions
        for repetition in range(1, repetitions + 1):
            start = time.perf_counter()
            process = subprocess.run(
                ["lake", "env", "lean", str(lean_file)], cwd=ROOT, text=True,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            seconds = time.perf_counter() - start
            log = process.stdout
            log_kind = f"{profiler}-profiler" if profiler != "off" and case != "import" else "run"
            (args.output / f"{stem}-{repetition}.{log_kind}.log").write_text(log)
            expected_failure = case == "unsupported" and mode == "data"
            if process.returncode and not (expected_failure and "no forward-derivative rule completed" in log):
                raise SystemExit(f"{stem} failed (see {stem}-{repetition}.{log_kind}.log)")
            if not process.returncode and expected_failure:
                raise SystemExit(f"{stem} unexpectedly succeeded (see {stem}-{repetition}.{log_kind}.log)")
            elapsed.append(seconds)
            profile = parse_profile(log) or profile
            profiles = PROFILE_RE.findall(log)
            command_ms = [str(float(value) * (1000 if unit == "s" else 1))
                          for value, unit in TACTIC_TIME_RE.findall(log)] if args.warm_runs else []
            rows.append({"case": case, "size": size, "mode": mode, "path": path,
                         "repetition": repetition, "seconds": f"{seconds:.6f}",
                         "profile": parse_profile(log), "profiles": " || ".join(profiles),
                         "command_ms": "|".join(command_ms)})
        print(f"{case:18} {size:3} {mode:11} median={statistics.median(elapsed):.3f}s {profile}", flush=True)

    raw_path = args.output / "raw.csv"
    if raw_path.exists():
        with raw_path.open(newline="") as stream:
            rows = list(csv.DictReader(stream)) + rows
    with raw_path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=("case", "size", "mode", "path", "repetition",
                                                        "seconds", "profile", "profiles", "command_ms"))
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
