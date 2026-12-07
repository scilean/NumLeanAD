#!/usr/bin/env python3
# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Update `#guard_msgs` docstrings from a build log's diffs: `update_pins.py LOG`.

Each mismatch in LOG (`error: FILE:LINE:COL: ❌️ Docstring on #guard_msgs does not match …` followed by
the diff, lines prefixed `  `, `- `, `+ `) is applied to FILE: the old text (context and `-` lines)
is replaced by the new (context and `+` lines). Review the result with `git diff`."""
import re, sys

log = open(sys.argv[1]).read().splitlines()
i = 0
edits = {}
while i < len(log):
    m = re.match(r"error: (\S+\.lean):(\d+):\d+: .*Docstring on `#guard_msgs` does not match", log[i])
    if not m:
        i += 1; continue
    f = m.group(1); i += 1
    old, new = [], []
    while i < len(log) and not log[i].startswith("error:") and not log[i].startswith("Some required") \
            and not log[i].startswith("✖") and not log[i].startswith("⚠"):
        l = log[i]
        if l.startswith("- ") or l == "-":
            old.append(l[2:])
        elif l.startswith("+ ") or l == "+":
            new.append(l[2:])
        elif l.startswith("  ") or l == "":
            old.append(l[2:]); new.append(l[2:])
        i += 1
    while old and old[-1] == "" and new and new[-1] == "":
        old.pop(); new.pop()
    while old and old[0] == "" and new and new[0] == "":
        old.pop(0); new.pop(0)
    edits.setdefault(f, []).append(("\n".join(old), "\n".join(new)))
for f, es in edits.items():
    s = open(f).read()
    for o, n in es:
        if o in s:
            s = s.replace(o, n, 1)
        else:
            print(f"{f}: block not found ({o[:60]!r})")
    open(f, "w").write(s)
    print(f"{f}: {len(es)} block(s)")
