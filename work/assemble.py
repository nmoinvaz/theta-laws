import re
import subprocess
import sys

W = "/home/sprite/w34/work/"
out = []
scan_lines = {}
for log in ("scan_log2.txt", "scan_log4.txt", "scan_log.txt"):
    try:
        for l in open(W + log):
            m = re.match(r"d = (\d+), q in \[(\d+), (\d+)\]", l)
            if m and (int(m.group(1)) not in scan_lines):
                scan_lines[int(m.group(1))] = l.rstrip("\n")
    except FileNotFoundError:
        pass
cmd = "uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py"
for d in (163, 43, 19, 67, 11):
    hi = 10000000 if d == 11 else 3000000
    out.append(f"## {cmd} --part scan --d {d} --qlo 1 --qhi {hi} --workers 3 --dump work/field_{d}.txt")
    out.append(scan_lines.get(d, "MISSING"))
for d in (11, 19, 43, 67, 163):
    out.append(f"## {cmd} --part test --d {d} --dump work/field")
    for l in open(W + f"test{d}.txt"):
        l = l.rstrip("\n")
        if l.startswith("PARI") or l.startswith("nice") or l.startswith("real") or l.startswith("user") or l.startswith("sys") or not l.strip():
            continue
        out.append(l)
open("/home/sprite/w34/results/inert_kappa_field.txt", "w").write("\n".join(out) + "\n")
print(len(out), "lines")
