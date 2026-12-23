import re
import sys

for d in sys.argv[1:]:
    t = open(f"/home/sprite/w34/work/test{d}.txt").read().split("\n")
    row = {}
    m = re.match(r"d = \d+: (\d+) eligible q in \[(\d+), (\d+)\], (\d+) bits", t[0] if t[0].startswith("d =") else [l for l in t if l.startswith("d = ")][0])
    row["N"] = m.group(1)
    row["range"] = f"{m.group(2)}..{m.group(3)}"
    for l in t:
        for key, tag in (("gov", "  governed bits (P_E"), ("nsp", "  governed bits + normalized")):
            if l.startswith(tag):
                kind = "par" if "correlation with a parity" in l else "chi"
                best = re.search(r"largest ([0-9.]+) at", l).group(1)
                nul = max(float(x) for x in re.search(r"shuffle\(s\) of κ: ([0-9., ]+)$", l).group(1).split(","))
                row[f"{key}_{kind}"] = f"{best} ({nul})"
        if l.startswith("    κ, governed bits:"):
            row["fit_gov"] = l.split(":", 1)[1].strip()
        if l.startswith("    κ, governed + all"):
            row["fit_all"] = l.split(":", 1)[1].strip()
    print(d, row)
