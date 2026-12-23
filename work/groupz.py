import re
import sys
for d in sys.argv[1:]:
    t = open(f"/home/sprite/w34/work/test{d}.txt").read().split("\n")
    i = t.index("  target κ")
    j = [k for k, l in enumerate(t) if l.startswith("  target ") and k > i][0]
    zs, zp, rows = [], [], []
    for l in t[i + 1:j]:
        m = re.match(r"\s+(.+?)\s+(\d+) bits, m =\s+(\d+), mean\s+([0-9.]+), χ²/df\s+([0-9.]+) \(z\s*([+-][0-9.]+)\), purity ([0-9.]+) vs ([0-9.]+) \(z\s*([+-][0-9.]+)\)", l)
        if not m:
            continue
        name = m.group(1)
        rows.append((name, int(m.group(3)), float(m.group(6)), float(m.group(9))))
        if "generators" not in name:
            zs.append(float(m.group(6)))
            zp.append(float(m.group(9)))
    print(d, "governed groups:", len(zs), "chi2 z in", min(zs), max(zs), "purity z in", min(zp), max(zp))
    for r in rows:
        if "generators" in r[0]:
            print("   ", r)
