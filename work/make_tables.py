"""markdown tables for proofs/inert-261.md from a results file"""
import re
import sys
from collections import defaultdict

path = sys.argv[1]
blocks, cur = [], None
for line in open(path):
    line = line.rstrip("\n")
    if line.startswith("# python"):
        cur = [line, []]
        blocks.append(cur)
    elif cur is not None and line:
        cur[1].append(line)

law = [b for b in blocks if "--step law" in b[0] or "--step" not in b[0] or b[0].startswith("# python laws/inert_261.py --d")]
rows = defaultdict(dict)
tot = dict(sets=0, twists=0, fail=0, fb=0, plus=0, plusfail=0)
for hdr, lines in law:
    key = "all" if "--zonly" not in hdr and "--Q 1000" not in hdr and "--Q 300" not in hdr else "x"
    for ln in lines:
        m = re.match(r"check, d = (\d+), k = (\d+): (\d+) sets of primes q ≤ (\d+)(, φ_q = 0 at each prime)?", ln)
        if m:
            d, k, n, Q, z = int(m[1]), int(m[2]), int(m[3]), int(m[4]), bool(m[5])
            hist = eval(re.search(r"\(v, dimension\): (\[.*?\]); classes", ln)[1])
            sig = int(re.search(r"\|σ\| ≤ (\d+)", ln)[1])
            tw = int(re.search(r"all of them; (\d+) twists by n", ln)[1])
            fl = int(re.search(r"failures (\d+); ellrank", ln)[1])
            fb = int(re.search(r"fallbacks (\d+)", ln)[1])
            bad = int(re.search(r"all but (\d+);", ln)[1])
            cur = dict(d=d, k=k, n=n, Q=Q, z=z, hist=hist, sig=sig, tw=tw, fail=fl + bad, fb=fb, hdr=hdr)
            rows[hdr][d, k] = cur
            tot["sets"] += n; tot["twists"] += tw; tot["fail"] += fl + bad; tot["fb"] += fb
        m = re.match(r"both signs, d = (\d+), k = (\d+): the twists by D = \+m \(m or 4m, D fundamental\) of (\d+) of these sets.*failures (\d+)", ln)
        if m:
            tot["plus"] += int(m[3]); tot["plusfail"] += int(m[4])
            rows[hdr][int(m[1]), int(m[2])]["plus"] = int(m[3])
        m = re.match(r"controls, d = (\d+), k = (\d+), failures of (\d+) sets: one entry of M flipped (\d+), diagonal set to 1 (\d+), \(258\) applied to the first two primes (\S+)", ln)
        if m:
            c = rows[hdr][int(m[1]), int(m[2])]
            c.update(flip=int(m[4]), diag=int(m[5]), p258=m[6])

def table(hdr):
    out = ["| $`d`$ | $`k`$ | sets | twists at $`n \\ne 1`$ | $`\\dim \\mathrm{Sel}_2`$: 0 / 2 / 4 / 6 | $`\\max v`$ | $`\\max \\lvert\\sigma\\rvert`$ | flip | diagonal | (258) on 2 primes |",
           "|---|---|---|---|---|---|---|---|---|---|"]
    for (d, k), c in sorted(rows[hdr].items()):
        dims = defaultdict(int)
        mv = 0
        for (v, dm), cnt in c["hist"]:
            dims[dm] += cnt
            mv = max(mv, v)
        out.append(f"| {d} | {k} | {c['n']} | {c['tw']} | {dims[0]} / {dims[2]} / {dims[4]} / {dims[6]} | {mv} | {c['sig']} | {c['flip']} | {c['diag']} | {c['p258'].replace('n/a', 'n/a')} |")
    return "\n".join(out)

if __name__ == "__main__":
    for hdr in rows:
        print(hdr)
        print(table(hdr))
        print()
    print(tot)
