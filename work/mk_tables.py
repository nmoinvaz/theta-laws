import re, sys
from collections import defaultdict
text = open(sys.argv[1]).read()
base = defaultdict(dict)
order = []
for l in text.splitlines():
    m = re.match(r"base, d = (\d+), q = (\d+), class (\S+) ≡ (\d) \(mod 8\), \(−n/q\) = +(-?\d): m = (\d+), ellrank \[(\d), (\d), (\d)\], count (\d), t = (\d), κ", l)
    if m:
        d, q, c, r, e, mm, r1, r2, s, k, t = m.groups()
        base[(int(d), int(q))][(c, int(r), int(e))] = (int(mm), int(t), int(k))
cols = [("m", 3, -1), ("m", 3, 1), ("m", 7, -1), ("m", 7, 1), ("4n", 1, -1), ("4n", 1, 1), ("4n", 5, -1), ("4n", 5, 1)]
hdr = "| $`(d, q)`$ | " + " | ".join(("$`m \\equiv %d`$" % r if c == "m" else "$`n' \\equiv %d`$" % r) + ", $`(-n/q) = %s`$" % ("+1" if e > 0 else "-1") for c, r, e in cols) + " | $`\\kappa`$ |"
print(hdr)
print("|---|" + "---|" * (len(cols) + 1))
for (d, q), row in base.items():
    ks = {(t + k) % 2 for (_, t, k) in row.values()}
    print(f"| ({d}, {q}) | " + " | ".join("%d (%d, %d)" % row[c] for c in cols) + f" | {ks.pop() if len(ks) == 1 else '?'} |")
print()
rows = []
for l in text.splitlines():
    m = re.match(r"check, d = (\d+), q = (\d+): (\d+) twists with m ≤ (\d+), (\d+) s; .*s = 2 at (\d+) twists", l)
    if m: rows.append(m.groups())
print("| $`(d, q)`$ | twists | $`m \\le`$ | $`s = 2`$ at | $`s = 0`$ at |")
print("|---|---|---|---|---|")
for d, q, n, X, t, s2 in rows:
    print(f"| ({d}, {q}) | {n} | {X} | {s2} | {int(n) - int(s2)} |")
