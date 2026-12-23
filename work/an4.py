import json, math, cmath
from collections import Counter
r = json.load(open("work/pr_2000.json")) + json.load(open("work/pr_12000.json"))
cnt = Counter(); frac = 0; n = 0
rows = []
for o in r:
    pib = complex(*o["pib"]); th = cmath.phase(pib)
    ks = {}
    for a in (1, 5, 7, 11):
        u = complex(*o["U"][str(a)])
        if abs(u) < 1e-9: continue
        ph = cmath.phase(u) - a * th / 12
        k = ph / (math.pi / 12)
        n += 1
        if abs(k - round(k)) > 1e-5: frac += 1
        ks[a] = round(k) % 24
    rows.append((o["p"], o["p"] % 36, ks))
print("non-integer k:", frac, "of", n)
for x in rows[:50]: print(x)
