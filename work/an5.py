import json, math
from sympy import factorint
rows = json.load(open("work/rows.json"))
def nat(m):
    s = 1
    for l, e in factorint(m).items():
        if l == 2 or l == 3 or l % 4 == 3: s *= (-1) ** e
    return s
sg = lambda v: 1 if v > 0 else -1 if v < 0 else 0
tab = {}
for p, x, y, B1, B5 in rows:
    s = sg(B5) * nat(abs(B5))
    T = x + y * math.sqrt(3); T5 = x - y * math.sqrt(3)
    feats = {"sx": sg(x), "sy": sg(y), "sT": sg(T), "sT5": sg(T5), "sN": sg(x*x-3*y*y), "sB5": sg(B5), "sB1": sg(B1),
             "natB5": nat(abs(B5)), "x%2": x % 2, "y%2": y % 2, "p%8": p % 8, "p%5": p % 5, "p%7": p%7, "p%9": p%9}
    for k, v in feats.items():
        tab.setdefault(k, {}).setdefault(v, [0, 0])[0 if s == 1 else 1] += 1
for k, d in tab.items(): print(k, {v: tuple(c) for v, c in sorted(d.items())})
