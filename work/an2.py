import json, math
from collections import Counter
r = json.load(open("work/pr_2000.json")) + json.load(open("work/pr_12000.json"))
ok = bad = 0; c5 = Counter(); c1 = []
rows = []
for o in r:
    if o["zero1"] or o["zero5"]: continue
    T, T5 = o["T"][0], o["T5"][0]
    x = (T + T5) / 2; y = (T - T5) / (2 * math.sqrt(3))
    B1, B5 = round(o["B1"]), round(o["B5"])
    assert abs(o["B1"] - B1) < 1e-6 and abs(o["B5"] - B5) < 1e-6, o["p"]
    assert abs(x - round(x)) < 1e-6 and abs(y - round(y)) < 1e-6
    x, y = round(x), round(y)
    if B1 * B5 == x * x - 3 * y * y: ok += 1
    else: bad += 1
    c5[B5] += 1
    rows.append((o["p"], x, y, B1, B5))
print("B1B5=N", ok, bad)
print(sorted(c5.items()))
print("max|B1|/p^(1/3)", max(abs(r_[3]) / r_[0] ** (1 / 3) for r_ in rows))
for r_ in rows[:40]: print(r_)
json.dump(rows, open("work/rows.json", "w"))
