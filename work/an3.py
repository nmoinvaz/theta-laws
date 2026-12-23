import json, math
from sympy import factorint
rows = json.load(open("work/rows.json"))
def nat(m):
    s = 1
    for l, e in factorint(m).items():
        if l == 2: s *= (-1) ** e
        elif l == 3: s *= (-1) ** e
        elif l % 4 == 3: s *= (-1) ** e
    return s
def isnorm(m):
    return all(l in (2, 3) or l % 12 in (1, 11) or e % 2 == 0 for l, e in factorint(m).items())
ok = 0; S = []
for p, x, y, B1, B5 in rows:
    a1 = isnorm(abs(B1)); a5 = isnorm(abs(B5))
    ok += a1 and a5
    s5 = (1 if B5 > 0 else -1) * nat(abs(B5)); s1 = (1 if B1 > 0 else -1) * nat(abs(B1))
    S.append((p, s1, s5))
print("norm-shaped", ok, len(rows))
print("s1==s5", sum(a == b for _, a, b in S), len(S))
print("s=+", sum(a == 1 for _, a, b in S))
print([(p, s5) for p, s1, s5 in S][:60])
