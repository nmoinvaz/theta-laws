import json
from sympy import factorint
from collections import Counter
c = Counter()
def isnorm(m):
    return all(l in (2, 3) or l % 12 in (1, 11) or e % 2 == 0 for l, e in factorint(m).items())
for f in ("work/comp_a.json", "work/comp_b.json"):
    for d in json.load(open(f)):
        c["n"] += 1; c["norm"] += isnorm(abs(d["B"]))
print(c)
