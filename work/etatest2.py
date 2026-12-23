import sys, json, itertools
sys.path.insert(0, "/home/sprite/w20/work")
from combo import *
d = 11
qs, ks, G = build(d, 30000)
eta = json.load(open(f"eta_{d}.json"))
mj = json.load(open(f"mut_{d}.json")); M = {q: m for q, m in zip(mj["qs"], mj["mut"])}
qs = [q for q in qs if str(q) in eta and q in M and eta[str(q)][0] == 3]
H = {q: (eta[str(q)][1][0][0] ^ eta[str(q)][1][0][1]) for q in qs}
for h in (0, 1):
    sub = [q for q in qs if H[q] == h]; y = [ks[q] for q in sub]
    for name, fn in (("mut12", lambda q: M[q]), ("mut12+F28", lambda q: M[q] + G["symF"][q]),
                     ("mut12+F28+L+q16+lev", lambda q: M[q] + G["symF"][q] + G["Lq"][q] + G["q16"][q] + G["lev"][q]),
                     ("mut12+F28+L+q16+lev+Q4", lambda q: M[q] + G["symF"][q] + G["Lq"][q] + G["q16"][q] + G["lev"][q] + G["Lq4"][q])):
        rows = [fn(q) + [1] for q in sub]
        print("eta", h, "n", len(sub), name, len(rows[0]), f2_consistent(rows, y), flush=True)
