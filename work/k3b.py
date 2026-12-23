import sys, json, itertools
sys.path.insert(0, "/home/sprite/w20/laws"); sys.path.insert(0, "/home/sprite/w20/work")
import cypari2
from inert_weighted import CURVES
from kload import loadk
from k3 import f2_consistent
d, a, b, qmax, j = map(int, sys.argv[1:6])
pari = cypari2.Pari(); pari.allocatemem(10**9)
E = pari.ellinit(CURVES[d]); a4, a6 = -27 * int(E[9]), -54 * int(E[10])
Lp = pari(f"t^3 + ({a4})*t + ({a6})")
L = pari.bnfinit(Lp, 1)
rnf = pari.rnfinit(L, pari(f"y^2 + {d}"))
Kabs = pari.bnfinit(pari.rnfinit(L, pari(f"y^2 + {d}")).rnf_get_polabs() if hasattr(rnf, "rnf_get_polabs") else rnf[10][0], 1)
print("K3 abs", Kabs.nf_get_pol(), Kabs.bnf_get_cyc(), flush=True)
bnr = pari.bnrinit(Kabs, pari(2) ** a * pari(d) ** b, 1)
cyc = [int(c) for c in bnr[4][1]]
M = 2 ** j
idx = [i for i, c in enumerate(cyc) if c % M == 0]
ks = loadk(d, qmax); qs = sorted(ks); y = [ks[q] for q in qs]
def arcfeats(c):
    out = []
    for i in idx:
        for s in range(M):
            v = (c[i] + s) % M
            out += [(v >> t) & 1 for t in range(j)]
    return out
cl = {}
for q in qs:
    prs = pari.idealprimedec(L, q)
    p1 = [p for p in prs if int(p[3]) == 1][0]
    gen = pari.nfbasistoalg(L, pari.bnfisprincipal(L, p1, 1)[1])
    up = pari.rnfeltup(rnf, gen)
    PK = pari.idealprimedec(Kabs, q)
    assert len(PK) == 3
    abs1 = [P for P in PK if int(pari.idealval(Kabs, up, P)) > 0]
    abs2 = [P for P in PK if int(pari.idealval(Kabs, up, P)) == 0]
    assert len(abs1) == 1 and len(abs2) == 2, (q, len(abs1), len(abs2))
    c1 = [int(x) for x in pari.bnrisprincipal(bnr, abs1[0], 0)]
    c2 = sorted([[int(x) for x in pari.bnrisprincipal(bnr, P, 0)] for P in abs2])
    cl[q] = (c1, c2)
print(d, len(qs), "cyc", cyc, flush=True)
json.dump({"cyc": cyc, "qs": qs, "cl": [cl[q] for q in qs]}, open(f"k3b_{d}_{a}{b}.json", "w"))
for tag, fn in (("P1", lambda q: arcfeats(cl[q][0])),
                ("P1 + P2sorted", lambda q: arcfeats(cl[q][0]) + arcfeats(cl[q][1][0]) + arcfeats(cl[q][1][1])),
                ("P1 + P2+P3 sum", lambda q: arcfeats(cl[q][0]) + arcfeats([x + y for x, y in zip(*cl[q][1])]))):
    rows = [fn(q) + [1] for q in qs]
    print(tag, len(rows[0]), f2_consistent(rows, y), flush=True)
