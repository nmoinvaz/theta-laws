import sys, json
sys.path.insert(0, "/home/sprite/w20/laws"); sys.path.insert(0, "/home/sprite/w20/work")
import cypari2
from inert_weighted import CURVES
from kload import loadk
d, qmax = int(sys.argv[1]), int(sys.argv[2])
pari = cypari2.Pari(); pari.allocatemem(10**9)
E = pari.ellinit(CURVES[d])
ks = loadk(d, qmax)
Ds = [(e, a, b) for e in (1, -1) for a in (0, 1) for b in (0, 1)]
out = {}
for q in sorted(ks):
    row = {}
    for e, a, b in Ds:
        D = e * 2 ** a * d ** b * q
        D = D if D % 4 in (0, 1) else 4 * D
        T = pari.ellinit(pari.elltwist(E, D))
        r = pari.ellrank(T)
        row[f"{e}.{a}.{b}"] = [int(r[0]), int(r[1]), int(r[2])]
    out[q] = (ks[q], row)
json.dump(out, open(f"twists_{d}.json", "w"))
from collections import Counter
for key in out[sorted(out)[0]][1]:
    c = Counter((out[q][0], tuple(out[q][1][key])) for q in out)
    print(key, sorted(c.items()))
