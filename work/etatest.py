import sys, json
sys.path.insert(0, "/home/sprite/w20/work")
from kload import loadk
from feat2 import Lsetup, root_mod, leg, pari
from feat import pe_levels
from combo import quartic
from k3 import f2_consistent
from collections import Counter
d = int(sys.argv[1])
eta = json.load(open(f"eta_{d}.json"))
ks = loadk(d)
qs = sorted(q for q in ks if str(q) in eta and eta[str(q)][0] == 3)
H = {q: (eta[str(q)][1][0][0] ^ eta[str(q)][1][0][1]) for q in qs}
print(d, len(qs), Counter((H[q], ks[q]) for q in qs))
pol, gens = Lsetup(d)
lv = pe_levels(d, qs)
def feats(q):
    r = root_mod(pol, q)
    vals = [int(pari.lift(pari.subst(g, "t", pari.Mod(r, q)))) for g in gens]
    return [leg(v, q) for v in vals], [quartic(v, q) for v in vals]
F = {q: feats(q) for q in qs}
def oh(vals):
    keys = sorted(set(vals.values())); return {q: [int(vals[q] == k) for k in keys] for q in vals}
Q8 = oh({q: q % 8 for q in qs}); Q16 = oh({q: q % 16 for q in qs}); LV = oh({q: lv[q] for q in qs})
for h in (0, 1):
    sub = [q for q in qs if H[q] == h]
    y = [ks[q] for q in sub]
    for name, fn in (("q8", lambda q: Q8[q]), ("q16+lev", lambda q: Q16[q] + LV[q]), ("L+q16+lev", lambda q: F[q][0] + Q16[q] + LV[q]),
                     ("L+Q4+q16+lev", lambda q: F[q][0] + F[q][1] + Q16[q] + LV[q])):
        rows = [fn(q) + [1] for q in sub]
        print("eta =", h, "n", len(sub), name, len(rows[0]), f2_consistent(rows, y))
