import sys, json, itertools
sys.path.insert(0, "/home/sprite/w20/laws"); sys.path.insert(0, "/home/sprite/w20/work")
import cypari2
from inert_weighted import CURVES
from inert_255_proof import loc_sq
from inert_257 import kummer_class
from kload import loadk
from collections import Counter
d, qmax = int(sys.argv[1]), int(sys.argv[2])
pari = cypari2.Pari(); pari.allocatemem(10**9)
E = pari.ellinit(CURVES[d]); a4, a6 = -27 * int(E[9]), -54 * int(E[10])
Lpol = pari(f"t^3 + ({a4})*t + ({a6})")
L = pari.bnfinit(Lpol, 1)
xi, P = kummer_class(pari, d, Lpol)
def mul(u, v): return pari.lift(pari.Mod(u * v, Lpol))
def lsq(u, v): return loc_sq(pari, L, u, v)
def cls_eq(u, w):  # same class mod squares at place v-level done via global test
    return len(pari.nffactor(L, pari("y") ** 2 - mul(u, w))[0]) == 2
print("xi trivial at 2:", lsq(xi, 2), " at d:", lsq(xi, d), " at inf:", lsq(xi, 0))
ks = loadk(d, qmax); qs = sorted(ks)
out = {}
for q in qs:
    Pq = [pr for p in (2, d, q) for pr in pari.idealprimedec(L, p)]
    gens = [pari.lift(pari.nfbasistoalg(L, u)) for u in pari.bnfsunit(L, Pq)[0]]
    gens += [pari.lift(pari.nfbasistoalg(L, u)) for u in L.bnf_get_fu()] + [pari.lift(L.bnf_get_tu()[1])]
    sel = []
    for r in range(1, len(gens) + 1):
        for sub in itertools.combinations(gens, r):
            u = pari(1)
            for x in sub: u = mul(u, x)
            if int(pari.issquare(pari.norm(pari.Mod(u, Lpol)))): sel.append(u)
    # conditions: at inf trivial; at 2: u in {1, xi} mod squares locally; at d: same
    def okv(u, v):
        return lsq(u, v) or lsq(mul(u, xi), v)
    cand = [u for u in sel if lsq(u, 0) and okv(u, 2) and okv(u, d)]
    # xi itself and classes: remove xi
    others = [u for u in cand if not cls_eq(u, xi)]
    # ramified at q-line condition left unchecked: record count
    rec = []
    for u in others:
        e2 = int(not lsq(u, 2)); ed = int(not lsq(u, d))
        rec.append((e2, ed))
    out[q] = (len(cand), rec)
json.dump({str(q): v for q, v in out.items()}, open(f"eta_{d}.json", "w"))
print(Counter((v[0], tuple(sorted(v[1]))) for v in out.values()))
