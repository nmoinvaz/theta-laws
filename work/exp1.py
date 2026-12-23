import sys, time, itertools
sys.path.insert(0, "/home/sprite/w22/laws")
import inert_262 as I
import inert_261 as J
from inert_257 import inert_primes

d = int(sys.argv[1]); T = tuple(int(x) for x in sys.argv[2:])
en = I.engine(d, 60)
pari = en.pari
pari.allocatemem(10**9)
k = len(T); s = I.sgn(k)
G = en.sel(T, s)
print("r =", len(G), "dim classes")
# all nonzero classes
def span(G):
    out = []
    for c in range(1, 1 << len(G)):
        m = 0
        for i, g in enumerate(G):
            if c >> i & 1: m ^= g
        out.append(m)
    return out
cls = span(G)
L = en.L; Lpol = en.Lpol
S = [2, d] + list(T)
places = [(p, pr) for p in S for pr in pari.idealprimedec(L, p)]
print("places", [(p, int(pr[2]), int(pr[3])) for p, pr in places])
cache = {}
t0 = time.time()
for e in cls:
    xi = en.element(e, T)
    fld = I.field(en, T, {e: (xi,)}, e, cache)
    F = fld["F"]
    su = pari.bnfsunit(F, [pr for p in S for pr in pari.idealprimedec(F, p)])
    clS = [int(c) for c in su[4][1]]
    for e2 in cls:
        if e2 == e or e2 == 0: continue
        xi2 = en.element(e2, T)
        sym = []
        for p, pr in places:
            sym.append(int(pari.nfhilbert(L, xi, xi2, pr)))
        real = all(not (pari.real(pari.subst(xi, "t", r)) < 0 and pari.real(pari.subst(xi2, "t", r)) < 0) for r in pari.polroots(Lpol) if abs(pari.imag(r)) < 1e-20)
        glob = int(pari.nfhilbert(L, xi, xi2))
        sol = I.norm_solutions(en, T, fld, I.coords(en, T, xi2))
        print(e, e2, "sym", sym, "real ok", real, "glob", glob, "alpha", sol is not None, "ClS cyc", clS, "t", round(time.time()-t0,1), flush=True)
