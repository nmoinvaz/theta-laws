import sys, itertools
sys.path.insert(0, "/home/sprite/w22/laws")
import cypari2
import inert_261 as J
from inert_256_fit import f2_space, combine, same_class
pari = J.new_pari()
def test(pol, S):
    L = pari.bnfinit(pari(pol), 1)
    Lnf = pari.nfinit(pari(pol))
    cyc = [int(c) for c in L.bnf_get_cyc()]
    basis = f2_space(pari, L, S)
    k = len(basis)
    els = []
    for c in itertools.product((0,1), repeat=k):
        if any(c): els.append(combine(pari, L, basis, c))
    bad = []
    for xi in els:
        rnf = pari.rnfequation(L, pari("x")**2 - xi, 1)
        F = pari.bnfinit(rnf[0], 1)
        R = pari.rnfinit(L, pari("x")**2 - xi)
        fb = f2_space(pari, F, S)
        norms = []
        for c in itertools.product((0,1), repeat=len(fb)):
            b = combine(pari, F, fb, c)
            norms.append(pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, b))))
        for xi2 in els:
            if int(pari.nfhilbert(L, xi, xi2)) != 1: continue
            if not any(same_class(pari, Lnf, n, xi2) for n in norms):
                bad.append((xi, xi2))
    print(pol, "cyc", cyc, "L(S,2) rank", k, "pairs with all symbols 1 and no alpha:", len(bad), bad[:2], flush=True)
for pol in ["t^2+5", "t^2+21", "t^2+14", "t^2+26"]:
    test(pol, [2])
