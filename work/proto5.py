import sys
sys.path.insert(0, "/home/sprite/w40/laws")
import inert_kappa as KK
import inert_kappa_field as KF
d = int(sys.argv[1])
c = KF.winit(d)
pari, F, en, Lb = c["pari"], c["F"], c["en"], c["Lb"]
lb = list(c["lb"]); fb = list(c["fb"])
prs = [pr for p in (2, d) for pr in pari.idealprimedec(Lb, p)]
elts = {}
for m in range(1 << len(lb)):
    e = pari(1)
    for i in range(len(lb)):
        if m >> i & 1:
            e = pari.lift(pari.Mod(e * lb[i], en.Lpol))
    elts[m] = e
xiE = c["xiE"]
def loc_sq(x, pr):
    return int(pari.nfislocalpower(Lb, pr, x, 2)) == 1
def loc_in_xiE(z):
    for pr in prs:
        if not (loc_sq(z, pr) or loc_sq(pari.lift(pari.Mod(z * xiE, en.Lpol)), pr)):
            return False
    return True
good = [m for m, e in elts.items() if loc_in_xiE(e)]
print("d", d, "ζ with local class in <ξ_E> at every prime over 2, d:", len(good), "(positive at ∞:", sum(int(pari.nfeltsign(Lb, elts[m])[0]) > 0 for m in good), ")")
print("xiE trivial at primes over 2,d:", [loc_sq(xiE, pr) for pr in prs])
# image of norm, via brute force over F(S0,2)
R = None
import itertools
q = [q for q in KK.qlist(d, 1, 3000) if KK.eligible(c, q)][0]
r = KK.kappa_q(c, q, 1, keep=True); R = r["fld"]["R"]
from inert_256_fit import same_class
def norm(g): return pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, g)))
def cls(x):
    for m, e in elts.items():
        if same_class(pari, en.Lnf, x, e): return m
Nb = [cls(norm(b)) for b in fb]
span = {0}
for v in Nb: span |= {s ^ v for s in span}
print("N F(S0,2) has", len(span), "elements; ∩ good:", sorted(span & set(good)), "xiE class", cls(xiE))
