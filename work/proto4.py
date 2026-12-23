import sys, collections
sys.path.insert(0, "/home/sprite/w40/laws")
import inert_kappa as KK
import inert_kappa_field as KF
import inert_262 as Q
from inert_256_fit import same_class

d = int(sys.argv[1]); qhi = int(sys.argv[2])
c = KF.winit(d)
pari, F, en, Lb = c["pari"], c["F"], c["en"], c["Lb"]
lb = list(c["lb"])
prs = [pr for p in (2, d) for pr in pari.idealprimedec(Lb, p)]
aset = lb + [pari(f"t + {k}") for k in range(-4, 5)]
def lsig(x):
    t = [int(pari.nfeltsign(Lb, x)[0] < 0)]
    for a in aset:
        for pr in prs:
            t.append(int(pari.nfhilbert(Lb, x, a, pr) == -1))
    return tuple(t)
elts = {}
for m in range(1 << len(lb)):
    e = pari(1)
    for i in range(len(lb)):
        if m >> i & 1:
            e = pari.lift(pari.Mod(e * lb[i], en.Lpol))
    elts[m] = e
sig = {lsig(e): m for m, e in elts.items()}
assert len(sig) == 32
def lclass(x):
    m = sig[lsig(x)]
    assert same_class(pari, en.Lnf, x, elts[m])
    return m
R = None
fb = list(c["fb"])
# norms of units
units = c["units"]
def norm(g):
    return pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, g)))
cnt = collections.Counter()
Nu = None
rawc = collections.Counter(); normc = collections.Counter()
for q in KK.qlist(d, 1, qhi):
    if not KK.eligible(c, q): continue
    r = KK.kappa_q(c, q, 1, keep=True)
    R = r["fld"]["R"]
    if Nu is None:
        Nu = [lclass(norm(u)) for u in units]
        print("norms of units (masks)", Nu, " xiE", lclass(c["xiE"]))
        Nb = [lclass(norm(b)) for b in fb]
        print("norms of fb", Nb)
        def rank(vs):
            basis = []
            for v in vs:
                for b in basis: v = min(v, v ^ b)
                if v: basis.append(v)
            return len(basis)
        print("rank N(units)", rank(Nu), "rank N(F(S0,2))", rank(Nb))
    xp = r["tab"][r["x"]][0]
    order = KF.prime_order(r)
    for i in (2, 3):
        gr = KF.generator(c, order[i]); gn = KF.normalized(c, gr)
        zr = lclass(pari.lift(pari.Mod(norm(gr) * xp, en.Lpol)))
        zn = lclass(pari.lift(pari.Mod(norm(gn) * xp, en.Lpol)))
        rawc[(i, zr)] += 1; normc[(i, zn)] += 1
print("raw ζ:", sorted(rawc.items())); print("normalized ζ:", sorted(normc.items()))
