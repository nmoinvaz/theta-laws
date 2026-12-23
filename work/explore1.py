import sys, itertools, collections
sys.path.insert(0, "/home/sprite/w40/laws")
import inert_kappa as KK
import inert_kappa_field as KF
from inert_256_fit import same_class

d = int(sys.argv[1]); qhi = int(sys.argv[2])
c = KF.winit(d)
pari, F, en = c["pari"], c["F"], c["en"]
lb = list(c["lb"])  # basis of L(S_0,2)
print("d", d, "L(S0,2) basis", len(lb), "F(S0,2) basis", len(c["fb"]))
elts = {}
for m in range(1 << len(lb)):
    e = pari(1)
    for i in range(len(lb)):
        if m >> i & 1:
            e = pari.lift(pari.Mod(e * lb[i], en.Lpol))
    elts[m] = e
def cls(x):
    for m, e in elts.items():
        if same_class(pari, en.Lnf, x, e):
            return m
    return None
cnt = collections.Counter(); cnt2 = collections.Counter()
xiEcls = cls(c["xiE"]); print("xiE class", xiEcls)
n = 0
for q in KK.qlist(d, 1, qhi):
    if not KK.eligible(c, q): continue
    r = KK.kappa_q(c, q, 1, keep=True)
    xp = r["tab"][r["x"]][0]
    order = KF.prime_order(r)
    xpc = cls(xp)
    res = []
    for i in range(4):
        g = KF.normalized(c, KF.generator(c, order[i]))
        nrm = pari.lift(pari.rnfeltnorm(r["fld"]["R"], pari.rnfeltabstorel(r["fld"]["R"], g)))
        # ratio class
        ratio = pari.lift(pari.Mod(nrm * xp, en.Lpol))
        res.append(cls(ratio))
    n += 1
    cnt[(q % 8, tuple(res))] += 1
    if n % 200 == 0: print(n, flush=True)
print("n", n)
for k, v in sorted(cnt.items()): print(k, v)
