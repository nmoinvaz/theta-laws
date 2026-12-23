import sys, random
sys.path.insert(0, "/home/sprite/w46/laws")
import inert_kappa as KK
import inert_kappa_field as KF
d = int(sys.argv[1]); qmax = int(sys.argv[2])
c = KF.nwinit(d)
pari, F, Lb, R, en = c["pari"], c["F"], c["Lb"], c["R"], c["en"]
print("d", d, "F deg", pari.poldegree(F.nf_get_pol()), "triv2", None)
lprs = c["lprs"]
print("primes of L over 2,d:", [(int(p[0]), int(p[2]), int(p[3])) for p in lprs])
xiE = c["xiE"]
def tr(g):
    return pari.lift(pari.rnfelttrace(R, pari.rnfeltabstorel(R, g)))
def nm(g):
    return pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, g)))
def phi(g, pr):
    x = tr(g); n = nm(g)
    return int(pari.nfhilbert(Lb, x, -xiE * n, pr))
qs = KK.qlist(d, 1, qmax)
cnt = 0; bad = 0
for q in qs:
    if not KK.eligible(c, q): continue
    r = KK.kappa_q(c, q, 1, keep=True)
    order = KF.prime_order(r)
    g = KF.totpos(c, KF.generator(c, order[3]))
    N2 = KF.nonsq(pari, F, order[2], g, 2)
    # real place of L: sum over real places of L
    tot = 0
    parts = {}
    for pr in lprs:
        v = phi(g, pr)
        parts[(int(pr[0]), int(pr[2]), int(pr[3]))] = v
        tot += (v == -1)
    # real place
    x = tr(g); n = nm(g)
    sr = int(pari.nfhilbert(Lb, x, -xiE * n, 1)) if False else None
    s = pari.nfeltsign(Lb, x)[0] < 0 and pari.nfeltsign(Lb, -xiE*n)[0] < 0
    tot += int(s)
    cnt += 1
    ok = (tot % 2) == N2
    bad += (not ok)
    if cnt <= 3 or not ok:
        print(q, "N3@2", N2, "sum", tot % 2, parts, "real", int(s))
    if cnt >= 60: break
print("checked", cnt, "bad", bad)
