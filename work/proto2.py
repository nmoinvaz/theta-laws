import sys, collections
sys.path.insert(0, "/home/sprite/w40/laws")
import inert_kappa as KK
import inert_kappa_field as KF
import inert_262 as Q
import inert_261 as J

d = int(sys.argv[1]); qhi = int(sys.argv[2])
c = KF.winit(d)
pari, F, en, Lb = c["pari"], c["F"], c["en"], c["Lb"]
S0 = [pr for p in (2, d) for pr in pari.idealprimedec(Lb, p)]
su = pari.bnfsunit(Lb, S0)
print("sunit shapes", len(su[0]), len(su[4][1]) if len(su) > 4 else None, su[4])
def canon(x):
    v = pari.bnfissunit(Lb, x, su)
    return [int(t) % 2 for t in v], v
xiEc = canon(c["xiE"])
print("xiE canon", xiEc[0], xiEc[1])
fb = list(c["fb"])
R = None
cnt = collections.Counter()
for q in KK.qlist(d, 1, qhi)[:60]:
    if not KK.eligible(c, q): continue
    r = KK.kappa_q(c, q, 1, keep=True)
    R = r["fld"]["R"]
    xp = r["tab"][r["x"]][0]
    order = KF.prime_order(r)
    g = KF.normalized(c, KF.generator(c, order[3]))
    nrm = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, g)))
    ratio = pari.lift(pari.Mod(nrm * xp, en.Lpol))
    try:
        cz = canon(ratio)
    except Exception as e:
        cz = ("ERR", str(e)[:60])
    cnt[(q%8, str(cz[0]))] += 1
    if len(cnt) < 3: print(q, cz)
for k, v in sorted(cnt.items()): print(k, v)
