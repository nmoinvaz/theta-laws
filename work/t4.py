import sys, time, random
sys.path.insert(0, "/home/sprite/w29/laws")
import inert_kappa as IK
import inert_261 as J
import inert_262 as Q
from inert_257 import inert_primes
d = int(sys.argv[1]); lo = int(sys.argv[2]); hi = int(sys.argv[3]); n = int(sys.argv[4])
c = IK.init(d)
pari = c["pari"]
qs = [q for q in inert_primes(pari, d, hi) if q >= lo and J.in_2e(pari, d, c["PE"], q)]
random.Random(1).shuffle(qs)
E = c["en"].E
er = pari.ellrankinit(E)
tf = te = 0
bad = 0
for q in qs[:n]:
    r = IK.kappa_q(c, q)
    t1 = time.time()
    F = pari.ellinit(pari.elltwist(E, -Q.fund(q)))
    try:
        rk = pari.ellrank([er, F])
    except Exception:
        rk = pari.ellrank(F)
    t_e = time.time() - t1
    ok = int(int(rk[2]) == 2) == r["kappa"]
    bad += not ok
    tf += r["secs"]; te += t_e
    print(q, q % 8, r["kappa"], "OK" if ok else "BAD", "%.2f %.2f" % (r["secs"], t_e), flush=True)
print("bad", bad, "formula %.3f ellrank %.3f" % (tf / n, te / n))
