import sys, time
sys.path.insert(0, "/home/sprite/w29/laws")
import inert_kappa as IK
import inert_261 as J
import inert_262 as Q
d = int(sys.argv[1]); qhi = int(sys.argv[2])
t0 = time.time()
c = IK.init(d)
print("init", time.time() - t0, flush=True)
pari = c["pari"]
qs = [q for q in inert_primes(pari, d, qhi)] if False else None
from inert_257 import inert_primes
qs = [q for q in inert_primes(pari, d, qhi) if J.in_2e(pari, d, c["PE"], q)]
print(len(qs), "q with P_E in 2E", flush=True)
E = c["en"].E
er = pari.ellrankinit(E)
bad = 0
ts = []
for q in qs:
    t1 = time.time()
    r = IK.kappa_q(c, q)
    t_f = r["secs"]
    m = Q.fund(q)
    F = pari.ellinit(pari.elltwist(E, -m))
    try:
        rk = pari.ellrank([er, F])
    except Exception:
        rk = pari.ellrank(F)
    t_e = time.time() - t1 - t_f
    kap = int(int(rk[2]) == 2)
    ok = kap == r["kappa"]
    bad += not ok
    ts.append((t_f, t_e))
    print(q, q % 8, r["kappa"], kap, "OK" if ok else "BAD", r["l2"], r["li"], r["sp"], r["tq"], "%.2f %.2f" % (t_f, t_e), flush=True)
print("bad", bad, "mean formula %.2f ellrank %.2f" % (sum(a for a, b in ts)/len(ts), sum(b for a, b in ts)/len(ts)))
