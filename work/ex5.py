import sys, time
sys.path.insert(0, "/home/sprite/w46/laws")
import inert_kappa_field as KF
d = int(sys.argv[1])
c = KF.nwinit(d)
pari, F = c["pari"], c["F"]
for k in (1, 2, 3, 4):
    m = pari.idealmul(F, 2 ** k, d) if False else pari.idealhnf(F, 2 ** k * d)
    bid = pari.idealstar(F, m, 1)
    print(k, "cyc", bid.bid_get_cyc() if hasattr(bid, "bid_get_cyc") else bid[1][1])
    g = KF.totpos(c, pari("x^2 + 3*x + 5"))
    t0 = time.time()
    for _ in range(20): lg = pari.ideallog(F, g, bid)
    print(lg, (time.time() - t0) / 20)
