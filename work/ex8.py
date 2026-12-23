import sys, json, random
import numpy as np
sys.path.insert(0, "/home/sprite/w44/laws")
import inert_kappa_field as KF
import inert_256_fit as FIT
d = int(sys.argv[1])
c = KF.nwinit(d)
pari, Lb = c["pari"], c["Lb"]
rows = json.load(open(f"dumps/n_{d}_a.json"))[:600]
nu = np.array([r["nu"] for r in rows])
cols = {}
for m, e in c["lelts"].items():
    cols[m] = []
for r in rows:
    q = r["q"]
    q2 = [p for p in pari.idealprimedec(Lb, q) if int(p[3]) == 2][0]
    for m, e in c["lelts"].items():
        cols[m].append(int(pari.nfislocalpower(Lb, q2, e, 2) == 0))
good = [m for m in cols if (np.array(cols[m]) == nu).all()]
print("beta classes with nu = [beta nonsquare at q_2]:", good)
_, a4, a6, Lpol = FIT.setup(pari, d)
rng = random.Random(5)
w2 = [p for p in c["lprs"] if int(p[0]) == 2][0]
dp = [p for p in c["lprs"] if int(p[0]) == d]
for v, prs in ((2, [w2]), (d, dp)):
    for D in ((1, 3, 5, 7) if v == 2 else (1, 4)):
        gens = FIT.local_image(pari, Lb, a4, a6, D, v, rng)
        print("v", v, "D", D, "n gens", len(gens), "signature of gens at the primes over v:",
              [[int(pari.nfislocalpower(Lb, p, g, 2)) for p in prs] for g in gens],
              "val parity", [[int(pari.nfeltval(Lb, g, p)) % 2 for p in prs] for g in gens])
        for m in good:
            e = c["lelts"][m]
            print("   beta", m, "symbols with gens at v-primes:", [[int(pari.nfhilbert(Lb, g, e, p)) for p in prs] for g in gens], "beta locsq at v-primes", [int(pari.nfislocalpower(Lb, p, e, 2)) for p in prs])
