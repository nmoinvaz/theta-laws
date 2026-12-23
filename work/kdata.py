"""kappa(q) = [s(q*) = 2] at inert q <= QMAX with P_E in 2E(F_q); ellrank at n = 1; appends to kdata_d.jsonl.
usage: kdata.py d qmax"""
import sys, json, time, os
import cypari2
sys.path.insert(0, "/home/sprite/w20/laws")
from inert_weighted import CURVES
d, qmax = int(sys.argv[1]), int(sys.argv[2])
path = f"/home/sprite/w20/work/kdata_{d}.jsonl"
done = {}
if os.path.exists(path):
    for line in open(path):
        r = json.loads(line); done[r["q"]] = r
pari = cypari2.Pari(); pari.allocatemem(1500 * 10**6)
E = pari.ellinit(CURVES[d]); er = pari.ellrankinit(E)
P = pari.ellrank(E)[3][0]
f = open(path, "a")
t0 = time.time()
for q in pari(f"primes([3,{qmax}])"):
    q = int(q)
    if q in done or q == d or int(pari.kronecker(-d, q)) != -1: continue
    if int(pari.denominator(P[0])) % q != 0:
        Eq = pari.ellinit(CURVES[d], q)
        if len(pari.ellmul(Eq, pari([pari.Mod(P[0], q), pari.Mod(P[1], q)]), (q + 1) // 2)) != 1: continue
    m = q if q % 4 == 3 else 4 * q
    T = pari.ellinit(pari.elltwist(E, -m))
    fb = 0
    try:
        r = pari.ellrank([er, T])
    except cypari2.PariError as e:
        if "bug in ellrank" in str(e) or "stack overflows" in str(e):
            fb = 1 if "bug" in str(e) else 2; r = pari.ellrank(T)
        else: raise
    f.write(json.dumps(dict(q=q, r=[int(x) for x in r[:3]], fb=fb)) + "\n"); f.flush()
