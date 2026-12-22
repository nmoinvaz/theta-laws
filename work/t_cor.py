"""Corollary: v_2( sqrt(d m) L(E^(-m),1) / Omega ) at twists with I+s=0, by PARI L-values only.
usage: python t_cor.py d parity(0|1) count start step_id"""
import sys, time, math
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
pari.default("realprecision", 28)
d = int(sys.argv[1]); par = int(sys.argv[2]); N = int(sys.argv[3]); mmax = int(sys.argv[4])
CUR = {43: [0,0,1,-860,9707], 163: [0,0,1,-2174420,1234136692]}
PD = {43: "x^12 - 4*x^11 + 4*x^10 + 4*x^9 + 4*x^8 - 98*x^7 + 320*x^6 - 570*x^5 + 662*x^4 - 452*x^3 + 270*x^2 - 368*x + 262",
      163: "x^12 - 20*x^10 + 196*x^8 - 2224*x^6 - 3312*x^4 - 688*x^2 + 400"}
P = pari(PD[d])
E = pari.ellinit(CUR[d]); Om = E.omega()[0]
a4 = -27*int(E[9]); a6 = -54*int(E[10])
def inI_s(m):
    """True if m in the cell (I+s=0) per definition"""
    n = m if m % 2 else m // 4
    for p in pari.factor(n)[0]:
        p = int(p)
        if p == 2: return False
        if int(pari.kronecker(-d, p)) != 1: return False
        if int(pari.ellap(E, p)) % 2 == 0: return False
    return True
def fund(m):
    return int(pari.isfundamental(-m))
def count(m):
    n = m if m % 2 else m // 4
    k = 0
    for p in pari.factor(n)[0]:
        degs = sorted(int(pari.poldegree(f)) for f in pari.factormod(P, int(p))[0])
        k += degs == [6, 6]
    return k
done = 0; m = 3; out = []
import random
t0 = time.time()
cand = []
for m in range(3, mmax):
    if m % 8 == 0 or d % m == 0 or m % d == 0: continue
    if not fund(m): continue
    if not inI_s(m): continue
    if count(m) % 2 != par: continue
    cand.append(m)
random.Random(7).shuffle(cand)
for m in cand[:N]:
    Et = pari.ellinit([0,0,0,a4*m*m, -a6*m**3])
    L = pari.lfun(pari.lfuncreate(Et), 1)
    R = pari.sqrt(d*m) * L / Om
    # R should be a small integer
    Ri = pari.round(R)
    err = abs(R - Ri)
    v = int(pari.valuation(Ri, 2)) if Ri != 0 and err < 1e-8 else None
    out.append((m, str(Ri), float(err), v)); print("  R=", R)
    print(m, "count%2", par, "R=", Ri, "err", float(err), "v2", v, f"{time.time()-t0:.0f}s", flush=True)
