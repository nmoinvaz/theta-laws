import sys, time, json, math, pickle
sys.path.insert(0, '/home/sprite/w6/laws')
import numpy as np, cypari2
from fractions import Fraction
from inert_weighted import CURVES, GENUS, HECKE, hecke, on_class
d = int(sys.argv[1]); top = int(sys.argv[2]); L = int(sys.argv[3])
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
rows = pickle.load(open(f'/home/sprite/w6/work/counts_{d}.pkl', 'rb'))
E = pari.ellinit(CURVES[d])
vecs = [r[3] for r in rows]; nc = len(vecs)
eqs = []
for p in HECKE:
    ap = int(pari.ellap(E, p))
    H = [hecke(S, p, top) for S in vecs]
    eqs += [[H[j][n] - ap*int(vecs[j][n]) for j in range(nc)] for n in range(1, top+1)]
K = pari.matker(pari.matrix(len(eqs), nc, [x for r in eqs for x in r]))
print('kernel dim', len(K), flush=True)
Kd = [[int(pari.numerator(K[j, i]*pari.denominator(pari.Vec(K[i])))) for j in range(nc)] for i in range(len(K))]
A = [[int(vecs[j][n]) for j in range(nc)] for n in range(top+1)]
out = {}
for cls in (1, -1):
    off = [n for n in range(1, top+1) if not on_class(n, d, cls)]
    Z = pari.matker(pari.matrix(len(off), len(Kd), [sum(A[n][j]*Kd[i][j] for j in range(nc)) for n in off for i in range(len(Kd))]))
    assert len(Z) == 1
    z = [Z[0][i]*pari.denominator(Z[0]) for i in range(len(Kd))]
    coef = [sum(int(z[i])*Kd[i][j] for i in range(len(Kd))) for j in range(nc)]
    acc = np.zeros(len(vecs[0]), dtype=object)
    for j in range(nc):
        if coef[j]: acc = acc + coef[j]*vecs[j].astype(object)
    g = [int(x) for x in acc]
    c = math.gcd(*g[:top+1])
    sign = 1 if next(x for x in g if x) > 0 else -1
    coef = [Fraction(sign*cf, c) for cf in coef]
    g = [sign*x//c for x in g]
    print(cls, 'support', sum(1 for x in coef if x), 'g[1..40]', [(m, g[m]) for m in range(1, 80) if g[m]][:10], flush=True)
    out[cls] = (coef, g)
pickle.dump(out, open(f'/home/sprite/w6/work/gcomb_{d}.pkl', 'wb'))
