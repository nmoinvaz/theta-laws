"""g± at d from the genus: kernel of T(9)-a3, T(25)-a5 on all class counts, then a sparse integer solution."""
import sys, time, json, math, resource, pickle
sys.path.insert(0, '/home/sprite/w6/laws')
import numpy as np, cypari2
from fractions import Fraction
from inert_weighted import (CURVES, GENUS, HECKE, counts, points, isotropic, unit_form, hecke, on_class, legendre, gram)
d = int(sys.argv[1]); q = GENUS[d]['q']
top = int(sys.argv[2]) if len(sys.argv) > 2 else 200
L = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
cl = json.load(open(f'/home/sprite/w6/work/genus_{d}.json'))
E = pari.ellinit(CURVES[d])
t = time.time()
rows = []
for G in cl:
    mu, v = unit_form(G, d), isotropic(G, q)
    P2 = 25
    S = counts(points(pari, G, q*max(P2*top, L)), G, d, mu, q, v, max(P2*top, L))
    if S.any():
        rows.append((G, tuple(mu), tuple(int(x) for x in v), S))
print(len(cl), len(rows), 'counts in', time.time()-t, flush=True)
pickle.dump(rows, open(f'/home/sprite/w6/work/counts_{d}.pkl', 'wb'))
