import sys, time, pickle
sys.path.insert(0, '/home/sprite/w6/laws')
import numpy as np, cypari2
from inert_190_proof import COMBOS, fixed_g
from inert_weighted import CURVES, hecke
d, q = 43, 7
pari = cypari2.Pari(); pari.allocatemem(10**9)
E = pari.ellinit(CURVES[d])
for p in (7, 3, 5):
    lim = 3000
    ap = int(pari.ellap(E, p))
    for cls in (1, -1):
        g, _, _ = fixed_g(d, q, COMBOS[d][cls], p*p*lim)
        h = hecke(g, p, lim)
        ok = sum(h[n] == ap*int(g[n]) for n in range(lim+1))
        nz = sum(int(g[n]) != 0 for n in range(lim+1))
        print(f"p={p} a_p={ap} class {cls}: T(p^2)-formula g = a_p g at {ok}/{lim+1}, g nonzero at {nz}", flush=True)
