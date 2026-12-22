"""rho(S) v_l = v_l for MRVT's weights omega_l (Def. 3.1) on the two norm forms of their Example 4.1.1 (p = 11)"""
import itertools, sys
import numpy as np
sys.path.insert(0, "/home/sprite/w12/laws")
from inert_190_level import fixed_by_S, table
from inert_weighted import legendre
N1 = [[8, 0, 4], [0, 22, 0], [4, 0, 24]]
N2 = [[32, 16, 28], [16, 30, 14], [28, 14, 30]]
for name, G in (("N1", N1), ("N2", N2)):
    dt = int(round(np.linalg.det(np.array(G))))
    print(name, "det", dt)
    for q in (3, 5, 7, 13, 17, 19, 23):
        Ga = np.array(G)
        lines = [v for v in itertools.product(range(q), repeat=3) if any(v) and next(x for x in v if x) == 1
                 and (np.array(v) @ Ga @ np.array(v) // 2) % q == 0]
        fx = ctl = 0
        for v in lines:
            P, w = table(G, v, q)
            fx += fixed_by_S(G, P, w, q)
            P, w = table(G, v, q, "omega", 0)
            ctl += fixed_by_S(G, P, w, q)
        print(f"  l = {q}: (2 det/l) = {legendre(2 * dt, q):+d}, isotropic lines {len(lines)}, omega fixed {fx}, sign-changed control fixed {ctl}", flush=True)
