"""rho(S) v_q = v_q for the weight functions of Mao-Rodriguez Villegas-Tornaria (Def. 3.1): all odd primes q, random even
ternary forms with q not dividing det, every isotropic line"""
import itertools
import random
import sys

import numpy as np

sys.path.insert(0, "/home/sprite/w12/laws")
from inert_190_level import fixed_by_S, table  # noqa: E402


def det3(G):
    a = np.array(G, dtype=np.int64)
    return int(round(np.linalg.det(a)))


random.seed(12)
primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
print("q  mod4  forms  isotropic lines  fixed  cone fixed  sign-flip fixed")
for q in primes:
    nf = nl = nfix = ncone = nflip = 0
    while nf < 6:
        G = [[0] * 3 for _ in range(3)]
        for i in range(3):
            G[i][i] = 2 * random.randint(1, 30)
            for j in range(i):
                G[i][j] = G[j][i] = random.randint(-9, 9)
        if det3(G) % q == 0:
            continue
        nf += 1
        Ga = np.array(G, dtype=np.int64)
        pts = []
        for v in itertools.product(range(q), repeat=3):
            if not any(v):
                continue
            first = next(x for x in v if x)
            if first != 1:
                continue
            vv = np.array(v)
            if (vv @ Ga @ vv // 2) % q == 0:
                pts.append(v)
        for v in pts:
            nl += 1
            P, w = table(G, v, q)
            nfix += fixed_by_S(G, P, w, q)
            P, w = table(G, v, q, "cone")
            ncone += fixed_by_S(G, P, w, q)
            P, w = table(G, v, q, "omega", 0)
            nflip += fixed_by_S(G, P, w, q)
    print(f"{q:2d}  {q % 4}   {nf}  {nl}  {nfix}  {ncone}  {nflip}", flush=True)
