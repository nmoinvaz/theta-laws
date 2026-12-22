"""criterion: v_q = omega 1_cone is fixed by rho(S) iff (2 det G / q) = 1, for odd primes q up to 23, 3 isotropic lines per form"""
import itertools, random, sys
import numpy as np
sys.path.insert(0, "/home/sprite/w12/laws")
from inert_190_level import fixed_by_S, table
from inert_weighted import legendre
random.seed(7)
bad = 0
for q in (3, 5, 7, 11, 13, 17, 19, 23):
    cnt = {1: [0, 0], -1: [0, 0]}
    n = 0
    while n < 10:
        G = [[0]*3 for _ in range(3)]
        for i in range(3):
            G[i][i] = 2*random.randint(1, 30)
            for j in range(i):
                G[i][j] = G[j][i] = random.randint(-9, 9)
        dt = int(round(np.linalg.det(np.array(G))))
        if dt % q == 0: continue
        n += 1
        Ga = np.array(G)
        lines = [v for v in itertools.product(range(q), repeat=3) if any(v) and next(x for x in v if x) == 1
                 and (np.array(v) @ Ga @ np.array(v) // 2) % q == 0]
        for v in random.sample(lines, 3):
            P, w = table(G, v, q)
            cnt[legendre(2 * dt, q)][0 if fixed_by_S(G, P, w, q) else 1] += 1
    print(q, q % 4, "(2det/q)=+1: [fixed, not fixed] =", cnt[1], "  (2det/q)=-1:", cnt[-1], flush=True)
