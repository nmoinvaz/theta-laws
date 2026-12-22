import itertools, random, sys
import numpy as np
sys.path.insert(0, "/home/sprite/w12/laws")
from inert_190_level import fixed_by_S, table
from inert_weighted import legendre
random.seed(5)
q = int(sys.argv[1])
rows = []
n = 0
while n < 8:
    G = [[0]*3 for _ in range(3)]
    for i in range(3):
        G[i][i] = 2*random.randint(1, 30)
        for j in range(i):
            G[i][j] = G[j][i] = random.randint(-9, 9)
    dt = int(round(np.linalg.det(np.array(G))))
    if dt % q == 0: continue
    n += 1
    Ga = np.array(G)
    res = []
    for v in itertools.product(range(q), repeat=3):
        if not any(v) or next(x for x in v if x) != 1: continue
        vv = np.array(v)
        if (vv @ Ga @ vv // 2) % q: continue
        P, w = table(G, v, q)
        res.append(int(fixed_by_S(G, P, w, q)))
    print("q", q, "det", dt, "legendre(det,q)", legendre(dt, q), "legendre(-det/2.. ,q)", legendre(-dt//2 if dt%2==0 else dt, q), "fixed per line", res)
