import itertools, sys
import numpy as np
sys.path.insert(0, "../laws")
from inert_weighted import legendre
def run(G, v, q=7, flip=None, mode="omega"):
    G = np.array(G); v = np.array(v)
    pts = [np.array(x) for x in itertools.product(range(q), repeat=3)]
    k = next(i for i in range(3) if v[i] % q)
    def Q(x): return int(x @ G @ x // 2) % q
    def om(x):
        ip = int(x @ G @ v) % q
        if ip: return legendre(ip, q)
        return legendre(int(x[k]) * pow(int(v[k]), -1, q), q)
    vec = []
    for x in pts:
        if Q(x) != 0: vec.append(0)
        elif mode == "omega": vec.append(om(x))
        elif mode == "cone": vec.append(1)
    vec = np.array(vec)
    if flip is not None: vec[flip] = -vec[flip]
    n = len(pts)
    P = np.array(pts)
    Bm = (P @ G @ P.T) % q
    Qv = np.array([Q(x) for x in pts])
    # conj(Gsum) = sum zeta^{-Q}: poly vector mod x^q-1
    cg = np.zeros(q, dtype=np.int64)
    for t in Qv: cg[(-t) % q] += 1
    ok = True
    for g in range(n):
        W = np.zeros(q, dtype=np.int64)
        for dlt in range(n):
            if vec[dlt]: W[(-Bm[g, dlt]) % q] += vec[dlt]
        prod = np.zeros(q, dtype=np.int64)
        for i in range(q):
            for j in range(q):
                prod[(i + j) % q] += cg[i] * W[j]
        target = np.zeros(q, dtype=np.int64); target[0] = q**3 * vec[g]
        diff = prod - target
        if not (diff == diff[0]).all(): ok = False; break
    return ok, int((vec != 0).sum())
G=[[8,0,-4],[0,66,-22],[-4,-22,90]]
print(run(G,(1,3,0)))
print(run(G,(1,3,0),mode="cone"))
print(run(G,(1,3,0),flip=5))
