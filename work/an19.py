import sys, json, itertools
import numpy as np
sys.path.insert(0, "/home/sprite/w44/laws")
from inert_kappa_field import f2_solve
rows = json.load(open(sys.argv[1]))
N = len(rows)
b = np.array([int(r["g"]["z0"] != 0) for r in rows])
H = np.array([r["h"] for r in rows])
qm = np.array([r["q"] % 8 for r in rows])
x2 = np.array([r["x2"] for r in rows])
print(N, "b share", b.mean(), "x2 share", x2.mean(), "h cols", H.shape)
for v in (1, 3, 5, 7):
    print("q mod 8 =", v, "n", (qm == v).sum(), "b", b[qm == v].mean(), "x2", x2[qm == v].mean())
Q8 = [(qm == v).astype(np.int64) for v in (1, 3, 5, 7)]
def solve(cols, y):
    A = np.stack(cols, 1).astype(np.uint8)
    s = f2_solve(A[:3000], y[:3000].astype(np.uint8)) if len(A) > 3000 else f2_solve(A, y.astype(np.uint8))
    if s is None: return None
    return s if ((A @ s) % 2 == y).all() else None
one = np.ones(N, dtype=np.int64)
print("b ~ h + q8:", solve([H[:, j] for j in range(H.shape[1])] + Q8, b) is not None)
print("b ~ h + q8 + x2:", solve([H[:, j] for j in range(H.shape[1])] + Q8 + [x2] + [x2 * m for m in Q8], b) is not None)
# sparse: subsets of <=2 h columns + q8 indicators
best = []
for k in (1, 2, 3):
    for S in itertools.combinations(range(H.shape[1]), k):
        s = solve([H[:, j] for j in S] + Q8, b)
        if s is not None: best.append((S, s))
    if best: break
for S, s in best[:10]: print("support", S, "coeffs", s)
print("n solutions", len(best))
