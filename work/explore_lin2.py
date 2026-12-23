import sys
sys.path.insert(0, "/home/sprite/w34/laws")
import numpy as np
import inert_kappa_field as KF


def f2_solve(A, b):
    """a solution x of A x = b over F2, or None"""
    n, m = A.shape
    M = np.concatenate([A, b[:, None]], axis=1).astype(np.uint8)
    r = 0
    pivs = []
    for c in range(m):
        piv = np.nonzero(M[r:, c])[0]
        if len(piv) == 0:
            continue
        p = piv[0] + r
        M[[r, p]] = M[[p, r]]
        rows = np.nonzero(M[:, c])[0]
        rows = rows[rows != r]
        M[rows] ^= M[r]
        pivs.append(c)
        r += 1
        if r == n:
            break
    if M[r:, m].any():
        return None
    x = np.zeros(m, dtype=np.uint8)
    for i, c in enumerate(pivs):
        x[c] = M[i, m]
    return x


d = int(sys.argv[1])
target = sys.argv[2] if len(sys.argv) > 2 else "kappa"
meta, bits, names = KF.load("/home/sprite/w34/work/field", d)
N = len(meta["q"])
y_all = meta[target].astype(np.uint8) if target != "S" else (meta["l2"] ^ meta["li"] ^ meta["sp"]).astype(np.uint8)
rng = np.random.default_rng(5)
sel = rng.choice(N, 4000, replace=False)
one = np.ones((N, 1), dtype=np.uint8)
def solve(cols):
    idx = [names.index(c) for c in cols]
    A = np.concatenate([bits[:, idx], one], axis=1)
    x = f2_solve(A[sel], y_all[sel])
    if x is None:
        return None, None
    fit = float((((A @ x) % 2) == y_all).mean())
    return x, fit
allc = [x for x in names if not x.startswith("Fspin")]
x, fit = solve(allc)
print(d, target, "all canonical bits:", "consistent" if x is not None else "inconsistent", fit)
gov = [c for c in allc if not c.startswith("Nspin")]
x, fit = solve(gov)
print("governed bits only:", "consistent" if x is not None else "inconsistent")
cols = list(allc)
order = [c for c in cols if c.startswith("Nspin")] + [c for c in cols if c.startswith(("F4", "L4"))] + [c for c in cols if c.startswith("F") and not c.startswith(("F4", "Nspin"))] + [c for c in cols if c.startswith(("L", "spin", "eps"))] + [c for c in cols if c.startswith(("P", "qb"))]
for c in order:
    trial = [k for k in cols if k != c]
    x, fit = solve(trial)
    if x is not None:
        cols = trial
x, fit = solve(cols)
print("minimal set", len(cols), cols, "fit on all", fit)
print("nonzero coefficients:", [(c, int(v)) for c, v in zip(cols + ["1"], x) if v])
