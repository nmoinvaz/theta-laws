import sys
sys.path.insert(0, "/home/sprite/w34/laws")
sys.path.insert(0, "/home/sprite/w34/work")
import numpy as np
import inert_kappa_field as KF
from explore_lin2_lib import f2_solve

d = int(sys.argv[1])
meta, bits, names = KF.load("/home/sprite/w34/work/field", d)
N = len(meta["q"])
y = meta["kappa"].astype(np.uint8)
lin = [x for x in names if not x.startswith("Fspin")]
R = [x for x in names if x.startswith(("Rd", "Rs", "R2_", "qb"))]
Fu = [x for x in names if x.startswith("F") and "@" in x and not x.startswith(("F4", "Fspin"))]
print(len(R), "R bits,", len(Fu), "F symbol bits")
cols = [np.ones(N, dtype=np.uint8)] + [bits[:, names.index(c)] for c in lin]
for a in R:
    for b in Fu:
        cols.append(bits[:, names.index(a)] & bits[:, names.index(b)])
A = np.stack(cols, axis=1)
print("columns", A.shape[1])
rng = np.random.default_rng(2)
sel = rng.choice(N, min(N, 2 * A.shape[1] + 500), replace=False)
x = f2_solve(A[sel], y[sel])
print("consistent" if x is not None else "inconsistent")
if x is not None:
    print("fit on all", float((((A @ x) % 2) == y).mean()))
