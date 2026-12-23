import itertools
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
nsp = [x for x in names if x.startswith("Nspin")]
base = ["P2", "qb1", "qb2", "qb3"]
pool = nsp + base + [x for x in names if x.startswith(("L4", "F4_")) and not x.startswith("Fspin")]
print(len(pool), "bits in the pool for products")
idx = [names.index(c) for c in pool]
B = bits[:, idx]
rng = np.random.default_rng(2)
sel = rng.choice(N, 9000, replace=False)
cols = [np.ones(N, dtype=np.uint8)] + [bits[:, names.index(c)] for c in lin]
labels = ["1"] + lin
for (i, a), (j, b) in itertools.combinations(list(enumerate(pool)), 2):
    cols.append(B[:, i] & B[:, j])
    labels.append(a + "*" + b)
A = np.stack(cols, axis=1)
print("columns", A.shape[1])
x = f2_solve(A[sel], y[sel])
print("consistent" if x is not None else "inconsistent")
if x is not None:
    print("fit on all", float((((A @ x) % 2) == y).mean()))
