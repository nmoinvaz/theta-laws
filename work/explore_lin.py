import sys
sys.path.insert(0, "/home/sprite/w34/laws")
import numpy as np
import inert_kappa_field as KF

def f2_consistent(A, b):
    M = np.concatenate([A, b[:, None]], axis=1).astype(np.uint8)
    n, m = M.shape
    r = 0
    for c in range(m - 1):
        piv = np.nonzero(M[r:, c])[0]
        if len(piv) == 0:
            continue
        p = piv[0] + r
        M[[r, p]] = M[[p, r]]
        rows = np.nonzero(M[:, c])[0]
        rows = rows[rows != r]
        M[rows] ^= M[r]
        r += 1
        if r == n:
            break
    return not M[r:, m - 1].any(), r

d = int(sys.argv[1])
meta, bits, names = KF.load("/home/sprite/w34/work/field", d)
rng = np.random.default_rng(5)
sel = rng.choice(len(meta["q"]), 3000, replace=False)
y = meta["kappa"][sel].astype(np.uint8)
S = (meta["l2"] ^ meta["li"] ^ meta["sp"])[sel].astype(np.uint8)
def test(cols, label, yy=y):
    idx = [names.index(c) for c in cols]
    A = np.concatenate([bits[sel][:, idx], np.ones((len(sel), 1), dtype=np.uint8)], axis=1)
    ok, rk = f2_consistent(A, yy)
    print(f"{label:60s} cols {len(idx):3d} rank {rk:3d} exact affine fit on 3000 q: {ok}")
nsp = [x for x in names if x.startswith("Nspin")]
base = ["P2", "qb1", "qb2", "qb3"]
unit = [x for x in names if x.startswith("F") and "@" in x and not x.startswith(("F4", "Fspin"))]
Lq = [x for x in names if x.startswith("L")]
test(nsp + base, "Nspin + P2, q mod 16")
test(nsp + base + unit, "+ F unit symbols at the four primes")
test(nsp + base + unit + Lq, "+ L symbols")
allc = [x for x in names if not x.startswith("Fspin")]
test(allc, "all canonical bits")
test(nsp + base + unit + Lq, "S: same, target S", S)
test(allc, "S: all canonical", S)
