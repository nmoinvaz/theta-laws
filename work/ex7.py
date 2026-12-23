import sys, json
import numpy as np
sys.path.insert(0, "/home/sprite/w44/laws")
import inert_kappa_field as KF
rows = json.load(open(sys.argv[1]))
nu = np.array([r["nu"] for r in rows])
gv = np.array([r["gov"] for r in rows])
h = np.array([r["h"] for r in rows])
print(len(rows), "nu share", nu.mean())
rng = np.random.default_rng(1)
for name, B in (("gov", gv), ("h", h), ("gov+h", np.concatenate([gv, h], 1))):
    top, n = KF.subset_scan(B, nu, 3, False)
    nul = KF.subset_scan(B, rng.permutation(nu), 3, False)[0][0][0]
    print(name, B.shape[1], "best parity z", top[0], "shuffle", nul)
    top, n = KF.subset_scan(B, nu, 2, True)
    nul = KF.subset_scan(B, rng.permutation(nu), 2, True)[0][0][0]
    print(name, "best chi2 (<=2 bits)", top[0], "shuffle", nul)
