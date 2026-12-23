import sys
sys.path.insert(0, "/home/sprite/w34/laws")
import numpy as np
import inert_kappa_field as KF

d = int(sys.argv[1])
meta, bits, names = KF.load("/home/sprite/w34/work/field", d)
N = len(meta["q"])
rng = np.random.default_rng(1)
sample = rng.choice(N, 4000, replace=False)
gov = [x for x in names if not x.startswith(("Fspin", "Nspin"))]
pq = [x for x in gov if x.startswith(("P", "qb"))]
for tgt in [x for x in names if x.startswith("Nspin")]:
    y = bits[:, names.index(tgt)].astype(np.uint8)
    out = KF.affine_fit(bits, names, y, gov, sample, [c for c in gov if c not in pq])
    print(tgt, "affine in governed:", None if out is None else (out[1], out[2]))
