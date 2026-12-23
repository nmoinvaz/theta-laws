import sys
sys.path.insert(0, "/home/sprite/w34/laws")
import numpy as np
import inert_kappa_field as KF

d = int(sys.argv[1])
meta, bits, names = KF.load("/home/sprite/w34/work/field", d)
N = len(meta["q"])
S = (meta["l2"] ^ meta["li"] ^ meta["sp"]).astype(np.int64)
rng = np.random.default_rng(3)
shuf = [rng.permutation(meta["kappa"]) for _ in range(5)]
def pur(cols, y, label):
    idx = [names.index(c) for c in cols]
    key = KF.classes_of(bits, idx)
    u, n, k = KF.class_counts(key, y)
    p = KF.purity(n, k)
    nul = np.mean([KF.purity(*KF.class_counts(key, s)[1:]) for s in shuf])
    print(f"{label:50s} bits {len(cols):2d} classes {len(u):6d} mean {N/len(u):8.1f} purity {p:.4f} null {nul:.4f}")
nsp = [x for x in names if x.startswith("Nspin")]
base = ["P2", "qb1", "qb2", "qb3"]
for y, lab in ((meta["kappa"], "kappa"), (S, "S")):
    pur(nsp, y, lab + " ~ Nspin")
    pur(nsp + base, y, lab + " ~ Nspin + P2,q mod 16")
    pur(["Nspin2@0", "Nspin2@1", "Nspin3@0", "Nspin3@1"] + base, y, lab + " ~ deg2 gens at deg1 + base")
    pur([x for x in nsp if x.endswith("@2") or x.endswith("@3")] + base, y, lab + " ~ gens at deg2 primes + base")
    pur([x for x in nsp if x.endswith("@0") or x.endswith("@1")] + base, y, lab + " ~ gens at deg1 primes + base")
