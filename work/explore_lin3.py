import sys
sys.path.insert(0, "/home/sprite/w34/laws")
import numpy as np
import inert_kappa_field as KF
sys.path.insert(0, "/home/sprite/w34/work")
from explore_lin2_lib import f2_solve

d = int(sys.argv[1])
meta, bits, names = KF.load("/home/sprite/w34/work/field", d)
q = meta["q"]
y_all = meta["kappa"].astype(np.uint8)
allc = [x for x in names if not x.startswith("Fspin")]
idx = [names.index(c) for c in allc]
strata = {
    "all": np.ones(len(q), bool),
    "odd P2": meta["odd"] == 4, "odd P3": meta["odd"] == 8,
    "q=1 mod 4": q % 4 == 1, "q=3 mod 4": q % 4 == 3,
}
for m in (4, 8):
    for t in (4, 8):
        for r in (1, 3):
            strata[f"odd {'P2' if m == 4 else 'P3'}, q={r} mod 4"] = None
for name in list(strata):
    if strata[name] is None:
        del strata[name]
for m, nm in ((4, "P2"), (8, "P3")):
    for r in (1, 3):
        strata[f"odd {nm}, q={r} mod 4"] = (meta["odd"] == m) & (q % 4 == r)
for r in (1, 3, 5, 7):
    strata[f"q={r} mod 8"] = q % 8 == r
rng = np.random.default_rng(5)
for name, mask in strata.items():
    rows = np.nonzero(mask)[0]
    sel = rng.choice(rows, min(3000, len(rows)), replace=False)
    A = np.concatenate([bits[:, idx], np.ones((len(q), 1), dtype=np.uint8)], axis=1)
    x = f2_solve(A[sel], y_all[sel])
    fit = None if x is None else float((((A[rows] @ x) % 2) == y_all[rows]).mean())
    print(f"{name:24s} {len(rows):6d} q: {'consistent, fit on stratum ' + str(round(fit, 4)) if x is not None else 'inconsistent'}")
