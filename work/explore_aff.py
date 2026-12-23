import sys
sys.path.insert(0, "/home/sprite/w34/laws")
import numpy as np
import inert_kappa_field as KF

d = int(sys.argv[1])
meta, bits, names = KF.load("/home/sprite/w34/work/field", d)
res = meta["kappa"].copy().astype(np.uint8)
used = []
for rnd in range(10):
    best, n = KF.subset_scan(bits, res, 3, False, names, top=3)
    z, S = best[0]
    par = np.zeros_like(res)
    for j in S:
        par ^= bits[:, j]
    c = int(((par ^ res) == 0).sum())
    if c < len(res) / 2:
        par ^= 1
        c = len(res) - c
    print(rnd, f"z={z:.1f}", [names[j] for j in S], f"agreement {c / len(res):.4f}", "also", [(round(v, 1), [names[j] for j in s]) for v, s in best[1:]], flush=True)
    if z < 6:
        break
    res ^= par
    used.append([names[j] for j in S])
print("residual mean", res.mean(), "terms", used)
