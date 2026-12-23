import sys, json
import numpy as np
sys.path.insert(0, "/home/sprite/w44/laws")
import inert_kappa_field as KF
rows = json.load(open("dumps/n_67_a.json"))
gv = np.array([r["gov"] for r in rows]); kap = np.array([r["kappa"] for r in rows])
q64 = gv[:, 5:11]
top, n = KF.subset_scan(q64, kap, 3, False, top=5)
print(top, n, kap.mean())
for j in range(6): print(j, q64[:, j].mean(), kap[q64[:, j] == 1].mean(), kap[q64[:, j] == 0].mean())
