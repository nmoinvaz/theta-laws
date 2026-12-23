import sys
sys.path.insert(0, "/home/sprite/w44/laws")
import inert_kappa_field as KF, inert_kappa as KK
from collections import Counter
d = int(sys.argv[1]); qhi = int(sys.argv[2])
c = KF.dwinit(d)
qs = KK.qlist(d, 1, qhi)
rows = KF.defect_job(qs)
print(len(rows))
cnt = Counter()
for r in rows:
    cnt[(r["nu"], r["x2"], tuple(r["gs"][3]), r["zeta"][3])] += 1
for k, v in sorted(cnt.items()): print(k, v)
