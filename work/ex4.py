import sys, json
sys.path.insert(0, "/home/sprite/w44/laws")
import inert_kappa_field as KF, inert_kappa as KK
d = int(sys.argv[1]); qhi = int(sys.argv[2])
c = KF.nwinit(d)
print("Z", c["Z"], "Zeven", c["Zeven"], "Zodd", c["Zodd"], "xiEc", c["xiEc"], "upos", c["upos"], "mix", c["mix"], "pis", len(c["pis"]), "unit_of", c["unit_of"])
qs = KK.qlist(d, 1, qhi)
rows = KF.normal_job(qs)
json.dump(rows, open(f"rows_{d}_{qhi}.json", "w"))
print(len(rows))
from collections import Counter
cnt = Counter((r["nu"], r["g"]["z0"], r["g"]["fac"], r["g"]["z"], r["g"]["adm"]) for r in rows)
for k, v in sorted(cnt.items()): print(k, v)
bad = [r["q"] for r in rows if (r["tq"]) is None]
fit = Counter(((r["P2"] + r["q3"] + r["g"]["N"][1] + r["g"]["N"][2] + r["g"]["rs"][1] + r["g"]["R2"]) % 2 == r["kappa"]) for r in rows)
print("fit", fit)
