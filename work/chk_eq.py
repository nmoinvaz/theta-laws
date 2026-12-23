import sys, os, json
sys.path.insert(0, os.path.expanduser("~/w53/work"))
import feat
from comp_an_lib import leg, isqrt1
ok = n = 0
for f in ("work/pr_2000.json", "work/pr_12000.json"):
    for o in json.load(open(f)):
        p, w1 = o["p"], o["w1"]
        g, s = feat.base(p, w1)
        d = leg(w1 + isqrt1(p), p)
        e2 = (-1) ** ((p - 1) // 12) * leg(1 + s, p)
        assert pow(s, 4, p) == w1 % p
        n += 1; ok += d == e2
print(ok, n)
