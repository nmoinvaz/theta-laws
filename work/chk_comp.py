import sys, os, json, math
sys.path.insert(0, os.path.expanduser("~/w53/work")); sys.path.insert(0, os.path.expanduser("~/w53/laws"))
import sexticcomposite as SC
from comp_an_lib import leg, eta, isqrt1
from collections import Counter

def eps(p, w):
    return leg(w + isqrt1(p), p)

def predict(ps, ex, w1):
    no = [p for p, a in zip(ps, ex) if a % 2]
    rest = [p for p, a in zip(ps, ex) if a % 2 == 0]
    s = (-1) ** len(no)
    for p in no: s *= eps(p, w1 % p)
    for p, a in zip(ps, ex):
        if a in (2, 6, 10): s *= SC.local_sign(p)
    nr = math.prod(rest) if rest else 1
    for p in no: s *= leg(nr, p)
    return s

c = Counter()
for f in sys.argv[1:]:
    for d in json.load(open(f)):
        k = "both1" if all(p % 12 == 1 for p in d["ps"]) else "has7"
        pr = predict(d["ps"], d["ex"], d["w1"])
        c[(f, k, "n")] += 1; c[(f, k, "ok")] += pr == eta(d["B"])
for k in sorted(c): print(k, c[k])
