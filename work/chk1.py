import sys, os, glob
sys.path.insert(0, os.path.expanduser("~/w53/work"))
import feat
from collections import Counter
files = sorted(glob.glob(os.path.expanduser("~/w53/work/pr_*.json")))
data = feat.load(files)
def leg(a, p): 
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
def v2(m):
    v = 0
    while m % 2 == 0: m //= 2; v += 1
    return v
c = Counter(); mism = []
for d in data:
    p, B = d["p"], d["B"]
    w1 = d["w1"]
    i = next(x for x in range(2, p) if x * x % p == p - 1)
    eps = leg(w1 + i, p)
    v = v2(abs(B)); Bp = B // (-2) ** v
    c["case"] += 1
    c["B/(-2)^v == eps mod 4"] += (Bp - eps) % 4 == 0
    s = (1 if B > 0 else -1) * feat.nat(abs(B))
    c["s==eps"] += s == eps; c["s==-eps"] += s == -eps
    c[f"p%72={p%72}"] += 0
    if (Bp - eps) % 4: mism.append((p, d["a"], B, eps))
print({k: v for k, v in c.items() if not k.startswith("p%72")}); print(mism[:10]); print(max(d["p"] for d in data))
