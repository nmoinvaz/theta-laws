import sys, os, json, itertools
sys.path.insert(0, os.path.expanduser("~/w53/work"))
import numpy as np
import feat, search
from sympy import primitive_root

def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
def v2(m):
    v = 0
    while m % 2 == 0: m //= 2; v += 1
    return v
def eta(B):
    return 1 if (B // (-2) ** v2(abs(B))) % 4 == 1 else -1
def isqrt1(p):
    return next(x for x in range(2, p) if x * x % p == p - 1)
CL = {"odd": lambda a: a % 2 == 1, "even": lambda a: a % 2 == 0, "unit": lambda a: a in (1, 5, 7, 11), "ord4": lambda a: a in (3, 9),
      "a3": lambda a: a % 3 == 0, "a1": lambda a: a % 12 in (1, 7), "a5": lambda a: a % 12 in (5, 11), "a2": lambda a: a in (2, 10), "a4": lambda a: a in (4, 8), "a6": lambda a: a == 6}
def features(d):
    ps, ex, w1n = d["ps"], d["ex"], d["w1"]
    F = {"one": 1}
    n = ps[0] * ps[1]
    for r in (0, 1):
        p, a = ps[r], ex[r]; q = ps[1 - r]
        w = w1n % p
        e = leg(w + isqrt1(p), p) if p % 12 == 1 else 0
        for cn, cf in CL.items():
            if cf(a):
                F[f"eps{r}|{cn}"] = int(e == -1)
                F[f"({q}/p{r})|{cn}"] = int(leg(q, p) == -1)
                # twelfth-power data of q mod p_r
                if p % 12 == 1:
                    sy = feat.symbols(p, w, 1)
                    for k in ("2", "3", "-1", "1+i", "s3"):
                        pass
        F[f"eps{r}"] = int(e == -1) 
        F[f"leg{r}"] = int(leg(q, p) == -1)
        F[f"p%{r}8"] = int(p % 8 == 5)
        F[f"a{r}odd"] = a % 2
    # symbols of the other prime at p (a 12th power symbol)
    for r in (0, 1):
        p = ps[r]; q = ps[1 - r]
        if p % 12 == 1:
            g, s = feat.base(p, d["w1"] % p)
            dl = {pow(s, j, p): j for j in range(12)}
            t = pow(q % p, (p - 1) // 12, p); j = dl[t]
            F[f"q at p{r}:b0"] = j & 1; F[f"q at p{r}:b1"] = (j % 4) >> 1; F[f"q at p{r}:3|"] = int(j % 3 == 0)
    return F

data = []
for f in sys.argv[1:]:
    data += json.load(open(f))
data = [d for d in data if all(p % 12 == 1 for p in d["ps"])]
print(len(data), "cases with both primes = 1 mod 12")
Fs = [features(d) for d in data]
names = sorted(set().union(*[f.keys() for f in Fs]))
X = np.array([[f.get(n, 0) for n in names] for f in Fs], np.uint8)
y = np.array([int(eta(d["B"]) == 1) for d in data], np.uint8)   # 1 if eta=+1   (law: eta = -prod eps)
print("eta=+1:", y.sum(), "of", len(y))
sol = search.gf2_solve(X, y)
print("linear solve:", None if sol is None else [names[i] for i in np.nonzero(sol)[0]])
import itertools
cand = []
for k in (1, 2, 3):
    for comb in itertools.combinations(range(len(names)), k):
        v = X[:, comb].sum(1) % 2
        ag = np.mean(v == y); cand.append((max(ag, 1 - ag), [names[c] for c in comb]))
    cand.sort(key=lambda t: -t[0]); print(k, cand[:4]); cand = cand[:50]
