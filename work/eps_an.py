import sys, os, itertools
sys.path.insert(0, os.path.expanduser("~/w53/work")); sys.path.insert(0, os.path.expanduser("~/w53/laws"))
import numpy as np
from sympy import primerange, primitive_root
from comp_an_lib import leg, isqrt1
import search
from hexagon import primary

def w1of(p):
    a, b = primary(p); c, d = -a, -b
    return (-c * pow(d, -1, p)) % p

rows = []
for p in primerange(13, 20000):
    if p % 12 != 1: continue
    w = w1of(p); i = isqrt1(p)
    e = leg(w + i, p)
    F = {}
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        F[f"({q}/p)"] = int(leg(q, p) == -1)
    for q in (2, 3, -1, -3, 5, 6):
        F[f"({q}/p)_4"] = int(pow(q % p, (p - 1) // 4, p) != 1 and pow(q % p, (p - 1) // 2, p) == 1 and pow(q % p, (p-1)//4, p) == p - 1) if pow(q % p, (p-1)//2, p) == 1 else 0
        F[f"({q}/p)_4sq"] = int(pow(q % p, (p - 1) // 2, p) == 1)
    for m in (8, 16, 24, 48, 72, 144):
        F[f"p%{m}b"] = int(p % m >= m // 2)
    F["p%8=5"] = int(p % 8 == 5); F["p%9=1"] = int(p % 9 == 1); F["p%16=1"]=int(p%16==1)
    a, b = primary(p)
    F["a odd"] = a % 2; F["b odd"] = b % 2
    for m in (3, 4, 8, 9):
        F[f"a%{m}"] = int(a % m == 1); F[f"b%{m}"] = int(b % m == 1); F[f"a%{m}=0"] = int(a % m == 0); F[f"b%{m}=0"] = int(b % m == 0)
    # Gaussian prime mu1+mu2 i of norm p
    for x in range(1, int(p ** .5) + 1):
        y2 = p - x * x; y = int(y2 ** .5)
        if y * y == y2: m1, m2 = (x, y) if x % 2 else (y, x); break
    for m in (3, 4, 8, 9):
        F[f"m1%{m}=1"] = int(m1 % m == 1); F[f"m2%{m}=0"] = int(m2 % m == 0)
    F["one"] = 1
    rows.append((e == -1, F))
names = sorted(rows[0][1])
X = np.array([[r[1].get(n, 0) for n in names] for r in rows], np.uint8)
y = np.array([int(r[0]) for r in rows], np.uint8)
print(len(rows), "primes; eps=-1 at", y.sum())
sol = search.gf2_solve(X, y); print("linear:", None if sol is None else [names[i] for i in np.nonzero(sol)[0]])
best = []
for k in (1, 2, 3, 4):
    cand = []
    for comb in itertools.combinations(range(len(names)), k):
        v = X[:, comb].sum(1) % 2; ag = np.mean(v == y); cand.append((max(ag, 1 - ag), [names[c] for c in comb]))
        if len(cand) > 200000: break
    cand.sort(key=lambda t: -t[0]); print(k, cand[:3]); 
    if k == 3: pass
