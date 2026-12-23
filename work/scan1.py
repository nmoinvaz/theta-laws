import sys, itertools, json
sys.path.insert(0, "/home/sprite/w20/work")
import numpy as np
from lin import loadk
from feat2 import Lsetup, root_mod, pari
d, qmax = int(sys.argv[1]), int(sys.argv[2])
ks = loadk(d, qmax); qs = sorted(ks)
y = np.array([ks[q] for q in qs]); N = len(qs)
pol, gens = Lsetup(d)
roots = {q: root_mod(pol, q) for q in qs}
def leg(a, q):
    a %= q
    return 0 if a == 0 else (1 if pow(a, (q - 1) // 2, q) != 1 else 0)
res = []
# integers
for a in range(-300, 301):
    if a == 0: continue
    f = np.array([leg(a, q) for q in qs])
    for name, g in (("a", f),):
        c = abs(np.mean(g == y) - 0.5)
        res.append((c, "int", a))
# L elements i + j t + k t^2
for i, j, k in itertools.product(range(-3, 4), repeat=3):
    if (i, j, k) == (0, 0, 0): continue
    f = np.array([leg(i + j * roots[q] + k * roots[q] ** 2, q) for q in qs])
    res.append((abs(np.mean(f == y) - 0.5), "L", (i, j, k)))
res.sort(reverse=True)
print(d, N, "1/sqrt(N)/2 ~", 0.5 / N ** 0.5)
for r in res[:12]: print(r)
