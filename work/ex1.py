import os, sys, cmath, math
sys.path.insert(0, os.path.expanduser("~/w53/work")); sys.path.insert(0, os.path.expanduser("~/w53/laws"))
import numpy as np
import fermatcomposite as FC, sexticcomposite as SC
from hexagon import W, primary
p = int(sys.argv[1])
n, b, w1 = FC.point([p]); b = next(x for x in range(b, b + 36*n*n, 6*n*n) if x % 36 == 9)
th, va = SC.thetas(n, b)
x, y = primary(p); pib = -(x + y*W.conjugate())
odd = ((p - 1)//12) % 2 == 1
arr = va if odd else th; c = 4 if odd else 9
rho = np.array([0] + [1 if pow(k, (p-1)//2, p) == 1 else -1 for k in range(1, p)])
E = np.array([sum(rho[l]*arr[g*l % p]*arr[l] for l in range(1, p)) for g in range(p)])
sc = E / (c * pib**(2/3))
print("odd" if odd else "even", "pib", pib)
for g in range(1, 14): print(g, rho[g], np.round(sc[g], 4), round(abs(sc[g]), 4))
