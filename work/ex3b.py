import sys, random
sys.path.insert(0, "/home/sprite/w46/laws")
import numpy as np
import inert_kappa_field as KF
c = KF.nwinit(int(sys.argv[1]))
pari, F = c["pari"], c["F"]
rng = random.Random(1)
def rnd(): return sum(rng.randint(-6, 6) * pari("x") ** i for i in range(6))
Ws = [W for W in c["fprs"] if int(W[0]) == 2]
print([(int(W[2]), int(W[3])) for W in Ws])
W = Ws[0]
els = [rnd() for _ in range(60)]
els = [a for a in els if a != 0 and int(pari.nfeltval(F, a, W)) == 0]
print(len(els))
X = np.array([[int(pari.nfhilbert(F, a, t, W) == -1) for t in els] for a in els])
print(X.sum(), X.shape)
from numpy.linalg import matrix_rank
# F2 rank
def rk(M):
    M = [int("".join(map(str, r)), 2) for r in M]; r = 0
    while M:
        p = max(M)
        if p == 0: break
        r += 1; h = p.bit_length() - 1
        M = [m ^ p if m >> h & 1 else m for m in M]; M.remove(0) if 0 in M else None
    return r
print("rank", rk(X))
print([int(pari.nfeltval(F, a, W)) for a in els[:10]])
print(len(set(map(tuple, X))), len(set(map(tuple, X.T))))
import sympy
print(sympy.Matrix(X.tolist()).rank())
print(pari.nfhilbert(F, els[0], els[1], W), pari.nfhilbert(F, els[0], els[0]*els[1], W))
print(pari.nfinit(F.nf_get_pol()).nf_get_pol() if False else F.nf_get_pol())
print("v(a-1):", [int(pari.nfeltval(F, a - 1, W)) for a in els])
t = pari("x - 1")
print("v(x-1)", pari.nfeltval(F, t, W), "v(2)", pari.nfeltval(F, pari(2), W))
us = [pari("x-1")**k + 1 for k in range(1, 14)]
Y = np.array([[int(pari.nfhilbert(F, a, b, W) == -1) for b in us] for a in us])
print(Y)
