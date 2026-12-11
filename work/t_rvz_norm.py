"""RVZ Theorem 3 normalization: a_k(0) (recursion of RVZ Thm 3) vs partial^k eta(w)/eta(w)."""
from base import *
from fractions import Fraction
mp.mp.dps = 50

def a_seq(K):
    """a_k(t) polynomials as int lists; a_0=1, a_{n+1} = -(1-8t^3) a_n' - (16n+3) t^2 a_n - 4n(2n-1) t a_{n-1}"""
    prev = [0] * (K * 3 + 8)
    cur = [0] * (K * 3 + 8); cur[0] = 1
    out = [cur[:]]
    for n in range(0, K):
        L = len(cur)
        new = [0] * L
        d = [(i + 1) * cur[i + 1] for i in range(L - 1)] + [0]
        for i in range(L):
            new[i] -= d[i]
            if i + 3 < L: new[i + 3] += 8 * d[i]
            if i + 2 < L: new[i + 2] -= (16 * n + 3) * cur[i]
            if i + 1 < L: new[i + 1] -= 4 * n * (2 * n - 1) * prev[i]
        prev, cur = cur, new
        out.append(cur[:])
    return [c[0] for c in out]

A = a_seq(12)
print("a_k(0):", A)
w = OM
z = w
vals = [eta_dk(z, k) for k in range(13)]
e0 = vals[0]
for k in range(0, 13):
    pk = dpow(vals, mp.mpf(1) / 2, k, z) / e0
    print(k, mp.nstr(pk, 15), A[k], mp.nstr(pk / A[k], 15) if A[k] else None)
