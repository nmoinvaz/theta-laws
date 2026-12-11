"""RVZ Thm 3 normalization and the model constants.
 (a) d^k eta(w)/eta(w) = a_k(0) rho^k,  rho = -Gamma(1/3)^6/(32 pi^4), k <= 60 (a_k from the recursion of RVZ Thm 3, exact integers);
     zero for 3 not| k.   controls: rho -> |rho|; recursion with 16n+9 for 16n+3.
 (b) rho_alg = rho (2 pi i/lambda)^2 = 1/2 for lambda = g3(Z[w])^(1/6) > 0;  E6(E,dX/Y) = -216, E4 = 0 for Y^2 = 4X^3 - 1."""
import base
from base import *
mp.mp.dps = 130
w = mp.e ** (2j * mp.pi / 3)

def a_seq(K, c16=3):
    L = 3 * K + 8
    prev = [0] * L; cur = [0] * L; cur[0] = 1
    out = [cur[0]]
    for n in range(0, K):
        new = [0] * L
        d = [(i + 1) * cur[i + 1] for i in range(L - 1)] + [0]
        for i in range(L):
            new[i] -= d[i]
            if i + 3 < L: new[i + 3] += 8 * d[i]
            if i + 2 < L: new[i + 2] -= (16 * n + c16) * cur[i]
            if i + 1 < L: new[i + 1] -= 4 * n * (2 * n - 1) * prev[i]
        prev, cur = cur, new
        out.append(cur[0])
    return out

K = 60
A = a_seq(K); Ac = a_seq(K, 9)
rho = -mp.gamma(mp.mpf(1) / 3) ** 6 / (32 * mp.pi ** 4)
vals = [eta_dk(w, k, mmax=140) for k in range(K + 1)]
ok = okz = ctl1 = ctl2 = nn = nz = 0
for k in range(K + 1):
    r = dpow(vals, mp.mpf(1) / 2, k, w) / vals[0]
    if k % 3:
        nz += 1; okz += abs(r) < mp.mpf(10) ** -60
    else:
        nn += 1
        ok += abs(r / (A[k] * rho ** k) - 1) < mp.mpf(10) ** -40
        ctl1 += abs(r / (A[k] * abs(rho) ** k) - 1) < mp.mpf(10) ** -40
        ctl2 += abs(r / (Ac[k] * rho ** k) - 1) < mp.mpf(10) ** -40 if Ac[k] else 0
print(f"(a) d^k eta(w)/eta(w) = a_k(0) rho^k: {ok} of {nn} (k = 0,3,...,{K}); zero at 3 not| k: {okz} of {nz}; controls: |rho| {ctl1}, 16n+9 {ctl2}")
qw = mp.e ** (2j * mp.pi * w)
sig = lambda n, kk: sum(d ** kk for d in range(1, n + 1) if n % d == 0)
E6 = 1 - 504 * sum(sig(n, 5) * qw ** n for n in range(1, 150))
E4 = 1 + 240 * sum(sig(n, 3) * qw ** n for n in range(1, 150))
g3 = (2 * mp.pi) ** 6 * E6 / 216
lam = g3.real ** (mp.mpf(1) / 6)
ra = rho * (2j * mp.pi / lam) ** 2
print(f"(b) rho_alg = {mp.nstr(ra.real, 25)} (1/2: {abs(ra - mp.mpf(1)/2) < mp.mpf(10)**-60}); E6(E,dX/Y) = {mp.nstr(((2j*mp.pi/lam)**6*E6).real, 20)}; |E4(w)| = {mp.nstr(abs(E4), 3)}; control rho_alg with lambda^6 = 2 g3: {abs(rho * (2j * mp.pi / (2 * g3) ** (mp.mpf(1)/6)) ** 2 - mp.mpf(1)/2) < mp.mpf(10)**-60}")
