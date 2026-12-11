"""Sign η_p in  ∏_{a=1}^{k} sl(a ϖ u/π̄_p) = η_p · conj(P_p),  u = 2 s (1+i) π_p,  s = sign(x²−y²), π_p = x + iy
primary | b − i.
Claim: η_p = ((1+r)/p) with r ≡ x/y (mod p) the root of r² = −1 at which π̄ vanishes (i ≡ r mod π̄), for p ≡ 1 mod 8.
Also: ((1+r)/p) = (−1)^{m/2} 2^m mod p, m = (p−1)/4.
Controls: u without the 2s factor; u = 2s(1−i)π_p; sign (−1)·η.   usage: uv run --with numpy --with mpmath python
proofs/katz/eta_check.py"""

import os
import sys
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from common import legendre
from square import cases, sl, product

cnt = dict(n=0, eta_pm1=0, eta_sym=0, sym_2m=0, c_no2s=0, c_conj=0, c_neg=0, c_nr=0)
for p, b, (x, y) in cases(500, True):
    if p % 8 != 1:
        continue
    k, m = (p - 1) // 2, (p - 1) // 4
    s = 1 if x * x - y * y > 0 else -1
    pi_, pib = complex(x, y), complex(x, -y)
    P = product(p, (x, y))
    a = np.arange(1, k + 1)

    def prod_sl(u):
        return np.prod(sl(a * u / pib))

    eta = prod_sl(2 * s * (1 + 1j) * pi_) / np.conj(P)
    r = x * pow(y, -1, p) % p
    sym = legendre(1 + r, p)
    cnt["n"] += 1
    cnt["eta_pm1"] += abs(eta.imag) < 1e-6 and abs(abs(eta.real) - 1) < 1e-6
    cnt["eta_sym"] += abs(eta - sym) < 1e-6
    cnt["sym_2m"] += (sym - (-1) ** (m // 2) * pow(2, m, p)) % p == 0
    for key, u in (("c_no2s", (1 + 1j) * pi_), ("c_conj", 2 * s * (1 - 1j) * pi_)):
        cnt[key] += abs(prod_sl(u) / np.conj(P) - sym) < 1e-6
    cnt["c_neg"] += abs(-eta - sym) < 1e-6
    q = next(t for t in range(2, p) if legendre(t, p) == -1)  # least non-residue: u → q u flips the Gauss-lemma sign
    cnt["c_nr"] += abs(prod_sl(q * 2 * s * (1 + 1j) * pi_) / np.conj(P) - sym) < 1e-6
n = cnt["n"]
print(
    f"p = 1 mod 8 below 500: {n}; η_p = ±1 at {cnt['eta_pm1']}; η_p = ((1+r)/p) at {cnt['eta_sym']}; "
    f"((1+r)/p) = (−1)^(m/2) 2^m at {cnt['sym_2m']}"
)
print(
    f"controls: u without 2s: {cnt['c_no2s']}; u with 1−i: {cnt['c_conj']}; −η: {cnt['c_neg']}; "
    f"u times a non-residue: {cnt['c_nr']}"
)
