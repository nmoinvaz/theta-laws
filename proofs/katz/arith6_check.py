"""Law (6) on the theta side: the arithmetic identity left after Prop A and Prop B, at every prime p ≡ 1 mod 4 below
500.
From θ(w) ≡ ∂^mΘ(w)/Ẽ(w), w = τ_p + ½, and law (3, even):
    δ_e (C−2D) ≡ −2 (2/p) 2^m i^m η (−2/π_p)_4^{-1} T_{θ4}      (mod 𝔓),  T_{θ4} = ∂^mθ4(i)/(θ4(i)θ3(i)^{4m})
and (6) reads C−2D ≡ −2·8^m T_{θ4}.  So (6) on the theta side <=> δ_e = +1 here, i.e. the identity
    (2/p) 2^m i^m η (−2/π_p)_4^{-1} ≡ 8^m  (mod 𝔓)  with i ↦ −b.
η = ∏_{a≤k} sl(aϖu/π̄)/conj(P_p), u = 2s(1+i)π_p.  (−2/π_p)_4 = i^j with i ≡ b mod π_p and b^j ≡ (−2)^m mod p.
Control: i ↦ +b (the other prime); η → −η; (2/p) dropped."""

import os
import sys
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from common import legendre
from square import cases, sl, product

cnt = dict(eta_formula=0, n=0, ok=0, ctl_prime=0, ctl_eta=0, ctl_2p=0, nonpm=0, odd_j=0)
for p, b, (x, y) in cases(500, True):
    if p % 4 != 1:
        continue
    k, m = (p - 1) // 2, (p - 1) // 4
    s = 1 if x * x - y * y > 0 else -1
    pi_, pib = complex(x, y), complex(x, -y)
    P = product(p, (x, y))
    eta_c = np.prod(sl(np.arange(1, k + 1) * 2 * s * (1 + 1j) * pi_ / pib)) / np.conj(P)
    if abs(eta_c.imag) > 1e-6 or abs(abs(eta_c.real) - 1) > 1e-6:
        cnt["nonpm"] += 1
        continue
    eta = int(round(eta_c.real))
    r_ = x * pow(y, -1, p) % p
    cnt["eta_formula"] += eta == (-1) ** m * legendre(1 + r_, p)
    # (−2/π_p)_4: i^j with b^j ≡ (−2)^m mod p
    j = next(j for j in range(4) if pow(b, j, p) == pow(-2, m, p))
    cnt["odd_j"] += j % 2
    two_p = legendre(2, p)
    cnt["n"] += 1

    def holds(ival, eta_, two=True):
        lhs = (two_p if two else 1) * pow(2, m, p) * pow(ival, m, p) * eta_ * pow(pow(ival, j, p) if True else 1, -1, p)
        # the symbol (−2/π_p)_4 = i^j is reduced at the prime where i ↦ ival
        return (lhs - pow(8, m, p)) % p == 0

    ok = holds(-b % p, eta)
    cnt["ok"] += ok
    cnt["ctl_prime"] += holds(b % p, eta)
    cnt["ctl_eta"] += holds(-b % p, -eta)
    cnt["ctl_2p"] += holds(-b % p, eta, two=False)
print(f"p = 1 mod 4 below 500: {cnt['n']} (η not ±1 at {cnt['nonpm']}); symbol (−2/π)_4 = ±i at {cnt['odd_j']}")
print(f"η_p = (−1)^m ((1+r)/p) at {cnt['eta_formula']} of {cnt['n']}")
print(
    f"identity (6) holds at {cnt['ok']} of {cnt['n']}; controls: other prime {cnt['ctl_prime']}, −η {cnt['ctl_eta']}, "
    f"no (2/p) {cnt['ctl_2p']}"
)
