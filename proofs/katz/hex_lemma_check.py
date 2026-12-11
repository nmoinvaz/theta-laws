"""Sign lemma behind (11) and (12): with q* = s + tω ≡ 1 mod 2√−3, w = 2s − t, b² ≡ −3 mod 4p² odd, q | b − √−3:
   (a) b ≡ −w/t (mod p)           (q* ≡ 0 at the prime q, where √−3 ≡ b)
   (b) (t/p) = 1,  (w/p) = (b/p)
   (c) ε = q*/q satisfies ε ≡ 2^{4n} at the prime q̄ (ω ↦ ω_c), n = (p−1)/12  [(2/q)₃ = q/q*]
Checks all primes p ≡ 1 mod 12 below 3000 and both b.  Controls: (t/p) replaced by (w/p·2/p)?  -> (w/p)=(b/p) with
(2/p) inserted; ε ≡ 2^{−4n}."""

import os
import sys
import math

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import isprime, legendre
from hex_arith_check import hmul, hnorm, hdiv, UNITS

cnt = dict(n=0, a=0, b1=0, b2=0, c=0, c_ctl=0, w_ctl=0)
for p in (p for p in range(13, 3000, 12) if isprime(p)):
    n = (p - 1) // 12
    for b in (b for b in range(1, 4 * p * p, 2) if (b * b + 3) % (4 * p * p) == 0):
        g = ((b - 1) // 2, -1)
        ar = math.isqrt(2 * p) + 3
        q = next(
            (x, y)
            for x in range(-ar, ar + 1)
            for y in range(-ar, ar + 1)
            if hnorm((x, y)) == p and hdiv(g, (x, y)) is not None and (x - 1) % 3 == 0 and y % 3 == 0
        )
        qs = next(
            hmul(u, q)
            for u in UNITS
            if hmul(u, q)[0] % 2 == 1 and hmul(u, q)[1] % 2 == 0 and (hmul(u, q)[0] + hmul(u, q)[1] - 1) % 3 == 0
        )
        eps = next(u for u in UNITS if hmul(u, q) == qs)
        s_, t_ = qs
        w = 2 * s_ - t_
        wc = (-1 - b) * pow(2, -1, p) % p
        cnt["n"] += 1
        cnt["a"] += (b * t_ + w) % p == 0
        cnt["b1"] += legendre(t_, p) == 1
        cnt["b2"] += legendre(w, p) == legendre(b, p)
        ec = (eps[0] + eps[1] * wc) % p
        cnt["c"] += ec == pow(2, 4 * n, p)
        cnt["c_ctl"] += ec == pow(2, -4 * n, p)
        cnt["w_ctl"] += legendre(2 * w, p) == legendre(b, p)
n = cnt["n"]
print(
    f"(p, b), p = 1 mod 12 below 3000: {n}; (a) b ≡ −w/t: {cnt['a']}; (b) (t/p) = 1: {cnt['b1']}, "
    f"(w/p) = (b/p): {cnt['b2']}; (c) ε ≡ 2^(4n): {cnt['c']}"
)
print(f"controls: ε ≡ 2^(−4n): {cnt['c_ctl']}; (2w/p) = (b/p): {cnt['w_ctl']}")
