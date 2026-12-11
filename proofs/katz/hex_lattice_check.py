"""(L) Ann_{Z[ω]}(1/p²) = (q̄²) on C/(Z + Zτ) for τ = (b + √−3)/(2p²) and (b + p² + √−3)/(2p²), all p ≡ 1 mod 12 below
500 and both b.
Ann = {x + yω : x ≡ y(1+b')/2 mod p²} (p-adically); control q²."""

import os
import sys
import math

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import isprime
from hex_arith_check import hmul, hnorm, hconj, hdiv

n = ok = ctl = 0
for p in (p for p in range(13, 500, 12) if isprime(p)):
    for b in (b for b in range(1, 4 * p * p, 2) if (b * b + 3) % (4 * p * p) == 0):
        g = ((b - 1) // 2, -1)
        ar = math.isqrt(2 * p) + 3
        q = next(
            (x, y)
            for x in range(-ar, ar + 1)
            for y in range(-ar, ar + 1)
            if hnorm((x, y)) == p and hdiv(g, (x, y)) is not None and (x - 1) % 3 == 0 and y % 3 == 0
        )
        qb2, q2 = hmul(hconj(q), hconj(q)), hmul(q, q)
        for bb in (b, b + p * p):
            gens = [(p * p, 0), ((1 + bb) * pow(2, -1, p * p) % (p * p), 1)]
            n += 1
            ok += all(hdiv(x, qb2) is not None for x in gens)
            ctl += all(hdiv(x, q2) is not None for x in gens)
print(f"(p, b, τ or τ+½) with p = 1 mod 12 below 500: {n}; Ann(1/p²) = (q̄²) at {ok}; control q²: {ctl}")
