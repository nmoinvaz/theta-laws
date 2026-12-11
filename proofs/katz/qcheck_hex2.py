"""τ + ½ at p ≡ 1 mod 12 (disc −48, ring class field Q(ζ12)): Q_p = a + b√3 + i(c + d√3), recognized by PSLQ per
component.
Claim Q_p ≡ 1 mod each prime of Z[ζ12] over 𝔓 | q̄: (i ↦ ι, √3 ↦ σ) with ι² = −1, σ² = 3, ισ ≡ −b mod p.  Control: ισ ≡
+b."""

import os
import sys
from fractions import Fraction
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qcheck_hex import bhex, Qhex


def comp(v, dps):
    s3 = mp.sqrt(3)
    rel = mp.pslq([v, 1, s3], maxcoeff=10 ** (dps // 3 - 5), maxsteps=10**6)
    if rel is None or rel[0] == 0:
        return None
    a0, a1, a2 = rel
    return Fraction(-a1, a0), Fraction(-a2, a0)


if __name__ == "__main__":
    for p in map(int, sys.argv[1:]):
        b = bhex(p)
        bb = b + p * p
        dps = int(__import__("os").environ.get("DPS", 60 + 8 * p))
        q = Qhex(p, bb, dps)
        mp.mp.dps = dps
        re, im = comp(q.real, dps), comp(q.imag, dps)
        print(f"p={p} τ+½ b={bb}: Re={re} Im={im}", flush=True)
        if re is None or im is None:
            continue
        (a, bq), (c, d) = re, im
        res = {}
        for sg in (-1, 1):
            tgt = sg * b % p
            vals = []
            for iota in range(2, p):
                if (iota * iota + 1) % p:
                    continue
                for sigma in range(1, p):
                    if (sigma * sigma - 3) % p == 0 and iota * sigma % p == tgt:
                        if any(x.denominator % p == 0 for x in (a, bq, c, d)):
                            vals.append(None)
                            continue

                        def f(z):
                            return z.numerator * pow(z.denominator, -1, p) % p

                        v = (f(a) + f(bq) * sigma + iota * (f(c) + f(d) * sigma)) % p
                        vals.append(v == 1)
            res[sg] = vals
        print(f"   Q ≡ 1 at the primes over q̄ (ισ=−b): {res[-1]};  control ισ=+b: {res[1]}")
