"""Exact data per prime p ≡ 1 mod 18, stored in values.json: t_p and t'_p with their signs, ε, and
B_{(p−1)/9}, B_{(p−1)/18} mod p. usage: python values.py [pmax], default 700."""

import json
import math
import os
import sys
from base import HERE, isprime
from cubic import rosu, gauss3, rvz_b
from hexagon import W, primary, sign4

OUT = os.path.join(HERE, "values.json")
PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 700
cache = json.load(open(OUT)) if os.path.exists(OUT) else {}
for p in [q for q in range(19, PMAX, 18) if isprime(q)]:
    if str(p) in cache:
        continue
    a, b_ = primary(p)
    R, Rb, w1 = rosu(p, a, b_)
    wb = w1 * w1 % p
    S = abs(R) ** 2 / (27 * p ** (2 / 3))
    S2 = abs(Rb) ** 2 / (27 * p ** (1 / 3))
    g = gauss3(p, wb)
    rec = dict(a=a, b_=b_, w1=w1, S=round(S), S2=round(S2), eps=sign4((-a, -b_)))
    u = R * p ** (2 / 3) / (3j * math.sqrt(3) * g * g * W ** (((a + 1) // 3) % 3))
    rec["t"] = (
        round(u.real)
        if (abs(u.imag) < 1e-6 and abs(u.real - round(u.real)) < 1e-6 and round(u.real) ** 2 == round(S))
        else None
    )
    u2 = Rb * p ** (1 / 3) / (3j * math.sqrt(3) * g * W ** ((-(a + 1) // 3) % 3))
    rec["t2"] = (
        round(u2.real)
        if (abs(u2.imag) < 1e-6 and abs(u2.real - round(u2.real)) < 1e-6 and round(u2.real) ** 2 == round(S2))
        else None
    )
    rec["B9"] = rvz_b((p - 1) // 9, p)
    rec["B18"] = rvz_b((p - 1) // 18, p)
    cache[str(p)] = rec
    print(p, rec, flush=True)
    json.dump(cache, open(OUT, "w"))
