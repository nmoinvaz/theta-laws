import json, math, os
from math import comb
from base import *
cache = json.load(open(os.path.join(HERE, "tp_cache.json")))
rows = []
for ps, r in sorted(cache.items(), key=lambda kv: int(kv[0])):
    p = int(ps); S = setup(p)
    c, d = S["pi1"]; w1 = S["w1"]
    pib = ((c - d) - d * w1) % p            # conj(pi1) at omega -> w1
    pi1v = (c + d * w1) % p
    assert pi1v == 0
    J = (p - 1) // 3
    fac = math.factorial(J) % p
    m = J
    A = comb((p - 1) // 2, m) * pow(4, m, p) * (-1) ** ((p - 1) // 6) % p
    s3 = (2 * w1 + 1) % p
    t, t2, B9, B18 = r["t"], r["t2"], r["B9"], r["B18"]
    rows.append((p, pib, fac, A, s3, t, t2, B9, B18))
    f3 = pow(fac, 3, p) * pib % p
    print(p, "j!^3*pibar1 =", f3, "A/pibar1 =", A * pow(pib, -1, p) % p, "A*pibar1 =", A * pib % p, "A*j!^3 =", A * pow(fac, 3, p) % p)
