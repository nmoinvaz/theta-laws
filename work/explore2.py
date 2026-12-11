import json, math, os
from math import comb
from base import *
from common import legendre
cache = json.load(open(os.path.join(HERE, "tp_cache.json")))
cnt = dict(n=0, jf=0, A=0, A3p=0, cube1=0, cube1c=0, cube2=0, cube2c=0, eps=0, epsc=0, X1=0, X1c=0, X2=0, nz1=0, nz2=0)
for ps, r in sorted(cache.items(), key=lambda kv: int(kv[0])):
    p = int(ps); S = setup(p)
    c, d = S["pi1"]; w1 = S["w1"]
    pib = ((c - d) - d * w1) % p
    J = (p - 1) // 3
    fac = math.factorial(J) % p
    m = J
    A = comb((p - 1) // 2, m) * pow(4, m, p) * (-1) ** ((p - 1) // 6) % p
    s3 = (2 * w1 + 1) % p
    t, t2, B9, B18 = r["t"], r["t2"], r["B9"], r["B18"]
    inv = lambda x: pow(x, -1, p)
    cnt["n"] += 1
    cnt["jf"] += pow(fac, 3, p) * pib % p == p - 1
    cnt["A"] += A * A % p == pib * pib % p
    cnt["A3p"] += A == (legendre(3, p) * pib) % p
    # cube relation line 1:  t^3 = pibar1 B^3 /(81 s3 A^2) ; control with s3 -> -s3
    rhs1 = pib * pow(B9, 3, p) * inv(81 * s3 * A * A % p) % p
    cnt["cube1"] += pow(t, 3, p) == rhs1
    cnt["cube1c"] += pow(t, 3, p) == (-rhs1) % p
    # line 2: t'^3 = - pibar1 B'^3/(81 s3)
    rhs2 = (-pib * pow(B18, 3, p) * inv(81 * s3)) % p
    cnt["cube2"] += pow(t2, 3, p) == rhs2
    cnt["cube2c"] += pow(t2, 3, p) == (-rhs2) % p
    # eps = (s3' / p), s3' = -s3 = sqrt-3 read mod pibar1
    s3p = (-s3) % p
    cnt["eps"] += r["eps"] == legendre(s3p, p)
    cnt["epsc"] += r["eps"] == legendre(s3, p)
    # (15):  t = s3'^((p-10)/3) j! B9  (s3' = 2 w1^2 + 1 = -s3)
    X1 = pow(s3p, (p - 10) // 3, p) * fac * B9 % p
    cnt["X1"] += t % p == X1
    cnt["X1c"] += t % p == pow(s3, (p - 10) // 3, p) * fac * B9 % p
    X2 = (-pow(s3p, (p - 19) // 6, p) * B18 * inv(fac)) % p
    cnt["X2"] += (r["eps"] * t2) % p == X2
    cnt["nz1"] += t != 0
    cnt["nz2"] += t2 != 0
print(cnt)
