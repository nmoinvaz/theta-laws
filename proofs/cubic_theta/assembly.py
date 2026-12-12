"""Steps 4 and 5 of the theta side of (15) and (21), at 𝔓 | π_1 (ω ↦ w1), per prime p ≡ 1 mod 18.
t_p, t'_p are the exact integers of values.json, from Rosu's sums. s3 = 2 w1 + 1 is √−3 at 𝔓, and s3' = −s3 is
√−3 read mod π̄_1. X and X' are the right sides of (15) and of the second line of (21).
  j!³ π̄_1 = −1 (Stickelberger, cubed)            control: +1
  A = E_{p−1}(E, dX/Y) = (3/p) π̄_1                control: A = π̄_1
  t³ A² = π̄_1 B³/(81 s3), the cube of (15)        control: s3 ↦ −s3
  t'³ = −π̄_1 B'³/(81 s3), the cube of (21)        control: opposite sign
  27 t t' = B B', the product                      control: −B B'
  ε = (s3'/p)                                      control: (s3/p)
  (15) and the second line of (21) as stated       controls: s3 for s3', no ε
  RVZ's congruence t² = X², and t/X a cube root of unity, so t/X = 1 where X ≠ 0"""

import json
import math
import os
from math import comb
from base import HERE, setup
from common import legendre

cache = json.load(open(os.path.join(HERE, "values.json")))
C = {}


def add(k, ok, n=1):
    C.setdefault(k, [0, 0])
    C[k][0] += bool(ok)
    C[k][1] += n


for ps, r in sorted(cache.items(), key=lambda kv: int(kv[0])):
    p = int(ps)
    S = setup(p)
    c, d = S["pi1"]
    w1 = S["w1"]

    def inv(x):
        return pow(x, -1, p)

    pib = ((c - d) - d * w1) % p
    J = (p - 1) // 3
    fac = math.factorial(J) % p
    A = comb((p - 1) // 2, J) * pow(4, J, p) * (-1) ** ((p - 1) // 6) % p
    s3 = (2 * w1 + 1) % p
    s3p = (-s3) % p
    t, t2, B, Bp = r["t"] % p, r["t2"] % p, r["B9"], r["B18"]
    eps = r["eps"]
    add("j!^3 pibar1 = -1", pow(fac, 3, p) * pib % p == p - 1)
    add("ctl +1", pow(fac, 3, p) * pib % p == 1)
    add("A = (3/p) pibar1", A == legendre(3, p) * pib % p)
    add("ctl A = pibar1", A == pib)
    add("A^2 = pibar1^2", A * A % p == pib * pib % p)
    if t:
        add(
            "t^3 A^2 = pibar1 B^3/(81 s3)  [t != 0]",
            pow(t, 3, p) * A * A % p == pib * pow(B, 3, p) * inv(81 * s3) % p,
        )
        add("ctl s3 -> -s3", pow(t, 3, p) * A * A % p == pib * pow(B, 3, p) * inv(81 * s3p) % p)
    else:
        add("B = 0 when t = 0 [S_p=0]", B == 0)
    if t2:
        add("t'^3 = -pibar1 B'^3/(81 s3)  [t' != 0]", pow(t2, 3, p) == (-pib * pow(Bp, 3, p) * inv(81 * s3)) % p)
        add("ctl sign", pow(t2, 3, p) == (pib * pow(Bp, 3, p) * inv(81 * s3)) % p)
    else:
        add("B' = 0 when t' = 0 [S'_p=0]", Bp == 0)
    add("27 t t' = B B' (all p)", 27 * t * t2 % p == B * Bp % p)
    if t * t2 % p:
        add("ctl 27 t t' = -B B' [t t' != 0]", 27 * t * t2 % p == (-B * Bp) % p)
    add("eps = (s3'/p)", eps == legendre(s3p, p))
    add("ctl (s3/p)", eps == legendre(s3, p))
    X = pow(s3p, (p - 10) // 3, p) * fac * B % p
    X2 = (-pow(s3p, (p - 19) // 6, p) * Bp * inv(fac)) % p
    add("(15) t = s3'^((p-10)/3) j! B", t == X)
    if t:
        add("ctl s3 for s3' [t != 0]", t == pow(s3, (p - 10) // 3, p) * fac * B % p)
    add("(21) eps t' = -s3'^((p-19)/6) B'/j!", eps * t2 % p == X2)
    if t2:
        add("ctl no eps [t' != 0]", t2 % p == X2)
    if t:
        add("RVZ: t^2 = X^2  [t != 0]", t * t % p == X * X % p)
    add("delta=t/X: X != 0 => delta^3 = 1 (cube)", (X == 0) or pow(t * inv(X) % p, 3, p) == 1)
    add("primes with B9 = 0 (where (21) rests on its square)", B == 0)
    add("... and B18 != 0 there", (B != 0) or Bp != 0)
for k, (a, n) in C.items():
    print(f"{k:55s} {a:4d} of {n:4d}")
print("primes:", len(cache), " largest", max(int(x) for x in cache))
