"""Steps 4-5: the congruences on the theta side and the assembled laws (15), (21), mod P | pi1  (w -> w1).
Per prime p = 1 mod 18 (from tp_cache.json; t_p, t'_p exact integers from Rosu's sums):
 T1  j!^3 pibar1 = -1                         (Stickelberger/Gauss, cubed)           ctl: = +1
 T2  A = C((p-1)/2,(p-1)/3) 4^((p-1)/3) (-1)^((p-1)/6) = (3/p) pibar1               ctl: A = pibar1
 T3  t^3 A^2 = pibar1 B^3/(81 s3)           (theta side, cube of (15))               ctl: s3 -> -s3
 T4  t'^3 A = -(3/p) pibar1 B'^3/(81 s3) /(...)  i.e.  t'^3 = -pibar1 B'^3/(81 s3)  (cube of (21))   ctl: sign
 T5  27 t t' = B B'                         (product, no cube roots)                ctl: -B B'
 T6  eps = (s3'/p)                                                                  ctl: (s3/p)
 T7  (15)  t = s3'^((p-10)/3) j! B                                                  ctl: s3 for s3'
 T8  (21)  eps t' = -s3'^((p-19)/6) B'/j!                                           ctl: no eps
 T9  N1: S_p = t^2 = s3'^((p-10)/3 * 2) j!^2 B^2  (RVZ third answer)
 T10 how (15),(21) follow: delta := t/X in mu3 ; with N1, delta^2=1, so delta=1. Count primes where (21) needs N2 (B9=0 mod p).
s3 = 2 w1 + 1 = sqrt(-3) at P;  s3' = -s3 = sqrt(-3) read mod pibar1."""
import json, math, os
from math import comb
from base import *
from common import legendre
cache = json.load(open(os.path.join(HERE, "tp_cache.json")))
C = {}
def add(k, ok, n=1):
    C.setdefault(k, [0, 0])
    C[k][0] += bool(ok); C[k][1] += n
for ps, r in sorted(cache.items(), key=lambda kv: int(kv[0])):
    p = int(ps); S = setup(p)
    c, d = S["pi1"]; w1 = S["w1"]
    inv = lambda x: pow(x, -1, p)
    pib = ((c - d) - d * w1) % p
    J = (p - 1) // 3; fac = math.factorial(J) % p
    A = comb((p - 1) // 2, J) * pow(4, J, p) * (-1) ** ((p - 1) // 6) % p
    s3 = (2 * w1 + 1) % p; s3p = (-s3) % p
    t, t2, B, Bp = r["t"] % p, r["t2"] % p, r["B9"], r["B18"]
    eps = r["eps"]
    add("T1 j!^3 pibar1 = -1", pow(fac, 3, p) * pib % p == p - 1); add("T1 ctl +1", pow(fac, 3, p) * pib % p == 1)
    add("T2 A = (3/p) pibar1", A == legendre(3, p) * pib % p); add("T2 ctl A = pibar1", A == pib)
    add("T2' A^2 = pibar1^2", A * A % p == pib * pib % p)
    if t:
        add("T3 t^3 A^2 = pibar1 B^3/(81 s3)  [t != 0]", pow(t, 3, p) * A * A % p == pib * pow(B, 3, p) * inv(81 * s3) % p)
        add("T3 ctl s3 -> -s3", pow(t, 3, p) * A * A % p == pib * pow(B, 3, p) * inv(81 * s3p) % p)
    else:
        add("T3 B = 0 when t = 0 [S_p=0]", B == 0)
    if t2:
        add("T4 t'^3 = -pibar1 B'^3/(81 s3)  [t' != 0]", pow(t2, 3, p) == (-pib * pow(Bp, 3, p) * inv(81 * s3)) % p)
        add("T4 ctl sign", pow(t2, 3, p) == (pib * pow(Bp, 3, p) * inv(81 * s3)) % p)
    else:
        add("T4 B' = 0 when t' = 0 [S'_p=0]", Bp == 0)
    add("T5 27 t t' = B B' (all p)", 27 * t * t2 % p == B * Bp % p)
    if t * t2 % p:
        add("T5 ctl 27 t t' = -B B' [t t' != 0]", 27 * t * t2 % p == (-B * Bp) % p)
    add("T6 eps = (s3'/p)", eps == legendre(s3p, p)); add("T6 ctl (s3/p)", eps == legendre(s3, p))
    X = pow(s3p, (p - 10) // 3, p) * fac * B % p
    X2 = (-pow(s3p, (p - 19) // 6, p) * Bp * inv(fac)) % p
    add("T7 (15) t = s3'^((p-10)/3) j! B", t == X)
    if t: add("T7 ctl s3 for s3' [t != 0]", t == pow(s3, (p - 10) // 3, p) * fac * B % p)
    add("T8 (21) eps t' = -s3'^((p-19)/6) B'/j!", eps * t2 % p == X2)
    if t2: add("T8 ctl no eps [t' != 0]", t2 % p == X2)
    if t: add("T9 N1: t^2 = X^2  [t != 0]", t * t % p == X * X % p)
    add("T10 delta=t/X: X != 0 => delta^3 = 1 (cube)", (X == 0) or pow(t * inv(X) % p, 3, p) == 1)
    add("T10 primes with B9 = 0 (21 then needs N2)", B == 0)
    add("T10 ... and B18 != 0 there", (B != 0) or Bp != 0)
for k, (a, n) in C.items():
    print(f"{k:55s} {a:4d} of {n:4d}")
print("primes:", len(cache), " largest", max(int(x) for x in cache))
