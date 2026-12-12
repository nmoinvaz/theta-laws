"""Step 6: the lines of (15) and (21) mod p². 𝔓 | π_1, ω ↦ w~1 (the cube root of 1 mod p² over w1),
ρ = π̄_1(w~1). The theta side mod p² uses E_{p(p−1)} ≡ E_{p−1}^p ≡ 1 mod p² as weight repair, with value
E_{p(p−1)}(E, ω_0) ≡ ((3/p) ρ)^p:
  C1  t³ = ρ^(1−2p) B~³ / (81 s~3), B~ = B_{p(p−1)/9}
  C2  t'³ = −ρ^(2−p) B~'³ / (81 s~3), B~' = B_{p(p−1)/18}
  C3  27 t t' = ρ^(1−p) B~ B~'
  GK  Γ_p(2/3)³ ρ = 1 mod p² (Gross–Koblitz with g³ = −p π̄_1)
  L15 t = −Γ_p(2/3) s3'^((p(p−1)−9)/3) B~ ρ^(2(p−1)²/3)
  L21 ε t' = −s3'^((p(p−1)−18)/6) B~' ρ^((p−1)²/3) / (−Γ_p(2/3))
Controls: exponents changed, j! for −Γ_p(2/3), ρ ↦ 1."""

import json
import math
import os
import sys
import numpy as np
from base import HERE, setup

cache = json.load(open(os.path.join(HERE, "values.json")))
PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 200


def rvz_b_mod(n, M, k3=1):
    """a_{3n}(0) mod M; same recursion as laws/cubic.rvz_b but modulus M"""
    L = 3 * n + 4
    p0, p1 = np.zeros(L, np.int64), np.zeros(L, np.int64)
    p1[0] = 1
    j = np.arange(1, L, dtype=np.int64)
    for m in range(1, 3 * n + 1):
        d = j * p1[1:] % M
        q = np.zeros(L, np.int64)
        q[: L - 1] -= d
        q[3:] += 8 * d[: L - 3]
        q[2:] -= (16 * (m - 1) + 3) % M * p1[: L - 2] % M
        q[1:] -= 4 * (m - 1) * (2 * m - 3) % M * p0[: L - 1] % M
        p0, p1 = p1, q % M
    return int(p1[0])


def gamma_p_23(p):
    M = p * p
    N = (p * p + 2) // 3
    pr = 1
    for j in range(1, N):
        if j % p:
            pr = pr * j % M
    return (-1) ** N * pr % M


C = {}


def add(k, ok):
    C.setdefault(k, [0, 0])
    C[k][0] += bool(ok)
    C[k][1] += 1


for ps, r in sorted(cache.items(), key=lambda kv: int(kv[0])):
    p = int(ps)
    if p > PMAX:
        continue
    M = p * p
    S = setup(p)
    c, d = S["pi1"]
    w1 = S["w1"]
    # Hensel lift of w1 to a root of x^2+x+1 mod p^2
    wt = w1
    wt = (wt - (wt * wt + wt + 1) * pow(2 * wt + 1, -1, M)) % M
    assert (wt * wt + wt + 1) % M == 0 and wt % p == w1
    rho = ((c - d) - d * wt) % M
    s3 = (2 * wt + 1) % M
    s3p = (-s3) % M
    G = gamma_p_23(p)

    def inv(x):
        return pow(x, -1, M)

    t, t2, eps = r["t"] % M, r["t2"] % M, r["eps"]
    n1 = p * (p - 1) // 9  # B_{n1} = a_{3 n1}(0): index (p(p-1)/9)
    n2 = p * (p - 1) // 18
    B1 = rvz_b_mod(n1, M)
    B2 = rvz_b_mod(n2, M)
    add("GK Gamma_p(2/3)^3 rho = 1 mod p^2", pow(G, 3, M) * rho % M == 1)
    add(
        "GK ctl j!^3 rho = -1 mod p^2 (should fail mod p^2)",
        (pow(math.factorial((p - 1) // 3) % M, 3, M) * rho + 1) % M == 0,
    )
    add("C3 27 t t' = rho^(1-p) B B'  (mod p^2)", 27 * t * t2 % M == pow(rho, 1 - p, M) * B1 * B2 % M)
    inf = pow(rho, p - 1, M) != 1
    if inf and 27 * t * t2 % M:
        add("C3 ctl exponent 1-2p  [rho^(p-1)!=1, t t' !=0]", 27 * t * t2 % M == pow(rho, 1 - 2 * p, M) * B1 * B2 % M)
    if t % p:
        add(
            "C1 t^3 = rho^(1-2p) B^3/(81 s3)", pow(t, 3, M) == pow(rho, 1 - 2 * p, M) * pow(B1, 3, M) * inv(81 * s3) % M
        )
        add("C1 ctl exponent 1-p", pow(t, 3, M) == pow(rho, 1 - p, M) * pow(B1, 3, M) * inv(81 * s3) % M)
    if t2 % p:
        add(
            "C2 t'^3 = -rho^(2-p) B'^3/(81 s3)",
            pow(t2, 3, M) == (-pow(rho, 2 - p, M) * pow(B2, 3, M) * inv(81 * s3)) % M,
        )
        add("C2 ctl exponent 2-2p", pow(t2, 3, M) == (-pow(rho, 2 - 2 * p, M) * pow(B2, 3, M) * inv(81 * s3)) % M)
    L15 = (-G * pow(s3p, (p * (p - 1) - 9) // 3, M) * B1 * pow(rho, 2 * (p - 1) ** 2 // 3, M)) % M
    add("L15 (15) mod p^2", t == L15)
    if inf and t:
        add("L15 ctl rho -> 1  [rho^(p-1)!=1, t!=0]", t == (-G * pow(s3p, (p * (p - 1) - 9) // 3, M) * B1) % M)
    if t % p:
        add(
            "L15 ctl j! for -Gamma_p [t!=0]",
            t
            == (
                math.factorial((p - 1) // 3)
                * pow(s3p, (p * (p - 1) - 9) // 3, M)
                * B1
                * pow(rho, 2 * (p - 1) ** 2 // 3, M)
            )
            % M,
        )
    L21 = (-pow(s3p, (p * (p - 1) - 18) // 6, M) * B2 * pow(rho, (p - 1) ** 2 // 3, M) * inv(-G)) % M
    add("L21 (21) mod p^2", eps * t2 % M == L21)
    if t2 % p:
        add("L21 ctl no eps [t'!=0]", t2 == L21)
        add(
            "L21 ctl exponent of rho -(p-1)^2/6.. -> 2(p-1)^2/3",
            eps * t2 % M
            == (-pow(s3p, (p * (p - 1) - 18) // 6, M) * B2 * pow(rho, 2 * (p - 1) ** 2 // 3, M) * inv(-G)) % M,
        )
    print(p, flush=True)
for k, (a, n) in C.items():
    print(f"{k:60s} {a:3d} of {n:3d}")
