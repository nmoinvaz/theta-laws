"""Law 62: the sign of (57) and (60) where φ(n) ≡ 2 mod 4, by a character of (O_K/4)^×.

In the setting of (61), let φ(n) ≡ 2 mod 4. Then n = 4 or n = 2ℓ^a with ℓ ≡ 3 mod 4 prime, 𝔭 is split, and
p ≡ 5 mod 8 at n = 4 and p ≡ 3 mod 4 otherwise. (π̄_𝔭/π_𝔭)^(φ(n)/4) needs a square root, and the 2-adic class of π_𝔭
picks it. Let π = π_𝔭 = A + B z_d. Then π³ ≡ ±1 mod 4 at p ≡ 1 mod 4 and π³ ≡ ±√−d mod 4 at p ≡ 3 mod 4, for d ≠ 2,
and let

    μ(π) = −(−d/2) π³ mod 4          at p ≡ 1 mod 4,
    μ(π) = (−d/2) π³/√−d mod 4       at p ≡ 3 mod 4,
    μ(π) = (−1)^((B − 1)/2)          at d = 2, π = A + B√−2,

with (−d/2) the Kronecker symbol: +1 at d = 7, where 2 splits, and −1 at d = 11, …, 163, where 2 is inert. Then
μ(−π) = −μ(π). With V_e as in (61),

    Ñ = μ(π) (i π̄/√p)^(φ(n)/2) Π_e V_e

does not depend on the generator, is an integer, ±N, and

    (62) Ñ ≡ (√−d)^(−Σ_e k_e/2) Π_e e_(k_e)   (mod 𝔭)

with √−d ≡ 2r − 1 mod 𝔭 where z_d ≡ r, and √−2 ≡ r at d = 2. Σ_e k_e ≡ 0 mod 4 at p ≡ 3 mod 4, where the right side
is (−d)^(−Σk_e/4) Π e_(k_e) as in (61). At n = 4 it is ≡ 2 mod 4, and the orientation of √−d mod 𝔭 matters. With
(61), this gives the sign of (57) and (60) at every split p and every odd n ≥ 3 of φ(n) even, that is, every order
but n = 2, which is (53). The class of π³ mod 4 is the one that decides the 2-adic level in (58).

The script computes V_e as in (57) and (60), in double precision.

Controls: −R for R; μ = 1, the form of (61); μ without the factor (−d/2).

usage: uv run --with numpy --with sympy python laws/heegner9.py [--max 4000] [--phi 10] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

from common import isprime
from heegner import eis
from heegner3 import FIELDS, eta2, field, gen, roots
from heegner4 import lval, primroot
from heegner7 import phi


def orders(p, top_phi):
    """n with (p − 1)/n odd and at least 3, φ(n) ≡ 2 mod 4, φ(n) ≤ top_phi"""
    return [n for n in range(3, 129) if (p - 1) % n == 0 and ((p - 1) // n) % 2 and (p - 1) // n > 1
            and phi(n) % 4 == 2 and phi(n) <= top_phi]


def mu(d, p, A, B, kron=True):
    """μ(A + B z_d), with or without the factor (−d/2)"""
    if d == 2:
        return 1 if B % 4 == 1 else -1
    _, b1, c, _ = field(d)
    a2, b2 = (A * A - c * B * B) % 4, (2 * A * B + b1 * B * B) % 4          # z² = b₁z − c
    a3, b3 = (a2 * A - c * b2 * B) % 4, (a2 * B + b2 * A + b1 * b2 * B) % 4
    if p % 4 == 1:
        s = -{(1, 0): 1, (3, 0): -1}[(a3, b3)]
    else:
        s = {(3, 2): 1, (1, 2): -1}[(a3, b3)]                            # √−d = 2z − 1 ≡ 3 + 2z mod 4
    return s * (1 if d % 8 == 7 or not kron else -1)


def job(job):
    d, p, n = job
    _, c4, c6 = FIELDS[d]
    es = [e for e in range(1, n) if math.gcd(e, n) == 1]
    g = primroot(p)
    ind = np.zeros(p, dtype=np.int64)
    x = 1
    for i in range(p - 1):
        ind[x] = i
        x = x * g % p
    r = (-roots(d, p)[0]) % p                                          # z_d ≡ r mod 𝔭
    P, err = 1 + 0j, 0.0
    for e in es:
        L, chk = lval(d, p, r, ind, e, n)
        P *= p ** 0.25 * L / (math.pi * eta2(d)) * (math.sqrt(2) if d == 2 else 1)
        err = max(err, chk / abs(L) if abs(L) > 1e-6 else chk)
    z, b1, c, D = field(d)
    A, B = gen(d, p, r)
    pi = A + B * complex(z)
    o = Counter()
    o["n"] += 1
    Y0 = P * (1j * pi.conjugate() / math.sqrt(p)) ** (phi(n) // 2)
    Nt = round((mu(d, p, A, B) * Y0).real)
    if abs(mu(d, p, A, B) * Y0 - Nt) > 0.01 or abs(Nt) * err > 0.01 or abs(Nt) > 2 ** 50:
        return d, n, o
    o["res"] += 1
    s = r if d == 2 else (2 * r - b1) % p                              # √−d mod 𝔭
    ks = [e * (p - 1) // n + 1 for e in es]
    R = 1
    for k in ks:
        R = R * eis(p, k, c4, c6) % p
    R = R * pow(pow(s, sum(ks) // 2, p), -1, p) % p
    o["+R"] += Nt % p == R
    o["−R"] += Nt % p == -R % p
    o["both"] += Nt % p == 0
    m1 = Nt * mu(d, p, A, B)                                            # Ñ with μ = 1
    o["μ = 1"] += m1 % p == R
    o["no (−d/2)"] += Nt * mu(d, p, A, B) * mu(d, p, A, B, False) % p == R
    o["positive"] += Nt > 0
    return d, n, o


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=4000)
    ap.add_argument("--phi", type=int, default=10)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    jobs = [(d, p, n) for d in FIELDS for p in range(11, args.max) if isprime(p) and p != d and roots(d, p)
            for n in orders(p, args.phi)]
    jobs.sort(key=lambda t: -t[1] * phi(t[2]))
    with multiprocessing.Pool(args.jobs) as pool:
        parts = pool.map(job, jobs, chunksize=2)
    print(f"# split p < {args.max:,}, orders n with φ(n) ≡ 2 mod 4, φ(n) ≤ {args.phi}; "
          f"Ñ = μ(π) (iπ̄/√p)^(φ(n)/2) Π_e V_e, R = (√−d)^(−Σk_e/2) Π_e e_(k_e) mod 𝔭")
    tot = Counter()
    for d in sorted(FIELDS):
        for n in sorted({x[1] for x in parts}):
            c = Counter()
            for dd, nn, o in parts:
                if (dd, nn) == (d, n):
                    c.update(o)
            if not c["n"]:
                continue
            tot.update(c)
            print(f"(62) d = {d}, n = {n}: {c['n']} p, Ñ within 0.01 of an integer at {c['res']}; Ñ ≡ +R at {c['+R']} "
                  f"of {c['res']}, −R at {c['−R']}, both at {c['both']}; controls μ = 1 at {c['μ = 1']}, μ without "
                  f"(−d/2) at {c['no (−d/2)']}; Ñ > 0 at {c['positive']}")
    print(f"(62) in all: Ñ ≡ +R at {tot['+R']} of {tot['res']} (d, p, n), −R at {tot['−R']}, both at {tot['both']}; "
          f"controls μ = 1 at {tot['μ = 1']}, μ without (−d/2) at {tot['no (−d/2)']}")


if __name__ == "__main__":
    main()
