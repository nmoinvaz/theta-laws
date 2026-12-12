"""Law 28: M_p and M′_p of laws (9) and (10), with their signs, as differences of ternary counts.

For p ≡ 1 mod 12 prime let i ≡ ((p − 1)/2)! mod p, and write p = h² + 3v² with h ≡ 1 mod 3, v signed so that
q = (h + v√−3) as in (27). Count (x, y, z) ∈ Z³ with

    J: p = x² + 4y² + 9z²    K: p = x² + 9y² + 16z²    J′: p = x² + 3y² + 6z²    K′: p = x² + 2y² + 9z²

    (28) M_p/√c₂ = δ·(J − 2K)/4, with δ = (6/p)₄ at p ≡ 1 mod 24 and δ = i·(6/p)₄ at p ≡ 13 mod 24
         M′_p = δ′·(J′ − 3K′)/8, with δ′ = −(2/p)·((h + v − 2iv)/p)·(−1)^((h−1)/2)
         θ(τ) = (√3/2)·√c₂·θ₄(√−3)·(2/q)₃·(3/p)₄·ι·(J − 2K)·Q_q, with ι = 1 at p ≡ 1 mod 24 and ι = i at p ≡ 13 mod 24
         θ(τ + ½) = ¼·θ₃(√−3)·(2/q)₃·δ′·(J′ − 3K′)·Q_q

(6/p)₄ = 6^((p−1)/4) mod p is ±1 at p ≡ 1 mod 24 and ±i at p ≡ 13 mod 24, so δ = ±1. So M_p = 0 ⇔ J = 2K and
M′_p = 0 ⇔ J′ = 3K′, and δ, δ′ give the signs whether M_p/√c₂ and M′_p are odd or even. Replacing q by q̄ negates v
and multiplies M′_p by (2/p), and δ′ with it. With (9) and (10), the first two lines give the last two, as
(2/𝔓)₁₂·(2/p)₄ = (2/𝔓)₁₂⁴ = (2/q)₃ when ζ₁₂ ≡ −iω; in the last two lines i is complex.

The script reads M_p as in (26), and M′_p at both q as in (27), and counts by summing over y and z. Below 3,000 it
computes θ(τ) and θ(τ + ½) and checks the last two lines directly. With --sample it checks that many random primes
from --min to --max, seed 1.

Controls: (3/p)₄ for (6/p)₄; x² + 4y² + 36z², of the same determinant 144, for x² + 9y² + 16z²; δ′ without
(−1)^((h−1)/2); x² + y² + 18z², of the same determinant 18, for x² + 2y² + 9z² in the zero test; ι = 1 throughout.

usage: uv run --with numpy --with mpmath python laws/hexsign_count.py [--max 150000] [--theta 3000] [--min 0]
       [--sample 0] [--jobs 1]
"""

import argparse
import math
import multiprocessing
import random
from collections import Counter

import numpy as np

from common import isprime
from hexagon import S3, T3, T4, W, half_product, omega_mod, prime_over, theta
from hexsign import bval, mvalue, prodmod
from hexsign_twist import hv_of, mprime


def count(p, b, c):
    """#{(x, y, z) ∈ Z³: x² + b·y² + c·z² = p}"""
    y = np.arange(-math.isqrt(p // b), math.isqrt(p // b) + 1)
    z = np.arange(-math.isqrt(p // c), math.isqrt(p // c) + 1)
    r = p - b * y[:, None] ** 2 - c * z[None, :] ** 2
    r = r[r >= 0]
    s = np.rint(np.sqrt(r)).astype(np.int64)
    ok = s * s == r
    return int(np.where(s[ok] == 0, 1, 2).sum())


def eps(p, n, i):
    """(n/p)₄, times i at p ≡ 13 mod 24, as ±1; None when that is not ±1"""
    e = pow(n, (p - 1) // 4, p)
    if p % 24 == 13:
        e = e * i % p
    return {1: 1, p - 1: -1}.get(e)


def leg(z, p):
    return 1 if pow(z % p, (p - 1) // 2, p) == 1 else -1


def cubic(p, q):
    """(2/q)₃ as a complex cube root of unity"""
    w = omega_mod(q, p)
    return W ** [1, w, w * w % p].index(pow(2, (p - 1) // 3, p))


def tally(p, theta_max):
    """the counters of main at one prime p"""
    c = Counter()
    i = prodmod(1, (p - 1) // 2, p)
    M, err, _ = mvalue(p, i)
    J, K, Kc = count(p, 4, 9), count(p, 9, 16), count(p, 4, 36)
    c["n"] += 1
    c["int"] += err < 1e-4
    c["zero"] += M == 0
    c["z"] += (M == 0) == (J == 2 * K)
    c["law"] += 4 * M == eps(p, 6, i) * (J - 2 * K)
    e3 = eps(p, 3, i)
    c["c3"] += e3 is not None and 4 * M == e3 * (J - 2 * K)
    c["cb"] += 4 * M == eps(p, 6, i) * (J - 2 * Kc)
    J2, K2, K2c = count(p, 3, 6), count(p, 2, 9), count(p, 1, 18)
    b0 = bval(p)
    if p < theta_max:
        q = prime_over(p, b0)
        Q = half_product(p, q)
        c2 = 3 if p % 8 == 1 else 1
        base = S3 / 2 * math.sqrt(c2) * T4 * cubic(p, q) * eps(p, 3, 1) * (J - 2 * K) * Q
        io = 1 if p % 24 == 1 else 1j
        th = theta(p, b0)
        c["tn"] += 1
        c["t1"] += abs(th - base * io) < 1e-6 * abs(T4 * Q)
        c["t1c"] += abs(th - base) < 1e-6 * abs(T4 * Q)
    for b in (b0, 2 * p * p - b0):                                  # q and q̄
        Mp, err, q = mprime(p, b)
        h, v = hv_of(q)
        hm = 1 if h % 4 == 1 else -1
        e2 = -leg(2, p) * leg(h + v - 2 * i * v, p) * hm
        c["rows"] += 1
        c["int2"] += err < 1e-4
        c["zero2"] += Mp == 0
        c["z2"] += (Mp == 0) == (J2 == 3 * K2)
        c["law2"] += 8 * Mp == e2 * (J2 - 3 * K2)
        c["ch"] += 8 * Mp == e2 * hm * (J2 - 3 * K2)
        c["ck"] += (Mp == 0) == (J2 == 3 * K2c)
        if p < theta_max:
            Q = half_product(p, q)
            c["tr"] += 1
            rhs = T3 * cubic(p, q) * e2 * (J2 - 3 * K2) * Q / 4
            c["t2"] += abs(theta(p, b, half=True) - rhs) < 1e-6 * abs(T3 * Q)
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=150000)
    ap.add_argument("--theta", type=int, default=3000)
    ap.add_argument("--min", type=int, default=0)
    ap.add_argument("--sample", type=int, default=0, help="check this many random primes from [min, max)")
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    ps = [p for p in range(13, args.max, 12) if p >= args.min and isprime(p)]
    if args.sample:
        ps = sorted(random.Random(1).sample(ps, args.sample))
    with multiprocessing.Pool(args.jobs) as pool:
        c = sum(pool.starmap(tally, [(p, args.theta) for p in ps], chunksize=1), Counter())
    where = f"from {args.min:,} to {args.max:,}" if args.min else f"below {args.max:,}"
    if args.sample:
        where = f"{args.sample:,} random primes p ≡ 1 mod 12 " + where + ", seed 1"
    else:
        where = "primes p ≡ 1 mod 12 " + where
    print(f"# {where}: {c['n']}; M_p/√c₂ an integer at {c['int']}; "
          f"M_p = 0 at {c['zero']}; M′_p at both q: {c['rows']}, an integer at {c['int2']}, zero at {c['zero2']}")
    print(f"(28) M_p = 0 ⇔ J = 2K at {c['z']} of {c['n']}")
    print(f"(28) M_p/√c₂ = δ·(J − 2K)/4 at {c['law']} of {c['n']}; with (3/p)₄ for (6/p)₄ (control) at {c['c3']}; "
          f"with x² + 4y² + 36z² for x² + 9y² + 16z² (control) at {c['cb']}")
    print(f"(28) M′_p = 0 ⇔ J′ = 3K′ at {c['z2']} of {c['rows']}; with x² + y² + 18z² for x² + 2y² + 9z² "
          f"(control) at {c['ck']}")
    print(f"(28) M′_p = δ′·(J′ − 3K′)/8 at {c['law2']} of {c['rows']}; without (−1)^((h−1)/2) (control) at {c['ch']}")
    if c["tn"]:                                                         # none when --min is above --theta
        print(f"(28) θ(τ) = (√3/2)·√c₂·θ₄(√−3)·(2/q)₃·(3/p)₄·ι·(J − 2K)·Q_q at {c['t1']} of the {c['tn']} primes "
              f"below {args.theta:,}; with ι = 1 (control) at {c['t1c']}")
        print(f"(28) θ(τ + ½) = ¼·θ₃(√−3)·(2/q)₃·δ′·(J′ − 3K′)·Q_q at {c['t2']} of the {c['tr']} (p, q) below "
              f"{args.theta:,}")


if __name__ == "__main__":
    main()
