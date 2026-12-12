"""Law 32: Rodriguez Villegas's twisted square root over Q(√−3), at every prime p ≡ 1 mod 4, as a ternary count.

RVZ §8 gives the square root B(1, p) of the twist by (·/p) of a Hecke L-series of Q(√−7) as a sum over n of a quartic
character χ mod p times θ½ at the points (n + √−7)/(2p). The same sum over Q(√−3), with 3 for 7, is

    B₃(1, p) = [Σ χ(n² + 3) θ½((n + √−3)/(2p)) + √p θ½(p z₃)] / (S(χ) G(χ) θ½(z₃)),   n ≡ 1 mod 16, n mod 16p,

with θ½(z) = Σ_{n odd ≥ 1} e^(πin²z/4), z₃ = (1 + √−3)/2, G(χ) the Gauss sum, and S(χ) = 2, 1 − i, 2i or 1 + i as
χ(3) = 1, i, −1 or −i. Then

    (32) B₃(1, p) = ±(I(p) − J(p))/4,   ± = (μ*/3)·(−1)^⌊μ₁μ₂/4⌋·ρ

with I(p) and J(p) the counts of p = x² + y² + 36z² and p = x² + 4y² + 9z². By (29), B₃(1, p)² gives L(E^(−p), 1)
up to the constant there. The points (n + √−3)/(2p) exist at every p, so the line holds at p ≡ 5 mod 12, where p is
inert in Q(√−3) and the CM points of (9) do not exist, as well as at p ≡ 1 mod 12. At p ≡ 5 mod 12
B₃(1, p) is the same at both quartic characters; at p ≡ 1 mod 12 the one at χ̄ is χ(3) = ±1 times the one at
χ. The sign is a function of μ = μ₁ + μ₂i with χ = (·/μ)₄ at every p: μ* is μ₁ if 3 ∤ μ₁ and μ₂ otherwise, ρ = 1
at p ≡ 1 mod 8, and ρ = (−1)^⌊k/2⌋ at p ≡ 5 mod 8, where χ(3) = i^k. At p ≡ 1 mod 12 this is
−((μ₁ − μ₂)/3)·(−1)^[12 | μ₂]·(−1)^⌊μ₁μ₂/4⌋, by quartic reciprocity for χ(3).

χ is (·/μ)₄ for each primary Gaussian prime μ = μ₁ + μ₂i of norm p (μ₁ odd, μ₂ even, μ₁ + μ₂ ≡ 1 mod 4), so
χ(x) ≡ x^((p−1)/4) with i ≡ −μ₁/μ₂ mod μ.

The script checks the line and its sign at every prime p ≡ 1 mod 4 below --max, at both χ.

Controls: the sign without ρ, and with (μ₂/3) for (μ*/3); S(χ) = 1 − i throughout; without √p θ½(p z₃), which
is below 10⁻⁸ of the sum from p = 29 on, so this control fails only at the smallest p; J(p) − 2K(p) for I(p) − J(p).

usage: uv run --with numpy --with mpmath python laws/hexrv.py [--max 20000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter

import numpy as np

from common import isprime
from hexsign_count import count

S3 = math.sqrt(3)


def half(z, top=2000):
    """θ½(z) = Σ_{n odd ≥ 1} e^(πin²z/4)"""
    n = np.arange(1, top, 2).astype(float)
    return complex(np.sum(np.exp(1j * np.pi * n * n * z / 4)))


Z3 = (1 + 1j * S3) / 2
H3 = half(Z3)


def primary(p):
    """the two primary μ = a + bi of norm p: a odd, b even, a + b ≡ 1 mod 4, one per conjugate pair"""
    a = next(a for a in range(1, math.isqrt(p) + 1, 2) if math.isqrt(p - a * a) ** 2 == p - a * a)
    b = math.isqrt(p - a * a)
    return [(sa * a, sb * b) for sa, sb in itertools.product((1, -1), repeat=2) if (sa * a + sb * b) % 4 == 1]


def trace(p, a, b):
    """(Σ, the correction √p θ½(p z₃), S(χ), G(χ)) for χ = (·/μ)₄, μ = a + bi"""
    r = -a * pow(b, -1, p) % p                                          # i mod μ
    root = {1: 1, r: 1j, p - 1: -1, p - r: -1j}
    chi = np.array([0] + [root[pow(x, (p - 1) // 4, p)] for x in range(1, p)])
    G = np.sum(chi[1:] * np.exp(2j * np.pi * np.arange(1, p) / p))
    n = np.arange(1, 16 * p, 16, dtype=np.int64)
    kmax = int(math.sqrt(60 * p)) | 1
    k = np.arange(1, kmax + 1, 2, dtype=np.int64)
    ph = np.outer(n, k * k) % (16 * p)                                  # πi k² n/(8p) = 2πi·ph/(16p)
    vals = (np.exp(2j * np.pi * ph / (16 * p)) * np.exp(-np.pi * S3 * k.astype(float) ** 2 / (8 * p))).sum(axis=1)
    sigma = np.sum(chi[(n * n + 3) % p] * vals)
    S = {1: 2, 1j: 1 - 1j, -1: 2j, -1j: 1 + 1j}[chi[3 % p]]
    return complex(sigma), math.sqrt(p) * half(p * Z3), S, complex(G)


def j3(x):
    return (0, 1, -1)[x % 3]


def tally(p):
    """the counters of main at one prime p"""
    c = Counter()
    cls = "1" if p % 12 == 1 else "5"
    A = count(p, 1, 36) - count(p, 4, 9)
    D = count(p, 4, 9) - 2 * count(p, 9, 16)
    vals, chi3 = [], None
    for a, b in primary(p):
        sigma, corr, S, G = trace(p, a, b)
        B = (sigma + corr) / (S * G * H3)
        vals.append(round(B.real))
        chi3 = {2: 1, 1 - 1j: 1j, 2j: -1, 1 + 1j: -1j}[S]
        fits = lambda x, t: abs(x.imag) < 1e-6 and abs(abs(x.real) - abs(t) / 4) < 1e-6   # noqa: E731
        c[cls] += 1
        c[cls, "zero"] += A == 0
        c[cls, "law"] += fits(B, A)
        c[cls, "cS"] += fits((sigma + corr) / ((1 - 1j) * G * H3), A)
        c[cls, "cc"] += fits(sigma / (S * G * H3), A)
        c[cls, "cD"] += (A != 0 or D != 0) and fits(B, D)
        if A:
            k = [1, 1j, -1, -1j].index(chi3)
            rho = 1 if p % 8 == 1 else (-1) ** (k // 2)
            base = (-1) ** (a * b // 4 % 2)
            star = a if a % 3 else b
            c["sign", p % 24] += 1
            c["sign law", p % 24] += round(B.real) * 4 == A * j3(star) * base * rho
            c["sign rho"] += round(B.real) * 4 == A * j3(star) * base
            c["sign mu2"] += round(B.real) * 4 == A * j3(b) * base * rho
    c[cls, "same"] += vals[1] == (chi3 if cls == "1" else 1) * vals[0]
    c[cls, "primes"] += 1
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    ps = [p for p in range(5, args.max, 4) if isprime(p)]
    with multiprocessing.Pool(args.jobs) as pool:
        c = sum(pool.map(tally, ps, chunksize=1), Counter())
    n = sum(c["sign", r] for r in (1, 5, 13, 17))
    law = sum(c["sign law", r] for r in (1, 5, 13, 17))
    print(f"# primes p ≡ 1 mod 4 below {args.max:,}, both quartic characters")
    print(f"(32) sign (μ*/3)·(−1)^⌊μ₁μ₂/4⌋·ρ at {law} of {n} (p, χ) with I(p) ≠ J(p); by p mod 24: "
          + ", ".join(f"{r}: {c['sign law', r]} of {c['sign', r]}" for r in (1, 5, 13, 17))
          + f"; without ρ (control) at {c['sign rho']}; (μ₂/3) for (μ*/3) (control) at {c['sign mu2']}")
    for cls in ("1", "5"):
        print(f"(32) p ≡ {cls} mod 12: B₃(1, p) = ±(I(p) − J(p))/4 at {c[cls, 'law']} of {c[cls]} (p, χ), "
              f"I(p) = J(p) at {c[cls, 'zero']}; B₃ at χ̄ = {'χ(3)' if cls == '1' else '1'} times "
              f"B₃ at χ at {c[cls, 'same']} of {c[cls, 'primes']} p; "
              f"S(χ) = 1 − i (control) at {c[cls, 'cS']}; without √p θ½(p z₃) (control) at {c[cls, 'cc']}; "
              f"J(p) − 2K(p) for I(p) − J(p) (control) at {c[cls, 'cD']}")


if __name__ == "__main__":
    main()
