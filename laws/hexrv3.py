"""Law 36: the twisted square root of (32) for the twist by +p, at every prime p ≡ 1 mod 4, as a ternary count.

With χ a quartic character mod p, θ½(z) = Σ_{n odd ≥ 1} e^(πin²z/4) and ζ₈ = e^(πi/4), the first sum of (35),

    T₁ = Σ χ(n² + 3) θ½((n + √−3)/p),   n ≡ 1 mod 8, n mod 8p,

gives J(p) − 2K(p), the count of (29) for L(E^(p), 1):

    (36) T₁ + ζ₈ √p θ½(p√−3) = σ · χ(2) · ζ₈^(2/p) · (√3/8) θ₂(√−3) · √c₂ · S(χ) G(χ) (J(p) − 2K(p)),
         σ = (μ*/3)·(−1)^⌊μ₁μ₂/4⌋·ρ

with θ₂(z) = Σ_k e^(πi(k + ½)²z) = 2θ½(z), G(χ) the Gauss sum, c₂ = 3 at p ≡ 1 mod 8 and 1 at p ≡ 5 mod 8 as in
(29), and S(χ), μ = μ₁ + μ₂i, μ*, ρ as in (32): S(χ) = 2, 1 − i, 2i, 1 + i as χ(3) = 1, i, −1, −i; μ* is μ₁ if 3 ∤ μ₁
and μ₂ otherwise; ρ = 1 at p ≡ 1 mod 8 and (−1)^⌊k/2⌋ at p ≡ 5 mod 8, where χ(3) = i^k. σ is the sign of (32), so
(36) and (32) share it. (2/p) = ±1 is the Legendre symbol. √p θ½(p√−3) is below 10⁻⁸·√p from p = 17 on.

χ is (·/μ)₄ for each primary Gaussian prime μ of norm p (μ₁ odd, μ₂ even, μ₁ + μ₂ ≡ 1 mod 4), so
χ(x) ≡ x^((p−1)/4) with i ≡ −μ₁/μ₂ mod μ.

The script checks the line and its sign at every prime p ≡ 1 mod 4 below --max, at both χ, in floating point, and to
40 digits with mpmath at every such p ≤ --digits.

Controls: without χ(2); ζ₈ for ζ₈^(2/p); without √c₂; 2 for S(χ); θ₄(√−3) for θ₂(√−3); σ without ρ; without
√p θ½(p√−3); I(p) − J(p) for J(p) − 2K(p).

usage: uv run --with numpy --with mpmath python laws/hexrv3.py [--max 100000] [--digits 113] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import mpmath as mp
import numpy as np

from common import isprime
from hexrv import j3, primary
from hexrv2 import SVAL, thetas
from hexsign_count import count

S3 = math.sqrt(3)
Z8 = np.exp(1j * np.pi / 4)                                             # ζ₈
TH2 = sum(math.exp(-math.pi * S3 * (k + 0.5) ** 2) for k in range(-20, 20))   # θ₂(√−3)
TH4 = sum((-1) ** k * math.exp(-math.pi * S3 * k * k) for k in range(-20, 21))   # θ₄(√−3)


def sigma(p, a, b, chi3):
    """σ of (36), the sign of (32), and σ without ρ"""
    k = [1, 1j, -1, -1j].index(chi3)
    rho = 1 if p % 8 == 1 else (-1) ** (k // 2)
    base = j3(a if a % 3 else b) * (-1) ** (a * b // 4 % 2)
    return base * rho, base


def tally(p):
    c = Counter()
    cls = 1 if p % 12 == 1 else 5
    t = count(p, 4, 9) - 2 * count(p, 9, 16)
    t1 = count(p, 1, 36) - count(p, 4, 9)
    c2 = 3 if p % 8 == 1 else 1
    z = Z8 if p % 8 == 1 else np.conj(Z8)                               # ζ₈^(2/p)
    n, V1, _ = thetas(p)
    corr = Z8 * math.sqrt(p) * sum(math.exp(-math.pi * S3 * p * m * m / 4) for m in range(1, 41, 2))
    for a, b in primary(p):
        r = -a * pow(b, -1, p) % p                                      # i mod μ
        root = {1: 1, r: 1j, p - 1: -1, p - r: -1j}
        chi = np.array([0] + [root[pow(x, (p - 1) // 4, p)] for x in range(1, p)])
        G = np.sum(chi[1:] * np.exp(2j * np.pi * np.arange(1, p) / p))
        lhs = np.sum(chi[(n * n + 3) % p] * V1) + corr
        chi3, chi2 = complex(chi[3 % p]), complex(chi[2])
        sg, no_rho = sigma(p, a, b, chi3)
        S = SVAL[chi3]
        unit = S3 / 8 * TH2 * G

        def fits(x, y, tt=t):
            return abs(x - y) < 1e-8 * abs(G) * max(abs(tt), 1)

        rhs = sg * chi2 * z * unit * math.sqrt(c2) * S * t
        c[cls] += 1
        c[cls, "zero"] += t == 0
        c[cls, "law"] += fits(lhs, rhs)
        c[cls, "chi2"] += fits(lhs, rhs / chi2)
        c[cls, "z8"] += fits(lhs, rhs / z * Z8)
        c[cls, "c2"] += fits(lhs, rhs / math.sqrt(c2))
        c[cls, "S"] += fits(lhs, rhs / S * 2)
        c[cls, "th4"] += fits(lhs, rhs / TH2 * TH4)
        c[cls, "rho"] += fits(lhs, rhs / sg * no_rho)
        c[cls, "bare"] += fits(lhs - corr, rhs)
        c[cls, "t1"] += (t != 0 or t1 != 0) and fits(lhs, rhs / t * t1 if t else sg * chi2 * z * unit
                                                       * math.sqrt(c2) * S * t1, t1)
    return c


def exact(p):
    """|lhs − rhs| of (36) to 40 digits at both χ, and the error without √p θ½(p√−3)"""
    mp.mp.dps = 40
    s3 = mp.sqrt(3)
    ii = mp.mpc(0, 1)
    z8 = mp.exp(ii * mp.pi / 4)

    def h(z, top):
        return mp.fsum(mp.exp(ii * mp.pi * m * m * z / 4) for m in range(1, top, 2))

    t = count(p, 4, 9) - 2 * count(p, 9, 16)
    c2 = 3 if p % 8 == 1 else 1
    corr = z8 * mp.sqrt(p) * h(p * ii * s3, 41)
    th2 = mp.jtheta(2, 0, mp.exp(-mp.pi * s3))
    top = int(12 * math.sqrt(p)) + 5                                    # e^(−π√3 m²/(4p)) < 10⁻⁴² past m = 12√p
    out = []
    for a, b in primary(p):
        r = -a * pow(b, -1, p) % p
        root = {1: 1, r: 1j, p - 1: -1, p - r: -1j}
        chi = [0] + [root[pow(x, (p - 1) // 4, p)] for x in range(1, p)]
        G = mp.fsum(chi[x] * mp.exp(2j * mp.pi * x / p) for x in range(1, p))
        T1 = mp.fsum(chi[(n * n + 3) % p] * h((n + ii * s3) / p, top) for n in range(1, 8 * p, 8))
        chi3 = complex(chi[3 % p])
        z = z8 if p % 8 == 1 else 1 / z8
        rhs = sigma(p, a, b, chi3)[0] * chi[2] * z * s3 / 8 * th2 * mp.sqrt(c2) * SVAL[chi3] * G * t
        out.append((abs(T1 + corr - rhs), abs(T1 - rhs)))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=100000)
    ap.add_argument("--digits", type=int, default=113)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    ps = [p for p in range(5, args.max, 4) if isprime(p)]
    with multiprocessing.Pool(args.jobs) as pool:
        c = sum(pool.map(tally, ps, chunksize=4), Counter())
        small = [p for p in ps if p <= args.digits]
        rows = [x for out in pool.map(exact, small, chunksize=1) for x in out]
    print(f"# primes p ≡ 1 mod 4 below {args.max:,}, both χ: (36) T₁ + ζ₈·√p·θ½(p√−3) = "
          f"σ·χ(2)·ζ₈^(2/p)·(√3/8)·θ₂(√−3)·√c₂·S(χ)·G(χ)·(J(p) − 2K(p)), σ = (μ*/3)·(−1)^⌊μ₁μ₂/4⌋·ρ")
    for k in (1, 5):
        print(f"p ≡ {k} mod 12: {c[k, 'law']} of {c[k]} (p, χ), J(p) = 2K(p) at {c[k, 'zero']}; without χ(2) "
              f"(control) at {c[k, 'chi2']}; ζ₈ for ζ₈^(2/p) (control) at {c[k, 'z8']}; without √c₂ (control) at "
              f"{c[k, 'c2']}; 2 for S(χ) (control) at {c[k, 'S']}; θ₄(√−3) for θ₂(√−3) (control) at {c[k, 'th4']}; "
              f"σ without ρ (control) at {c[k, 'rho']}; without √p·θ½(p√−3) (control) at {c[k, 'bare']}; "
              f"I(p) − J(p) for J(p) − 2K(p) (control) at {c[k, 't1']}")
    print(f"to 40 digits at the {len(small)} primes p ≡ 1 mod 4 up to {args.digits}, both χ: |lhs − rhs| at most "
          f"{mp.nstr(max(r[0] for r in rows), 3)} at {len(rows)} (p, χ); without √p·θ½(p√−3) (control) off by more "
          f"than 10⁻³⁵ at {sum(r[1] > 1e-35 for r in rows)}")


if __name__ == "__main__":
    main()
