"""Law 35: the twisted square root of (32) for the twist by −2p, at every prime p ≡ 1 mod 4, as a ternary count.

With χ a quartic character mod p, θ½(z) = Σ_{n odd ≥ 1} e^(πin²z/4) and ζ₈ = e^(πi/4), the two sums

    T₁ = Σ χ(n² + 3) θ½((n + √−3)/p),   T₄ = Σ χ(n² + 3) θ½(4(n + √−3)/p),   n ≡ 1 mod 8, n mod 8p,

give I(2p) − J(2p), the count of (29) for L(E^(−2p), 1):

    (35) ζ₈⁻¹ T₁ − (√6 − √2) T₄ + √p c(p) = ε · (√6 − √2) θ₃(√−3) G(χ) (I(2p) − J(2p)) / (8 S(χ)),
         ε = (μ*/3)·(2/μ₁)·(2/p)·ρ·χ(3)

with c(p) = θ½(p√−3) − (√6 − √2) θ½(4p√−3), G(χ) the Gauss sum, θ₃(z) = Σ_k e^(πik²z), and S(χ),
μ = μ₁ + μ₂i, μ* and ρ as in (32): S(χ) = 2, 1 − i, 2i, 1 + i as χ(3) = 1, i, −1, −i; μ* is μ₁ if 3 ∤ μ₁ and μ₂
otherwise; ρ = 1 at p ≡ 1 mod 8 and (−1)^⌊k/2⌋ at p ≡ 5 mod 8, where χ(3) = i^k. ε is ±1 at p ≡ 1 mod 12
and ±i at p ≡ 5 mod 12. T₁ and T₄ are half the parts of Σ χ(n² + 3) θ₃((n + √−3)/(4p)) with m odd and
m ≡ 2 mod 4 in θ₃'s index m; the part with 4 | m does not enter. √p c(p) is below 10⁻⁸·√p from p = 17 on, and its
second term below 10⁻³⁵.

χ is (·/μ)₄ for each primary Gaussian prime μ of norm p (μ₁ odd, μ₂ even, μ₁ + μ₂ ≡ 1 mod 4), so
χ(x) ≡ x^((p−1)/4) with i ≡ −μ₁/μ₂ mod μ. (2/μ₁) is the Jacobi symbol, which depends on μ₁ mod 8.

The script checks the line and its sign at every prime p ≡ 1 mod 4 below --max, at both χ, in floating point, and to
40 digits with mpmath at every such p ≤ --digits.

Controls: ζ₈ for ζ₈⁻¹; √6 + √2 for √6 − √2; the sign without (2/μ₁), and without (2/p); 1/2 for 1/S(χ); without
√p c(p), and without its second term to 40 digits; I(p) − J(p) for I(2p) − J(2p).

usage: uv run --with numpy --with mpmath python laws/hexrv2.py [--max 100000] [--digits 113] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import mpmath as mp
import numpy as np

from common import isprime, jacobi
from hexrv import j3, primary
from hexsign_count import count

S3 = math.sqrt(3)
W4 = math.sqrt(6) - math.sqrt(2)
T3S = sum(math.exp(-math.pi * S3 * k * k) for k in range(-20, 21))      # θ₃(√−3)
Z8 = np.exp(-1j * np.pi / 4)                                            # ζ₈⁻¹
SVAL = {1: 2, 1j: 1 - 1j, -1: 2j, -1j: 1 + 1j}


def half_sqrt3(p):
    """√p c(p) = √p (θ½(p√−3) − (√6 − √2) θ½(4p√−3))"""
    return math.sqrt(p) * sum(math.exp(-math.pi * S3 * p * m * m / 4) - W4 * math.exp(-math.pi * S3 * p * m * m)
                              for m in range(1, 41, 2))


def sign(p, a, b, chi3):
    """ε of (35), and the two control signs without (2/μ₁) and without (2/p)"""
    k = [1, 1j, -1, -1j].index(chi3)
    rho = 1 if p % 8 == 1 else (-1) ** (k // 2)
    star = a if a % 3 else b
    two_p = 1 if p % 8 == 1 else -1
    base = j3(star) * rho * chi3
    return base * jacobi(2, abs(a)) * two_p, base * two_p, base * jacobi(2, abs(a))


def thetas(p):
    """θ½((n + √−3)/p) and θ½(4(n + √−3)/p) for n ≡ 1 mod 8, n mod 8p"""
    N = 8 * p
    m = np.arange(1, int(6 * math.sqrt(p)) + 4, 2, dtype=np.int64)    # e^(−π√3 m²/(4p)) < 10⁻¹⁷ past m = 6√p
    A1 = np.zeros(N, dtype=complex)
    A4 = np.zeros(N, dtype=complex)
    np.add.at(A1, m * m % N, np.exp(-np.pi * S3 * m.astype(float) ** 2 / (4 * p)))
    np.add.at(A4, 4 * m * m % N, np.exp(-np.pi * S3 * m.astype(float) ** 2 / p))
    n = np.arange(1, N, 8)
    return n, (np.fft.ifft(A1) * N)[n], (np.fft.ifft(A4) * N)[n]


def tally(p):
    c = Counter()
    cls = 1 if p % 12 == 1 else 5
    t = count(2 * p, 1, 36) - count(2 * p, 4, 9)
    t1 = count(p, 1, 36) - count(p, 4, 9)
    n, V1, V4 = thetas(p)
    corr = half_sqrt3(p)
    for a, b in primary(p):
        r = -a * pow(b, -1, p) % p                                      # i mod μ
        root = {1: 1, r: 1j, p - 1: -1, p - r: -1j}
        chi = np.array([0] + [root[pow(x, (p - 1) // 4, p)] for x in range(1, p)])
        G = np.sum(chi[1:] * np.exp(2j * np.pi * np.arange(1, p) / p))
        x = chi[(n * n + 3) % p]
        T1, T4 = np.sum(x * V1), np.sum(x * V4)
        chi3 = complex(chi[3 % p])
        eps, no_mu1, no_p = sign(p, a, b, chi3)
        S = SVAL[chi3]
        unit = W4 * T3S * G / 8
        tol = 1e-8 * abs(G) * max(abs(t), 1)
        fits = lambda lhs, rhs: abs(lhs - rhs) < tol                    # noqa: E731
        lhs = Z8 * T1 - W4 * T4 + corr
        c[cls] += 1
        c[cls, "zero"] += t == 0
        c[cls, "law"] += fits(lhs, eps * unit * t / S)
        c[cls, "z8"] += fits(np.conj(Z8) * T1 - W4 * T4 + corr, eps * unit * t / S)
        c[cls, "w4"] += fits(Z8 * T1 - (math.sqrt(6) + math.sqrt(2)) * T4 + corr, eps * unit * t / S)
        c[cls, "mu1"] += fits(lhs, no_mu1 * unit * t / S)
        c[cls, "2p"] += fits(lhs, no_p * unit * t / S)
        c[cls, "S"] += fits(lhs, eps * unit * t / 2)
        c[cls, "bare"] += fits(lhs - corr, eps * unit * t / S)
        c[cls, "t1"] += (t != 0 or t1 != 0) and abs(lhs - eps * unit * t1 / S) < 1e-8 * abs(G) * max(abs(t1), 1)
    return c


def exact(p):
    """|lhs − rhs| of (35) to 40 digits at both χ, and the error without √p c(p) and without its second term"""
    mp.mp.dps = 40
    s3 = mp.sqrt(3)
    w4 = mp.sqrt(6) - mp.sqrt(2)
    ii = mp.mpc(0, 1)

    def h(z, top):
        return mp.fsum(mp.exp(ii * mp.pi * m * m * z / 4) for m in range(1, top, 2))

    t = count(2 * p, 1, 36) - count(2 * p, 4, 9)
    corr1 = mp.sqrt(p) * h(p * ii * s3, 41)
    corr = corr1 - w4 * mp.sqrt(p) * h(4 * p * ii * s3, 41)
    t3 = mp.jtheta(3, 0, mp.exp(-mp.pi * s3))
    top = int(12 * math.sqrt(p)) + 5                                    # e^(−π√3 m²/(4p)) < 10⁻⁴² past m = 12√p
    out = []
    for a, b in primary(p):
        r = -a * pow(b, -1, p) % p
        root = {1: 1, r: 1j, p - 1: -1, p - r: -1j}
        chi = [0] + [root[pow(x, (p - 1) // 4, p)] for x in range(1, p)]
        G = mp.fsum(chi[x] * mp.exp(2j * mp.pi * x / p) for x in range(1, p))
        T1 = T4 = mp.mpc(0)
        for n in range(1, 8 * p, 8):
            c = chi[(n * n + 3) % p]
            if c:
                w = (n + ii * s3) / p
                T1 += c * h(w, top)
                T4 += c * h(4 * w, top)
        chi3 = complex(chi[3 % p])
        eps = sign(p, a, b, chi3)[0]
        lhs = mp.exp(-ii * mp.pi / 4) * T1 - w4 * T4 + corr
        rhs = eps * w4 * t3 * G * t / (8 * SVAL[chi3])
        out.append((abs(lhs - rhs), abs(lhs - corr - rhs), abs(lhs - corr + corr1 - rhs)))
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
    print(f"# primes p ≡ 1 mod 4 below {args.max:,}, both χ: (35) ζ₈⁻¹·T₁ − (√6 − √2)·T₄ + √p·c(p) = "
          f"ε·(√6 − √2)·θ₃(√−3)·G(χ)·(I(2p) − J(2p))/(8·S(χ)), ε = (μ*/3)·(2/μ₁)·(2/p)·ρ·χ(3)")
    for k in (1, 5):
        print(f"p ≡ {k} mod 12: {c[k, 'law']} of {c[k]} (p, χ), I(2p) = J(2p) at {c[k, 'zero']}; ζ₈ for ζ₈⁻¹ (control) "
              f"at {c[k, 'z8']}; √6 + √2 for √6 − √2 (control) at {c[k, 'w4']}; without (2/μ₁) (control) at "
              f"{c[k, 'mu1']}; without (2/p) (control) at {c[k, '2p']}; 1/2 for 1/S(χ) (control) at {c[k, 'S']}; "
              f"without √p·c(p) (control) at {c[k, 'bare']}; I(p) − J(p) for I(2p) − J(2p) (control) at "
              f"{c[k, 't1']}")
    print(f"to 40 digits at the {len(small)} primes p ≡ 1 mod 4 up to {args.digits}, both χ: |lhs − rhs| at most "
          f"{mp.nstr(max(r[0] for r in rows), 3)} at {len(rows)} (p, χ); without √p·c(p) (control) off by more than "
          f"10⁻³⁵ at {sum(r[1] > 1e-35 for r in rows)}; without its second term (control) at "
          f"{sum(r[2] > 1e-35 for r in rows)}")


if __name__ == "__main__":
    main()
