"""Laws 33 and 34: Rodriguez Villegas's twisted square root over Q(i), at every prime p ≡ 1 mod 4: Tunnell's A − 2B
and C − 2D.

RVZ §8 gives the square root B(1, p) of the twist by (·/p) of a Hecke L-series of Q(√−7) as a sum over n of a quartic
character χ mod p times θ½ at the points (n + √−7)/(2p). The same sum over Q(i), with n² + 1 for n² + 7, is

    (33) Σ χ(n² + 1) θ½((n + i)/(2p)) + √p θ½(p z₄) = −(1/√2) e^(πi/8) θ½(i) G(χ) (A − 2B),   n ≡ 1 mod 16, n mod 16p,

and with θ₄ for θ½ at the same points, weighted by i^(−n),

    (34) Σ i^(−n) χ(n² + 1) θ₄((n + i)/(2p)) − 8√p θ½(2pi) = 4 i^(−(p−1)/4) θ½(2i) G(χ) (C − 2D),   n mod 4p,

with θ½(z) = Σ_{n odd ≥ 1} e^(πin²z/4), θ₄(z) = Σ_k (−1)^k e^(πik²z), z₄ = (1 + i)/2, G(χ) the Gauss sum, A and B
Tunnell's counts of p = 2x² + y² + 8z² and p = 2x² + y² + 32z², and C and D those of p = 4x² + y² + 8z² and
p = 4x² + y² + 32z². By Tunnell, (A − 2B)² and (C − 2D)² give L(E_p, 1) and L(E_2p, 1) for the congruent number curves
y² = x³ − n²x. Each line holds at both χ, with the same constant. In (33) there is no sign to fix, and at p ≡ 5 mod 8
both sides vanish, as A = 2B there. In (34) the sign is i^(−(p−1)/4), and C = 2D only at some p ≡ 1 mod 16. The terms
√p θ½(p z₄) and 8√p θ½(2pi) are below 10⁻⁸·√p from p = 53 and p = 17 on. θ½(2i) = e^(−π/2)(1 + e^(−4π) + …).
In (34) the sum over a single class n ≡ r mod 4 is X + i^r Y, with X nonzero where C = 2D; the weight i^(−n) keeps Y.

χ is (·/μ)₄ for each primary Gaussian prime μ = μ₁ + μ₂i of norm p, so χ(x) ≡ x^((p−1)/4) with i ≡ −μ₁/μ₂ mod μ.
θ½ at the 16p points and θ₄ at the 4p points come from one FFT each: e^(πik²(n + i)/(8p)) depends on k² mod 16p.

The script checks both lines at every prime p ≡ 1 mod 4 below --max, at both χ, in floating point, and to 45 digits
with mpmath at every such p ≤ --digits.

Controls for (33): without √p θ½(p z₄), which fails only at the smallest p; θ½(i + ½) for e^(πi/8) θ½(i), which differ
by 0.4%, as k² ≡ 9 mod 16 at k ≡ ±3 mod 8; n ≡ 9 mod 16 for n ≡ 1 mod 16; C − 2D for A − 2B. For (34): i^n for
i^(−n); θ₃ for θ₄; without i^(−(p−1)/4); without 8√p θ½(2pi); A − 2B for C − 2D.

usage: uv run --with numpy --with mpmath python laws/lemrv.py [--max 100000] [--digits 113] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import mpmath as mp
import numpy as np

from common import isprime
from hexrv import half, primary
from hexsign_count import count

Z4 = (1 + 1j) / 2
C33 = -np.exp(1j * np.pi / 8) * half(1j) / math.sqrt(2)
C33_CONTROL = -half(1j + 0.5) / math.sqrt(2)
C34 = 4 * half(2j)


def thetas(p):
    """θ½((n + i)/(2p)) for n = 0, …, 16p − 1"""
    N = 16 * p
    k = np.arange(1, (int(math.sqrt(60 * p)) | 1) + 1, 2, dtype=np.int64)
    A = np.zeros(N, dtype=complex)
    np.add.at(A, k * k % N, np.exp(-np.pi * k.astype(float) ** 2 / (8 * p)))
    return np.fft.ifft(A) * N                                           # Σ_r A[r] e^(2πi r n/N)


def thetas34(p, sign):
    """θ₄((n + i)/(2p)), or θ₃ with sign = 1, for n = 0, …, 4p − 1"""
    N = 4 * p
    K = int(5 * math.sqrt(p)) + 4                                       # e^(−πk²/(2p)) < 10⁻¹⁷ past k = 5√p
    k = np.arange(-K, K + 1, dtype=np.int64)
    A = np.zeros(N, dtype=complex)
    np.add.at(A, k * k % N, np.where(k % 2, sign, 1.0) * np.exp(-np.pi * k.astype(float) ** 2 / (2 * p)))
    return np.fft.ifft(A) * N


def tally(p):
    c = Counter()
    V = thetas(p)
    n = np.arange(16 * p, dtype=np.int64)
    t = count(p, 2, 8) - 2 * count(p, 2, 32)
    t2 = count(p, 4, 8) - 2 * count(p, 4, 32)
    corr = math.sqrt(p) * half(p * Z4)
    cls = p % 8
    V4, V3 = thetas34(p, -1.0), thetas34(p, 1.0)
    m = np.arange(4 * p, dtype=np.int64)
    corr34 = 8 * math.sqrt(p) * half(2j * p)
    s34 = 1j ** (-((p - 1) // 4))
    for a, b in primary(p):
        r = -a * pow(b, -1, p) % p                                      # i mod μ
        root = {1: 1, r: 1j, p - 1: -1, p - r: -1j}
        chi = np.array([0] + [root[pow(x, (p - 1) // 4, p)] for x in range(1, p)])
        G = np.sum(chi[1:] * np.exp(2j * np.pi * np.arange(1, p) / p))
        w = chi[(n * n + 1) % p] * V
        S1, S9 = w[n % 16 == 1].sum(), w[n % 16 == 9].sum()
        tol = 1e-8 * abs(G) * max(abs(t), 1)
        c[cls] += 1
        c[cls, "zero"] += t == 0
        c[cls, "law"] += abs(S1 + corr - C33 * G * t) < tol
        c[cls, "bare"] += abs(S1 - C33 * G * t) < tol
        c[cls, "shift"] += abs(S1 + corr - C33_CONTROL * G * t) < tol
        c[cls, "n9"] += abs(S9 + corr - C33 * G * t) < tol
        c[cls, "C2D"] += abs(S1 + corr - C33 * G * t2) < 1e-8 * abs(G) * max(abs(t2), 1)
        x = chi[(m * m + 1) % p]
        tw = 1j ** (-(m % 4))                                           # i^(−n)
        T4, T4p, T3 = np.sum(tw * x * V4), np.sum(np.conj(tw) * x * V4), np.sum(tw * x * V3)
        rhs = C34 * s34 * G * t2
        tol = 1e-8 * abs(G) * max(abs(t2), 1)
        c[cls, "34"] += 1
        c[cls, "34 zero"] += t2 == 0
        c[cls, "34 law"] += abs(T4 - corr34 - rhs) < tol
        c[cls, "34 plus"] += abs(T4p - corr34 - rhs) < tol
        c[cls, "34 th3"] += abs(T3 - corr34 - rhs) < tol
        c[cls, "34 sign"] += abs(T4 - corr34 - C34 * G * t2) < tol
        c[cls, "34 bare"] += abs(T4 - rhs) < tol
        c[cls, "34 A2B"] += abs(T4 - corr34 - C34 * s34 * G * t) < 1e-8 * abs(G) * max(abs(t), 1)
    return c


def exact(p):
    """(|lhs − rhs|, the correction) of (33) and (34) to 45 digits at both χ"""
    mp.mp.dps = 45

    def h(z, top):
        return mp.fsum(mp.exp(1j * mp.pi * k * k * z / 4) for k in range(1, top, 2))

    def t4(z, top):
        return mp.fsum((-1) ** k * mp.exp(1j * mp.pi * k * k * z) for k in range(-top, top + 1))

    t = count(p, 2, 8) - 2 * count(p, 2, 32)
    t2 = count(p, 4, 8) - 2 * count(p, 4, 32)
    corr = mp.sqrt(p) * h(p * mp.mpc(1, 1) / 2, 60)
    const = -mp.exp(1j * mp.pi / 8) * h(1j, 80) / mp.sqrt(2)
    corr34 = 8 * mp.sqrt(p) * h(2j * p, 60)
    rhs34 = 4 * mp.mpc(0, 1) ** (-((p - 1) // 4)) * h(2j, 60) * t2
    out = []
    for a, b in primary(p):
        r = -a * pow(b, -1, p) % p
        root = {1: 1, r: 1j, p - 1: -1, p - r: -1j}
        chi = [0] + [root[pow(x, (p - 1) // 4, p)] for x in range(1, p)]
        G = mp.fsum(chi[x] * mp.exp(2j * mp.pi * x / p) for x in range(1, p))
        top = int(16 * math.sqrt(p)) + 3                                # e^(−πk²/(8p)) < 10⁻⁴⁴ past k = 16√p
        S = mp.fsum(chi[(n * n + 1) % p] * h(mp.mpc(n, 1) / (2 * p), top)
                    for n in range(1, 16 * p, 16) if chi[(n * n + 1) % p])
        top4 = int(9 * math.sqrt(p)) + 4                                # e^(−πk²/(2p)) < 10⁻⁴⁶ past k = 9√p
        T = mp.fsum(mp.mpc(0, 1) ** (-n) * chi[(n * n + 1) % p] * t4(mp.mpc(n, 1) / (2 * p), top4)
                    for n in range(4 * p) if chi[(n * n + 1) % p])
        out.append((abs(S + corr - const * G * t), abs(corr), abs(T - corr34 - rhs34 * G), abs(corr34)))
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
    print(f"# primes p ≡ 1 mod 4 below {args.max:,}, both χ: (33) Σ χ(n² + 1)·θ½((n + i)/(2p)) + √p·θ½(p z₄) = "
          f"−(1/√2)·e^(πi/8)·θ½(i)·G(χ)·(A − 2B)")
    for k in (1, 5):
        print(f"p ≡ {k} mod 8: {c[k, 'law']} of {c[k]} (p, χ), A = 2B at {c[k, 'zero']}; without √p·θ½(p z₄) "
              f"(control) at {c[k, 'bare']}; θ½(i + ½) for e^(πi/8)·θ½(i) (control) at {c[k, 'shift']}; "
              f"n ≡ 9 mod 16 (control) at {c[k, 'n9']}; C − 2D for A − 2B (control) at {c[k, 'C2D']}")
    print(f"(33) to 45 digits at the {len(small)} primes p ≡ 1 mod 4 up to {args.digits}, both χ: |lhs − rhs| at "
          f"most {mp.nstr(max(r[0] for r in rows), 3)} at {len(rows)} (p, χ); without √p·θ½(p z₄) (control) off by "
          f"more than 10⁻⁴⁰ at {sum(r[1] > 1e-40 for r in rows)}")
    print("(34) Σ i^(−n)·χ(n² + 1)·θ₄((n + i)/(2p)) − 8√p·θ½(2pi) = 4·i^(−(p−1)/4)·θ½(2i)·G(χ)·(C − 2D), n mod 4p")
    for k in (1, 5):
        print(f"p ≡ {k} mod 8: {c[k, '34 law']} of {c[k, '34']} (p, χ), C = 2D at {c[k, '34 zero']}; i^n for i^(−n) "
              f"(control) at {c[k, '34 plus']}; θ₃ for θ₄ (control) at {c[k, '34 th3']}; without "
              f"i^(−(p−1)/4) (control) at {c[k, '34 sign']}; without 8√p·θ½(2pi) (control) at {c[k, '34 bare']}; "
              f"A − 2B for C − 2D (control) at {c[k, '34 A2B']}")
    print(f"(34) to 45 digits at the same {len(rows)} (p, χ): |lhs − rhs| at most "
          f"{mp.nstr(max(r[2] for r in rows), 3)}; without 8√p·θ½(2pi) (control) off by more than 10⁻⁴⁰ at "
          f"{sum(r[3] > 1e-40 for r in rows)}")


if __name__ == "__main__":
    main()
