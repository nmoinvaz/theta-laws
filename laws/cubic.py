"""Laws 13–15: Rosu's theta sum for x³ + y³ = p, read through the cubic Gauss sum, and its sign mod p.

For p ≡ 1 mod 9 prime, π₁ = −(a + bω) the primary prime of norm p (a ≡ 2, b ≡ 0 mod 3), χ = (·/π̄₁)₃ and
R_p = Σ_r χ(r)·θ_r/θ_0 Rosu's sum of theta quotients at a CM point (arXiv:1711.03200), g = Σ_k χ(k) e^(2πik/p):

    (13) S_p = |R_p|²/(27·p^(2/3)) is a perfect square, and 0 when p = n³ − (n − 1)³
    (14) R_p·p^(2/3)/g² = 3√−3·ω^((a+1)/3)·t_p,  t_p an integer,  t_p² = S_p
    (15) t_p ≡ (2ω + 1)^((p−10)/3)·((p−1)/3)!·B_((p−1)/9)   (mod π̄₁),  ω read mod π̄₁

with B_k of Rodriguez Villegas and Zagier (OEIS A206309). As S_p < p/2, (15) fixes t_p with its sign.
Below --lmax, PARI checks that S_p is the analytic order of Ш, L(E_p, 1)/ellbsd(E_p), for E_p: x³ + y³ = p.
Controls: (13) with (·/π₁)₃, also against PARI; (14) without ω^((a+1)/3); (15) with ω read mod π₁.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/cubic.py [--max 6000] [--lmax 2000]
"""

import argparse
import math

import cypari2
import numpy as np

from common import isprime, sym_int
from hexagon import W, primary


def theta_r(p, r, b):
    """Σ_n (−1)^n e^(πi x² τ), x = n + r/p − 1/6, τ = (−b + i√3)/2, with exact phases"""
    n0 = -(r // p)
    n = np.arange(n0 - 12, n0 + 13)
    m = 6 * p * n + 6 * r - p
    ph = (-(b * m * m)) % (144 * p * p)
    return np.sum((-1.0) ** n * np.exp(1j * np.pi * ph / (72 * p * p) - np.pi * math.sqrt(3) / 2 * m * m
                                       / (36 * p * p)))


def rosu(p, a, b_):
    """R_p with (r/π̄₁)₃ and with (r/π₁)₃, and ω mod π₁"""
    c, d = -a, -b_
    s, t = c * c - d * d, 2 * c * d - d * d                     # π₁² = s + tω
    w2 = (-s * pow(t, -1, p * p)) % (p * p)
    w1 = (-c * pow(d, -1, p)) % p
    b0 = (2 * w2 + 1) % (p * p)
    b = next(x for x in range(b0, b0 + 6 * p * p + 1, p * p) if x % 2 == 1 and x % 3 == 0)
    th0 = theta_r(p, 0, b)
    good = bad = 0
    for k in range(1, p):
        r = next(x for x in range(k, 6 * p, p) if x % 6 == 1)
        j = [1, w1, w1 * w1 % p].index(pow(k, (p - 1) // 3, p))
        v = theta_r(p, r, b) / th0
        good += v * W ** (-j)
        bad += v * W ** j
    return good, bad, w1


def gauss3(p, w):
    """Σ_k (k/π)₃ e^(2πik/p) for the prime π with ω ≡ w mod π"""
    k = np.arange(1, p)
    j = np.array([[1, w, w * w % p].index(pow(int(x), (p - 1) // 3, p)) for x in k])
    return np.sum(W ** j * np.exp(2j * np.pi * k / p))


def rvz_b(n, p):
    """B_n mod p by the recursion of OEIS A206309: p₀ = 0, p₁ = 1, q = (8x³ − 1)·p₁′ − (16(m − 1) + 3)·x²·p₁
    − 4(m − 1)(2m − 3)·x·p₀ for m = 1, …, 3n, and B_n = p_{3n}(0)"""
    L = 3 * n + 4
    p0, p1 = np.zeros(L, np.int64), np.zeros(L, np.int64)
    p1[0] = 1
    j = np.arange(1, L, dtype=np.int64)
    for m in range(1, 3 * n + 1):
        d = j * p1[1:] % p
        q = np.zeros(L, np.int64)
        q[:L - 1] -= d
        q[3:] += 8 * d[:L - 3]
        q[2:] -= (16 * (m - 1) + 3) % p * p1[:L - 2] % p
        q[1:] -= 4 * (m - 1) * (2 * m - 3) % p * p0[:L - 1] % p
        p0, p1 = p1, q % p
    return int(p1[0])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=6000)
    ap.add_argument("--lmax", type=int, default=2000)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.set_real_precision(30)
    cubes = {3 * n * n - 3 * n + 1 for n in range(2, 200)}
    c = dict(n=0, sq=0, sqc=0, z=0, zn=0, nz=0, t=0, tc=0, r=0, r0=0, rc=0, ln=0, lok=0, lc=0)
    for p in (p for p in range(19, args.max, 18) if isprime(p)):
        a, b = primary(p)
        R, Rbad, w1 = rosu(p, a, b)
        S = abs(R) ** 2 / (27 * p ** (2 / 3))
        Sb = abs(Rbad) ** 2 / (27 * p ** (2 / 3))
        c["n"] += 1
        c["sq"] += abs(S - round(S)) < 1e-6 and math.isqrt(round(S)) ** 2 == round(S)
        c["sqc"] += abs(Sb - round(Sb)) < 1e-6 and math.isqrt(max(round(Sb), 0)) ** 2 == round(Sb)
        if p < args.lmax:
            E = pari.ellinit([0, 0, 0, 0, -432 * p * p])           # x³ + y³ = p
            sha = float(pari.lfun(E, 1)) / float(pari.ellbsd(E))
            c["ln"] += 1
            c["lok"] += abs(S - sha) < 1e-8
            c["lc"] += abs(Sb - sha) < 1e-8
        if p in cubes:
            c["zn"] += 1
            c["z"] += round(S) == 0
        wb = w1 * w1 % p                                            # ω mod π̄₁
        B = rvz_b((p - 1) // 9, p)
        rhs = sym_int(pow((2 * wb + 1) % p, (p - 10) // 3, p) * (math.factorial((p - 1) // 3) % p) * B, p)
        ctl = sym_int(pow((2 * w1 + 1) % p, (p - 10) // 3, p) * (math.factorial((p - 1) // 3) % p) * B, p)
        if round(S) == 0:
            c["r0"] += rhs == 0
            continue
        c["nz"] += 1
        g = gauss3(p, wb)
        u = R * p ** (2 / 3) / (3j * math.sqrt(3) * g * g * W ** (((a + 1) // 3) % 3))
        ok = abs(u.imag) < 1e-6 and abs(u.real - round(u.real)) < 1e-6 and round(u.real) ** 2 == round(S)
        c["t"] += ok
        u0 = R * p ** (2 / 3) / (3j * math.sqrt(3) * g * g)
        c["tc"] += abs(u0.imag) < 1e-6 and abs(u0.real - round(u0.real)) < 1e-6 and round(u0.real) ** 2 == round(S)
        tp = round(u.real)
        c["r"] += ok and rhs == tp
        c["rc"] += ok and ctl == tp
    print(f"# primes p ≡ 1 mod 9 below {args.max:,}: {c['n']}")
    print(f"(13) S_p a square at {c['sq']}, with (·/π₁)₃ (control) at {c['sqc']}; S_p = 0 at {c['z']} of the "
          f"{c['zn']} of the form n³ − (n − 1)³ and at {c['n'] - c['nz'] - c['z']} others")
    print(f"(13) S_p = L(E_p, 1)/ellbsd(E_p) by PARI at {c['lok']} of the {c['ln']} primes below {args.lmax:,}, with "
          f"(·/π₁)₃ (control) at {c['lc']}")
    print(f"(14) R_p·p^(2/3)/(3√−3·ω^((a+1)/3)·g²) an integer t_p with t_p² = S_p at {c['t']} of the {c['nz']} with "
          f"S_p ≠ 0; without ω^((a+1)/3) (control) at {c['tc']}")
    print(f"(15) t_p ≡ RVZ mod π̄₁ at {c['r']} of {c['nz']}; p divides the right side at {c['r0']} of the "
          f"{c['n'] - c['nz']} with S_p = 0; with ω mod π₁ (control) at {c['rc']}")


if __name__ == "__main__":
    main()
