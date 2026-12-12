"""Law 38: B₂(p) of (37) mod p, from one central value of weight p + 1.

ψ is the Hecke character of 49a1 over Q(√−7), Ω = Γ(1/7)Γ(2/7)Γ(4/7)/(4π²) as in (17), and B₂(p) as in (37). For
p ≡ 1 mod 4 prime and k = (p + 1)/2, let

    X(p) = √2 · (k − 1)! · L(ψ^(2k−1) ⊗ (8/·), k) / ((2π/√7)^k · Ω^(2k−1)).

Then X(p) = c²/8^(k−1) with c an integer, and

    (38) X(p) ≡ (3 + (p/7)) · 7^(−(p−1)/4) · B₂(p)²   (mod p).

By (37), (3 + (p/7)) B₂(p)² = √(14p) L(E^(2p), 1)/(2πΩ). (17) gives B(1, p) mod p from RVZ's B(2m + 1), the twist by
p; (38) gives the twist by 2p.

The script takes L(ψ^(2k−1) ⊗ (8/·), k) from PARI's lfun on the coefficients of ψ^(2k−1) ⊗ (8/·), a form of weight
2k and level 3136. It takes B₂(p) and B(1, p) from (37) at the first χ, and checks (38) at every prime p ≡ 1 mod 4
below --max.

Controls: without 7^(−(p−1)/4), which is ±1 at (p/7) = 1; 3 − (p/7) for 3 + (p/7); B(1, p) for B₂(p).

usage: uv run --with numpy --with mpmath --with cypari2 python laws/rvz7c.py [--max 1000] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

from common import isprime, legendre
from hexrv import primary
from rvz7b import AZ7, HZ7, ODD, S7, SVAL, Z8, sums


def theta(p):
    """B(1, p) and B₂(p) of (37) at the first χ"""
    two = legendre(2, p)
    w = (S7 - 1) / (S7 + 2 * two)
    (n, V1), (_, V4), (n16, VR) = sums(p)
    a, b = primary(p)[0]
    r = -a * pow(b, -1, p) % p
    root = {1: 1, r: 1j, p - 1: -1, p - r: -1j}
    chi = np.array([0] + [root[pow(x, (p - 1) // 4, p)] for x in range(1, p)])
    G = np.sum(chi[1:] * np.exp(2j * np.pi * np.arange(1, p) / p))
    S = SVAL[complex(chi[7 % p])]
    AR = math.sqrt(p) * complex(np.sum(np.exp(1j * np.pi * p * ODD ** 2 / 8 - np.pi * S7 * p * ODD ** 2 / 8)))
    A = math.sqrt(p) * float(np.sum(np.exp(-np.pi * S7 * p * ODD ** 2 / 4)))
    A4 = math.sqrt(p) * float(np.sum(np.exp(-np.pi * S7 * p * ODD ** 2)))
    b1 = (np.sum(chi[(n16 * n16 + 7) % p] * VR) + AR) / (S * G * HZ7)
    T1 = np.sum(chi[(n * n + 7) % p] * V1)
    T4 = np.sum(chi[(n * n + 7) % p] * V4)
    U = complex(chi[2]) * Z8 ** (2 - two) * S * G
    b2 = (T1 - (1 + 1j) * w * T4 + Z8 * A - (1 + 1j) * w * A4) / (U * w * AZ7)
    assert abs(b1 - round(b1.real)) < 1e-6 and abs(b2 - round(b2.real)) < 1e-6, p
    return round(b1.real), round(b2.real)


def weight(p):
    """c with X(p) = c²/8^(k−1), the relative error of c², and the functional equation check, in bits"""
    try:
        from hecke import central, pari
        k = (p + 1) // 2
        digits = 60 + 3 * k
        bits = int(digits * 3.33) + 64
        pari.set_real_precision(digits)
        L, feq = central(7, k, "8", 3136, bits)
        base = pari(f"(2*Pi/sqrt(7))^{k}*(gamma(1/7)*gamma(2/7)*gamma(4/7)/(4*Pi^2))^{2 * k - 1}/({k}-1)!")
        y = L * pari(f"sqrt(2)*8^{k - 1}") / base
        c = int(pari.round(pari.sqrt(y)))
        err = float(pari.abs(y - c * c) / pari.abs(y)) if c else float(pari.abs(y))
        return p, c, err, feq
    except Exception as e:                                              # PARI errors do not unpickle in the pool
        return p, None, str(e), 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    ps = [p for p in range(5, args.max, 4) if isprime(p)]
    with multiprocessing.Pool(args.jobs) as pool:
        th = dict(zip(ps, pool.map(theta, ps)))
        wt = {p: (c, err, feq) for p, c, err, feq in pool.imap_unordered(weight, ps[::-1])}
    bad = [(p, v[1]) for p, v in wt.items() if v[0] is None]
    assert not bad, bad
    c = Counter()
    worst = max(v[1] for v in wt.values())
    feq = max(v[2] for v in wt.values())
    for p in ps:
        b1, b2 = th[p]
        m = (p - 1) // 4
        x = wt[p][0] ** 2 * pow(8, -2 * m, p) % p                       # X(p) mod p; k − 1 = 2m
        s = 3 + legendre(p, 7)
        cls = "(p/7) = +1" if s == 4 else "(p/7) = −1"

        def holds(f, t, b):
            return (x - f * pow(7, t * m % (p - 1), p) * b * b) % p == 0

        c[cls] += 1
        c[cls, "zero"] += b2 == 0
        c[cls, "ok"] += holds(s, -1, b2)
        c[cls, "zeros"] += b2 == 0 and x == 0
        c[cls, "c7"] += holds(s, 0, b2)
        c[cls, "c4"] += holds(6 - s, -1, b2)
        c[cls, "cb1"] += holds(s, -1, b1)
    print(f"(38) at the primes p ≡ 1 mod 4 below {args.max}, k = (p + 1)/2 ≤ {(ps[-1] + 1) // 2}")
    print(f"  X(p)·8^(k−1) a square of an integer: worst relative error {worst:.1e}; "
          f"functional equation to 2^{feq}")
    print("  class        primes  B₂ = 0  (38)   p | X at B₂ = 0  controls: no 7^(−m)  3 − (p/7)  B(1, p)")
    for cls in ("(p/7) = +1", "(p/7) = −1"):
        print(f"  {cls}  {c[cls]:6d}  {c[cls, 'zero']:6d}  {c[cls, 'ok']:3d}/{c[cls]:<3d}  "
              f"{c[cls, 'zeros']:3d}/{c[cls, 'zero']:<3d}          {c[cls, 'c7']:3d}/{c[cls]:<3d}       "
              f"{c[cls, 'c4']:3d}/{c[cls]:<3d}  {c[cls, 'cb1']:3d}/{c[cls]:<3d}")


if __name__ == "__main__":
    main()
