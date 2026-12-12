"""Law 46: the counts of (39) mod p at p ≡ 1 mod 4, signs included, from v(m), s(m) and g(m) of (42).

For p ≡ 1 mod 4 prime, m = (p − 1)/4, μ = μ₁ + μ₂i either primary prime of norm p (μ₁ odd, μ₂ even,
μ₁ + μ₂ ≡ 1 mod 4), μ* = μ₁ if 3 ∤ μ₁ and μ₂ otherwise, as in (32), and r ≡ i mod μ, so r ≡ −μ₁/μ₂ mod p, let

    Λ₁(r) = 2, 2r, 2(1 + r), 2(1 − r)   as   (2/p) 3^m ≡ 1, −1, r, −r   (mod p),   Λ₂ = Λ₁ (3 + (p/3)) / 2,
    Δ(μ) = (μ*/3) if 3 ∤ μ₁,   −(μ*/3) if 3 | μ₁.

With v(m) = (8√−3)^m T_θ₃(z₃) and s(m) = (32√3)^m T_θ₃(√−3) the integers of (42), and I, J, K of (29),

    (46) I(p) − J(p)    ≡ (2/p) Δ(μ) Λ₁(r) v(m)   (mod p)
         I(2p) − J(2p)  ≡ (p/3) Δ(μ) Λ₂(r) s(m)
         J(p) − 2K(p)   ≡ (−1)^⌊p/8⌋ Δ₃(μ) Λ₃ g₀(m)

g₀(m) is g(m) of (42) at m ≡ 0 and g(m)/(1 + √3) at m ≡ 1 mod 3, (−1)^⌊p/8⌋ is the ε of (38), ι(1) = 1, ι(−1) = r,
and at p ≡ 1 mod 12, p = h² + 3v² with h ≡ 1 mod 3 and v > 0, as in (26):

    p ≡ 5 mod 12:   Λ₃ = 4 · 3^⌊(m−1)/2⌋ / 6^m,       Δ₃ = 1
    p ≡ 1 mod 24:   Λ₃ = (2/3) ι(3^m) / 6^m,          Δ₃ = (μ*/3) · (−1 if 8 ∤ v)
    p ≡ 13 mod 24:  Λ₃ = 2 ι(−3^m) v / (h · 6^m),     Δ₃ = (−1/(v/2)) Δ(μ)

Λ₁² ≡ 2 (3 − (p/3)) (2/p) 3^m, so up to sign the first two lines are (39) with (42); so is the third.

The script takes v(m), s(m) and g₀(m) mod p from taylor_quad() and checks the three lines at both μ, at every prime
5 ≤ p < --max.

Controls: in the first two lines, without Δ(μ), Δ(μ) = (μ*/3), and without (2/p) or (p/3); in the third, without
Δ₃(μ), without (−1)^⌊p/8⌋, and with neither.

usage: uv run --with numpy --with mpmath python laws/hexsq_sign.py [--max 20000] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter
from fractions import Fraction

from common import isprime, legendre
from hexrv import primary
from hexsign_count import count
from taylor import taylor_quad

H = Fraction(1, 2)


def delta(x, y):
    return legendre(x, 3) if x % 3 else -legendre(y, 3)


def g0(p, m):
    """g₀(m) mod p"""
    a, b = taylor_quad(m, p, 3, (H, Fraction(-1, 4)), (0, Fraction(1, 4)), (1, 2))   # θ₂ at √−3
    k = pow(16, m, p)
    if m % 2 == 0:                                                      # g = (√3)^m (a + b√3) = ga + gb√3
        ga, gb = k * pow(3, m // 2, p) * a % p, k * pow(3, m // 2, p) * b % p
    else:
        ga, gb = k * pow(3, (m + 1) // 2, p) * b % p, k * pow(3, (m - 1) // 2, p) * a % p
    assert gb == 0 if m % 3 == 0 else ga == gb
    return ga


def hv(p):
    """h, v of p = h² + 3v², h ≡ 1 mod 3, v > 0"""
    v = next(v for v in range(1, math.isqrt(p // 3) + 1) if math.isqrt(p - 3 * v * v) ** 2 == p - 3 * v * v)
    h = math.isqrt(p - 3 * v * v)
    return (h if h % 3 == 1 else -h), v


def third(p, m, r, x, y):
    """Λ₃ and Δ₃(μ) of the third line"""
    six = pow(6, -m, p)

    def iota(t):
        return 1 if t % p == 1 else r
    if p % 12 == 5:
        return 4 * pow(3, (m - 1) // 2, p) * six % p, 1
    h, v = hv(p)
    if p % 24 == 1:
        star = legendre(x if x % 3 else y, 3)
        return 2 * pow(3, -1, p) * iota(pow(3, m, p)) * six % p, star * (-1 if v % 8 == 4 else 1)
    return 2 * iota(-pow(3, m, p)) * v * pow(h, -1, p) * six % p, (-1 if (v // 2) % 4 == 3 else 1) * delta(x, y)


def work(p):
    """per μ: whether each line holds with its sign and with each control, and whether the count is 0"""
    m = (p - 1) // 4
    a, b = taylor_quad(m, p, -3, (H, H), (0, 0), (1, -1))                 # θ₃ at z₃, in F_p[√−3]
    v = pow(8, m, p) * (pow(-3, m // 2, p) * a if m % 2 == 0 else pow(-3, (m + 1) // 2, p) * b) % p
    a, b = taylor_quad(m, p, 3, (H, Fraction(-1, 4)), (0, Fraction(1, 4)), (1, -1))   # θ₃ at √−3
    s = pow(32, m, p) * (pow(3, m // 2, p) * a if m % 2 == 0 else pow(3, (m + 1) // 2, p) * b) % p
    g = g0(p, m)
    d1 = count(p, 1, 36) - count(p, 4, 9)
    d2 = count(2 * p, 1, 36) - count(2 * p, 4, 9)
    d3 = count(p, 4, 9) - 2 * count(p, 9, 16)
    e38 = 1 if p % 16 in (1, 5) else -1
    out = []
    for x, y in primary(p):
        r = -x * pow(y, -1, p) % p
        L1 = {1: 2, p - 1: 2 * r, r: 2 * (1 + r), p - r: 2 * (1 - r)}[legendre(2, p) * pow(3, m, p) % p]
        L2 = L1 * (3 + legendre(p, 3)) // 2
        k = delta(x, y)
        k3 = legendre(x, 3) if x % 3 else legendre(y, 3)
        row = {}
        for line, D, f, S, t in (("1", d1, legendre(2, p), L1, v), ("2", d2, legendre(p, 3), L2, s)):
            def holds(e):
                return (D - e * S * t) % p == 0
            row[line] = (D == 0, holds(f * k), holds(f), holds(f * k3), holds(k), (D == 0) == (t == 0))
        L3, d3s = third(p, m, r, x, y)

        def holds3(e):
            return (d3 - e * L3 * g) % p == 0
        row["3"] = (d3 == 0, holds3(e38 * d3s), holds3(e38), holds3(d3s), holds3(1), (d3 == 0) == (g == 0))
        out.append(row)
    return p, out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    ps = [p for p in range(5, args.max, 4) if isprime(p)]
    with multiprocessing.Pool(args.jobs) as pool:
        res = pool.map(work, ps)
    c = Counter()
    for p, rows in res:
        for row in rows:
            for line, (zero, ok, c1, c2, c3, zeros) in row.items():
                key = (line, f"p ≡ {p % 12} mod 12" if line != "3" else f"p ≡ {p % 24} mod 24")
                c[key] += 1
                for name, val in (("zero", zero), ("ok", ok), ("c1", c1), ("c2", c2), ("c3", c3), ("zeros", zeros)):
                    c[key, name] += val
    print(f"(46) at the {len(ps)} primes p ≡ 1 mod 4 below {args.max}, at both primary μ of each")
    heads = {"1": ("no Δ", "Δ = (μ*/3)", "no (2/p)"), "2": ("no Δ", "Δ = (μ*/3)", "no (p/3)"),
             "3": ("no Δ₃", "no (−1)^⌊p/8⌋", "neither")}
    for line, label, classes in (("1", "I(p) − J(p)", (1, 5)), ("2", "I(2p) − J(2p)", (1, 5)),
                                 ("3", "J(p) − 2K(p)", (1, 13, 5, 17))):
        print(f"\n  {label}: line {line}")
        print(f"  class           (p, μ)  count 0  (46)          p | the integer exactly at 0  "
              f"controls: {heads[line][0]}  {heads[line][1]}  {heads[line][2]}")
        for cl in classes:
            cls = f"p ≡ {cl} mod 12" if line != "3" else f"p ≡ {cl} mod 24"
            k = (line, cls)
            n = c[k]
            print(f"  {cls:14s}  {n:6d}  {c[k, 'zero']:7d}  {c[k, 'ok']:5d}/{n:<5d}   {c[k, 'zeros']:5d}/{n:<5d}"
                  f"                {c[k, 'c1']:13d}  {c[k, 'c2']:10d}  {c[k, 'c3']:8d}")


if __name__ == "__main__":
    main()
