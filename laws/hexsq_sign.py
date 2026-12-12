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

Mod p², at p ≡ 1 mod 12, with ρ = a + bω̃ the unit root of Frobenius over Z[ω] as in lift.py,

    (18) I(p) − J(p)    ≡ (2/p) Δ(μ) Λ₁(r̃) ρ^(−(p−1)/2) v(pm)   (mod p²)
         I(2p) − J(2p)  ≡ (p/3) Δ(μ) Λ₂(r̃) ρ^(−(p−1)/2) s(pm)
         J(p) − 2K(p)   ≡ (−1)^⌊p/8⌋ Δ₃(μ) Λ₃ ρ^(−(p−1)/2) g(pm)

where r̃² ≡ −1 mod p² lifts r, Λ₃ takes pm for m and r̃ for r, and v/h, a root of 3x² + 1 mod p, lifts to a root mod
p². At p ≡ 5 mod 12, p divides v(pm), s(pm) and g(pm).

The script takes v(m), s(m) and g₀(m) mod p from taylor_quad() and checks the three lines at both μ, at every prime
5 ≤ p < --max, and their lifts with v(pm), s(pm) and g(pm) mod p² below --lift.

Controls: in the first two lines, without Δ(μ), Δ(μ) = (μ*/3), and without (2/p) or (p/3); in the third, without
Δ₃(μ), without (−1)^⌊p/8⌋, and with neither; in the lift, without ρ, and with the unit root over Z[i] for ρ.

usage: uv run --with numpy --with mpmath python laws/hexsq_sign.py [--max 20000] [--lift 420] [--jobs 4]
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


def g0(m, mod):
    """g₀(m) mod `mod`"""
    a, b = taylor_quad(m, mod, 3, (H, Fraction(-1, 4)), (0, Fraction(1, 4)), (1, 2))   # θ₂ at √−3
    k = pow(16, m, mod)
    if m % 2 == 0:                                                      # g = (√3)^m (a + b√3) = ga + gb√3
        ga, gb = k * pow(3, m // 2, mod) * a % mod, k * pow(3, m // 2, mod) * b % mod
    else:
        ga, gb = k * pow(3, (m + 1) // 2, mod) * b % mod, k * pow(3, (m - 1) // 2, mod) * a % mod
    assert gb == 0 if m % 3 == 0 else ga == gb
    return ga


def vs(m, mod):
    """v(m), s(m) mod `mod`"""
    a, b = taylor_quad(m, mod, -3, (H, H), (0, 0), (1, -1))                 # θ₃ at z₃, in F_p[√−3]
    v = pow(8, m, mod) * (pow(-3, m // 2, mod) * a if m % 2 == 0 else pow(-3, (m + 1) // 2, mod) * b) % mod
    a, b = taylor_quad(m, mod, 3, (H, Fraction(-1, 4)), (0, Fraction(1, 4)), (1, -1))   # θ₃ at √−3
    s = pow(32, m, mod) * (pow(3, m // 2, mod) * a if m % 2 == 0 else pow(3, (m + 1) // 2, mod) * b) % mod
    return v, s


def counts(p):
    """I(p) − J(p), I(2p) − J(2p), J(p) − 2K(p)"""
    return (count(p, 1, 36) - count(p, 4, 9), count(2 * p, 1, 36) - count(2 * p, 4, 9),
            count(p, 4, 9) - 2 * count(p, 9, 16))


def hv(p):
    """h, v of p = h² + 3v², h ≡ 1 mod 3, v > 0"""
    v = next(v for v in range(1, math.isqrt(p // 3) + 1) if math.isqrt(p - 3 * v * v) ** 2 == p - 3 * v * v)
    h = math.isqrt(p - 3 * v * v)
    return (h if h % 3 == 1 else -h), v


def third(p, m, r, x, y, mod):
    """Λ₃ and Δ₃(μ) of the third line, mod `mod` = p or p², with m and r for the lift pm and r̃"""
    six = pow(6, -m, mod)

    def iota(t):
        return 1 if t % mod == 1 else r
    if p % 12 == 5:
        return 4 * pow(3, (m - 1) // 2, mod) * six % mod, 1
    h, v = hv(p)
    if p % 24 == 1:
        star = legendre(x if x % 3 else y, 3)
        return 2 * pow(3, -1, mod) * iota(pow(3, m, mod)) * six % mod, star * (-1 if v % 8 == 4 else 1)
    q = v * pow(h, -1, p) % p
    q = (q - (3 * q * q + 1) * pow(6 * q, -1, mod)) % mod                 # the root of 3x² + 1 mod `mod`
    return 2 * iota(-pow(3, m, mod)) * q * six % mod, (-1 if (v // 2) % 4 == 3 else 1) * delta(x, y)


def work(p):
    """per μ: whether each line holds with its sign and with each control, and whether the count is 0"""
    m = (p - 1) // 4
    v, s = vs(m, p)
    g = g0(m, p)
    d1, d2, d3 = counts(p)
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
        L3, d3s = third(p, m, r, x, y, p)

        def holds3(e):
            return (d3 - e * L3 * g) % p == 0
        row["3"] = (d3 == 0, holds3(e38 * d3s), holds3(e38), holds3(d3s), holds3(1), (d3 == 0) == (g == 0))
        out.append(row)
    return p, out


def lifted(p):
    """the lift at p ≡ 1 mod 12, per μ and line: (count 0, holds, without ρ, with ρ over Z[i]); at p ≡ 5 mod 12,
    whether p divides v(pm), s(pm) and g(pm)"""
    mod, m = p * p, (p - 1) // 4
    v, s = vs(p * m, mod)
    g = g0(p * m, mod)
    if p % 12 == 5:
        return p, v % p == 0 and s % p == 0 and g % p == 0
    d1, d2, d3 = counts(p)
    w = next(w for w in range(2, p) if (w * w + w + 1) % p == 0)
    w = (w - (w * w + w + 1) * pow(2 * w + 1, -1, mod)) % mod            # ω̃, a cube root of 1 mod p²
    a, b = next((a, b) for a in range(-p, p) for b in range(p) if a * a - a * b + b * b == p)
    rho = next(t for t in ((a + b * w) % mod, (a - b - b * w) % mod) if t % p)   # a + bω̃ or a + bω̃²
    gw = pow(rho, -((p - 1) // 2), mod)
    e38 = 1 if p % 16 in (1, 5) else -1
    out = []
    for x, y in primary(p):
        r = -x * pow(y, -1, p) % p
        rt = (r - (r * r + 1) * pow(2 * r, -1, mod)) % mod
        gi = pow(next(t for t in ((x + y * rt) % mod, (x - y * rt) % mod) if t % p), -((p - 1) // 2), mod)
        L1 = {1: 2, p - 1: 2 * rt, r: 2 * (1 + rt), p - r: 2 * (1 - rt)}[legendre(2, p) * pow(3, m, p) % p] % mod
        L2 = L1 * (3 + legendre(p, 3)) // 2 % mod
        k = delta(x, y)
        L3, d3s = third(p, p * m, rt, x, y, mod)
        row = {}
        for line, D, base in (("1", d1, legendre(2, p) * k * L1 * v), ("2", d2, legendre(p, 3) * k * L2 * s),
                              ("3", d3, e38 * d3s * L3 * g)):
            row[line] = (D == 0, (D - base * gw) % mod == 0, (D - base) % mod == 0, (D - base * gi) % mod == 0)
        out.append(row)
    return p, out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--lift", type=int, default=420)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    ps = [p for p in range(5, args.max, 4) if isprime(p)]
    with multiprocessing.Pool(args.jobs) as pool:
        res = pool.map(work, ps)
        lf = pool.map(lifted, sorted((p for p in ps if p < args.lift), reverse=True), 1)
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
    t = Counter()
    split = [x for x in lf if isinstance(x[1], list)]
    for p, rows in split:
        for row in rows:
            for line, (zero, ok, c1, c2) in row.items():
                key = (line, zero)
                t[key] += 1
                t[key, "ok"] += ok
                t[key, "c1"] += c1 and not zero
                t[key, "c2"] += c2 and not zero
    inert = [x[1] for x in lf if not isinstance(x[1], list)]
    print(f"\n(18), lift of (46) mod p² at the {len(split)} primes p ≡ 1 mod 12 below {args.lift}, both μ")
    print("  line  (p, μ) with count ≠ 0  holds    p² divides at count 0   controls: no ρ  ρ over Z[i]")
    for line in "123":
        n, z = (line, False), (line, True)
        print(f"  {line:4s}  {t[n]:20d}  {t[n, 'ok']:4d}/{t[n]:<3d}  {t[z, 'ok']:9d}/{t[z]:<12d}"
              f"  {t[n, 'c1']:13d}  {t[n, 'c2']:11d}")
    print(f"  p ≡ 5 mod 12 below {args.lift}: p divides v(pm), s(pm) and g(pm) at {sum(inert)}/{len(inert)}")


if __name__ == "__main__":
    main()
