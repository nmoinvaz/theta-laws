"""Law 40: I(2p) − J(2p) mod p at p ≡ 3 mod 4, from the Taylor coefficients of η³ at √−3.

Let T_m = ∂^m η³(√−3)/(η³(√−3)·θ₃(√−3)^(4m)), with ∂ the non-holomorphic derivative on weight 3/2, as in taylor.py.
Then u(m) = (32√3)^m·T_m is an integer: 1, 3, −15, 3, 513, −25245, −99279, … With I, J of (29), D = I(2p) − J(2p)
and m = (p − 3)/4,

    (40) D² ≡ 6 (3 − (2p/3)) (3/4)^m u(m)²   (mod p),   p ≡ 3 mod 4
         D ≡ ε · 2^(1−m) · 3^⌊(m+1)/2⌋ · √a · u(m)   (mod p)

with a the squarefree part of (3 − (2p/3))·3^(m+1)/2, so a = 1, 3, 2 or 6, and √a ≡ a^((p+1)/4). At p ≡ 11 mod 12,
ε = 1 if D ≡ 8 mod 16 and −1 if D ≡ 0 mod 16, so the sign is the 2-adic level of D. At p ≡ 7 mod 12,
ε = (−1)^(h(h−2)/8) for p = h² + 3v² with h ≡ 1 mod 3.

Mod p², at p ≡ 7 mod 12, with m′ = pm + (p − 1)/2, so that 2m′ + 1 = p(2m + 1),

    (18) D ≡ (−1)^(⌊(m+1)/2⌋ + m) ε · 2^(1−m′) s̃^(m′+1) γ̃ · (ρ/p) ρ^(−(p−1)/2) · u(m′)   (mod p²)

where s̃² ≡ −3 and γ̃² ≡ 2 (2/p) mod p² lift the square roots mod p that are squares, and ρ is the unit root of
Frobenius over Z[ω], as in lift.py. At p ≡ 11 mod 12, p divides u(m′).

The script computes u(m) exactly and checks both lines at every prime p ≡ 3 mod 4 with 7 ≤ p < --max. Below --wide
it checks them again with u(m) mod p, from taylor_quad() over F_p[√3], and below --lift the lift with u(m′) mod p².

Controls: θ₃³ for η³, with ϑ log θ₃³ = (X − Y)/8; u(m − 1) for u(m); 3 + (2p/3) for 3 − (2p/3); in the second line,
ε = 1 throughout; in the lift, without ρ, and with s̃^(pm+1) for s̃^(m′+1), which agrees mod p.

usage: uv run --with numpy --with mpmath python laws/hexeta.py [--max 1000] [--wide 20000] [--lift 400] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter
from fractions import Fraction

from common import isprime, legendre
from hexsign_count import count
from taylor import Q3, R3, exact, taylor_quad

CLASSES = ("p ≡ 7 mod 12", "p ≡ 11 mod 12")


def scaled(top, lin):
    """(32√3)^m T_m for m ≤ top, rational, for the form of weight 3/2 with ϑ log f = (aX + bY)/24"""
    out = []
    for m, t in enumerate(exact(top, *R3, lin, Fraction(3, 2))):
        for _ in range(m):
            t = t * Q3(0, 32)
        assert t.b == 0
        out.append(t.a)
    return out


def u_mod(m, p):
    """u(m) mod p, from T_m = a + b√3 in F_p[√3]"""
    a, b = taylor_quad(m, p, 3, (Fraction(1, 2), Fraction(-1, 4)), (0, Fraction(1, 4)), (0, 0), Fraction(3, 2))
    assert (b if m % 2 == 0 else a) == 0
    return pow(32, m, p) * pow(3, (m + 1) // 2, p) * (a if m % 2 == 0 else b) % p


def epsilon(p, D):
    if p % 12 == 11:
        return 1 if D % 16 == 8 else -1
    h = next(x for x in range(0, math.isqrt(p) + 1)
             if (p - x * x) % 3 == 0 and math.isqrt((p - x * x) // 3) ** 2 == (p - x * x) // 3)
    h = h if h % 3 == 1 else -h
    return (-1) ** (h * (h - 2) // 8)


def check(c, tag, p, D, u, extra=()):
    """both lines of (40) at p, with u ≡ u(m) mod p; extra holds the control values of u"""
    m = (p - 3) // 4
    cls = CLASSES[p % 12 == 11]
    f = 3 - legendre(2 * p, 3)

    def first(w, ff=f):
        return (D * D - 6 * ff * pow(3 * pow(4, -1, p), m, p) * w * w) % p == 0

    c[tag, cls] += 1
    c[tag, cls, "zero"] += D == 0
    c[tag, cls, "ok"] += first(u)
    c[tag, cls, "zeros"] += (D == 0) == (u == 0)
    for name, w in extra:
        c[tag, cls, name] += first(w)
    c[tag, cls, "plus"] += first(u, 3 + legendre(2 * p, 3))
    if D:
        a = f * 3 ** ((m + 1) % 2) // 2                                  # the squarefree part of f·3^(m+1)/2
        rhs = pow(2, (1 - m) % (p - 1), p) * pow(3, (m + 1) // 2, p) * pow(a, (p + 1) // 4, p) * u % p
        c[tag, cls, "signed"] += 1
        c[tag, cls, "sign"] += (D - epsilon(p, D) * rhs) % p == 0
        c[tag, cls, "sign1"] += (D - rhs) % p == 0


def hensel(c, r, mod):
    """the root mod `mod` of x² = c lifted from r mod p"""
    return (r - (r * r - c) * pow(2 * r, -1, mod)) % mod


def lifted(p):
    """the lift at p ≡ 7 mod 12: (D = 0, holds, without ρ, with s̃^(pm+1)); at p ≡ 11 mod 12, whether p | u(m′)"""
    mod, m = p * p, (p - 3) // 4
    n = p * m + (p - 1) // 2
    u = u_mod(n, mod)
    if p % 12 == 11:
        return p, u % p == 0
    D = count(2 * p, 1, 36) - count(2 * p, 4, 9)
    if D == 0:
        return p, True, u % mod == 0, False, False
    s = hensel(-3, pow(-3, (p + 1) // 4, p), mod)
    c2 = 2 * (-1) ** (m + 1)
    r = hensel(c2, pow(c2, (p + 1) // 4, p), mod)
    w = next(w for w in range(2, p) if (w * w + w + 1) % p == 0)
    w = (w - (w * w + w + 1) * pow(2 * w + 1, -1, mod)) % mod            # ω̃, a cube root of 1 mod p²
    a, b = next((a, b) for a in range(-p, p) for b in range(p) if a * a - a * b + b * b == p)
    rho = next(t for t in ((a + b * w) % mod, (a - b - b * w) % mod) if t % p)
    g = pow(rho, -((p - 1) // 2), mod) * legendre(rho, p) % mod
    sg = (-1) ** (((m + 1) // 2 + m) % 2) * epsilon(p, D)

    def rhs(e):
        return sg * pow(2, 1 - n, mod) * pow(s, e, mod) * r * u % mod
    return p, False, (D - rhs(n + 1) * g) % mod == 0, (D - rhs(n + 1)) % mod == 0, (D - rhs(p * m + 1) * g) % mod == 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1000)
    ap.add_argument("--wide", type=int, default=20000)
    ap.add_argument("--lift", type=int, default=400)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    with multiprocessing.Pool(args.jobs) as pool:
        lf = pool.map(lifted, sorted((p for p in range(7, args.lift, 4) if isprime(p)), reverse=True), 1)
    top = (args.max - 3) // 4
    u = scaled(top, (0, 0))
    v = scaled(top, (3, -3))
    assert all(x.denominator == 1 for x in u)
    c = Counter()
    for p in range(7, args.wide, 4):
        if not isprime(p):
            continue
        m = (p - 3) // 4
        D = count(2 * p, 1, 36) - count(2 * p, 4, 9)
        if p < args.max:

            def mod(x):
                return x.numerator * pow(x.denominator, -1, p) % p

            check(c, "exact", p, D, mod(u[m]), (("theta3", mod(v[m])), ("shift", mod(u[m - 1]))))
        check(c, "mod p", p, D, u_mod(m, p))
    print(f"(40) at the primes p ≡ 3 mod 4: u(m) exactly to p < {args.max}, an integer for every m ≤ {top}; "
          f"u(m) mod p to p < {args.wide}")
    print("  u(m)   class          primes  zero  first line  p | u(m) exactly at the zeros  second line  "
          "controls: θ₃³  u(m − 1)  3 + (2p/3)  ε = 1")
    for tag in ("exact", "mod p"):
        for cls in CLASSES:
            n, s = c[tag, cls], c[tag, cls, "signed"]
            t3 = f"{c[tag, cls, 'theta3']:4d}" if tag == "exact" else "   –"
            sh = f"{c[tag, cls, 'shift']:8d}" if tag == "exact" else "       –"
            print(f"  {tag:5s}  {cls:13s}  {n:6d}  {c[tag, cls, 'zero']:4d}  {c[tag, cls, 'ok']:5d}/{n:<5d}  "
                  f"{c[tag, cls, 'zeros']:5d}/{n:<5d}                   {c[tag, cls, 'sign']:5d}/{s:<5d}            "
                  f"{t3}  {sh}  {c[tag, cls, 'plus']:10d}  {c[tag, cls, 'sign1']:5d}")
    split = [x for x in lf if len(x) == 5]
    nz, zs = [x for x in split if not x[1]], [x for x in split if x[1]]
    inert = [x for x in lf if len(x) == 2]
    print(f"\n(18), lift of (40) mod p² at m′ = pm + (p − 1)/2, at the {len(split)} primes p ≡ 7 mod 12 below "
          f"{args.lift}: {sum(x[2] for x in nz)}/{len(nz)} with D ≠ 0; p² | u(m′) at {sum(x[2] for x in zs)}/{len(zs)} "
          "with D = 0")
    print(f"  controls: without ρ at {sum(x[3] for x in nz)}, s̃^(pm+1) for s̃^(m′+1) at {sum(x[4] for x in nz)}; "
          f"at p ≡ 11 mod 12, p | u(m′) at {sum(x[1] for x in inert)}/{len(inert)}")


if __name__ == "__main__":
    main()
