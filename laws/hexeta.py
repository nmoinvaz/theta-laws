"""Law 40: I(2p) − J(2p) mod p at p ≡ 3 mod 4, from the Taylor coefficients of η³ at √−3.

Let T_m = ∂^m η³(√−3)/(η³(√−3)·θ₃(√−3)^(4m)), with ∂ the non-holomorphic derivative on weight 3/2, as in taylor.py.
Then u(m) = (32√3)^m·T_m is an integer: 1, 3, −15, 3, 513, −25245, −99279, … With I, J of (29), D = I(2p) − J(2p)
and m = (p − 3)/4,

    (40) D² ≡ 6 (3 − (2p/3)) (3/4)^m u(m)²   (mod p),   p ≡ 3 mod 4
         D ≡ ε · 2^(1−m) · 3^⌊(m+1)/2⌋ · √a · u(m)   (mod p)

with a the squarefree part of (3 − (2p/3))·3^(m+1)/2, so a = 1, 3, 2 or 6, and √a ≡ a^((p+1)/4). At p ≡ 11 mod 12,
ε = 1 if D ≡ 8 mod 16 and −1 if D ≡ 0 mod 16, so the sign is the 2-adic level of D. At p ≡ 7 mod 12,
ε = (−1)^(h(h−2)/8) for p = h² + 3v² with h ≡ 1 mod 3.

The script computes u(m) exactly and checks both lines at every prime p ≡ 3 mod 4 with 7 ≤ p < --max. Below --wide
it checks them again with u(m) mod p, from taylor_quad() over F_p[√3].

Controls: θ₃³ for η³, with ϑ log θ₃³ = (X − Y)/8; u(m − 1) for u(m); 3 + (2p/3) for 3 − (2p/3); in the second line,
ε = 1 throughout.

usage: uv run --with numpy --with mpmath python laws/hexeta.py [--max 1000] [--wide 20000]
"""

import argparse
import math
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1000)
    ap.add_argument("--wide", type=int, default=20000)
    args = ap.parse_args()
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


if __name__ == "__main__":
    main()
