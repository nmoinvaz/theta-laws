"""Law 45: L(E^(p), 1) and L(E^(2p), 1) of 49a1 mod p at p ≡ 3 mod 4, from the square roots Z₄, Z₈ of (44).

E is 49a1, Ω is RVZ's period of (17), and Ω_E = 2πΩ/√7 is the real period of E. For d = p, 2p let
L(d) = √D L(E^(d), 1)/(2Ω_E), with D = 4p, 8p the discriminant of Q(√d), so L(p) = √(7p) L(E^(p), 1)/(2πΩ) and
L(2p) = √(14p) L(E^(2p), 1)/(2πΩ). With Dombrowsky's ternary forms (arXiv:2510.25251, Theorem 1.1)

    Q₄ = 28x² + y² + 14z² + 14xz,                Q₇ = 49x² + 2y² + 4z² + 2yz,
    Q₁₂ = 12x² + 3y² + 12z² + 2xy + 10xz + 2yz,  Q₁₃ = 17x² + 5y² + 5z² + 2xy − 2xz + 4yz,

let Θ(d) = (r_Q₄(d) − r_Q₇(d))/2 at (p/7) = 1 and (r_Q₁₂(d) − r_Q₁₃(d))/2 at (p/7) = −1, r_Q(d) the number of
representations. For p ≡ 3 mod 4 prime, p ≥ 11, m = (p − 3)/4, and Z₄(m), Z₈(m) the integers of (44),

    (45) L(d) = (3 − (p/7))/2 · Θ(d)²                                      d = p, 2p
         Z₄(m)² ≡ (p/7) (−7)^m L(p),   Z₈(m)² ≡ (p/7) (−7)^m L(2p)         (mod p)
         Z₄(m) ≡ −(−1)^{Θ(p)/2} σ Θ(p),   Z₈(m) ≡ −(−1)^{Θ(2p)/2} σ Θ(2p)   at (p/7) = 1
         Z₄(m) ≡ −σ Θ(p),                 Z₈(m) ≡ (−1)^m σ Θ(2p)             at (p/7) = −1
         Z₄(m) Θ(2p) ≡ (−1)^{m+1} Z₈(m) Θ(p)

with σ = (−7)^{m/2} at even m, and σ = (−7)^{(m−1)/2} (x/7) x/y at odd m, where p = x² + 7y², y ≡ 1 mod 4, at
(p/7) = 1. At (p/7) = −1, σ = (α²/√−7)^{(p+1)/4} in Z[α]/p = F_p², α = (1 + √−7)/2; σ lies in F_p and does not
change with α ↦ ᾱ. Θ(d) is even at (p/7) = 1. With (44) at k = (p + 1)/2, the second line says the central values
of ψ^p ⊗ (−4/·) and ψ^p ⊗ (−8/·) are, mod p, those of E^(p) and E^(2p).

Mod p², at (p/7) = 1, with m′ = pm + (p − 1)/2, so that 2m′ + 1 = p(2m + 1),

    (18) ρ₇^(−(p−1)/2) Z₄(m′) ≡ (−1)^(m + Θ(p)/2) s̃^m′ Θ(p),   ρ₇^(−(p−1)/2) Z₈(m′) ≡ −(−1)^(m + Θ(2p)/2) s̃^m′ Θ(2p)

where s̃ ≡ (x/7) x/y mod p, the root in σ, lifts to s̃² ≡ −7 mod p², and ρ₇ = (a/7)(a + b s̃)/2 with a² + 7b² = 4p,
signed so that ρ₇ ≢ 0 mod p. At (p/7) = −1, p divides Z₄(m′) and Z₈(m′).

The script takes Z₄(m), Z₈(m) mod p from taylor_quad() over F_p[√−7] and F_p[√7], L(E^(d), 1) from PARI's ellL1,
and r_Q(d) from the theta series of the four forms, at every prime p ≡ 3 mod 4 with 11 ≤ p < --max; Z₄(m′), Z₈(m′)
mod p² below --lift.

Controls: the count with the other class's forms; the second line without (−7)^m, without (p/7), and with the other
twist; the third without (−1)^{Θ/2}, and without (x/7); at (p/7) = −1, the square root (−2(−7)^m)^{(p+1)/4} that is a
square mod p for σ, and Z₈ without (−1)^m; the fourth without (−1)^{m+1}; the lift without ρ₇, and with
−(−1)^m s̃^(pm) for s̃^m′, which agrees mod p; the fourth line mod p² at (p/7) = −1.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/rvz7f.py [--max 20000] [--lift 500] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter
from fractions import Fraction

import numpy as np

from common import isprime, legendre
from rvz7d import E7, X7
from rvz7e import E34, X34
from taylor import taylor_quad

FORMS = {                                                               # a x² + b y² + c z² + d xy + e xz + f yz
    "Q4": (28, 1, 14, 0, 14, 0), "Q7": (49, 2, 4, 0, 0, 2),
    "Q12": (12, 3, 12, 2, 10, 2), "Q13": (17, 5, 5, 2, -2, 4),
}


def theta(form, N):
    """r_Q(n) for n ≤ N"""
    a, b, c, d, e, f = form
    G = np.array([[a, d / 2, e / 2], [d / 2, b, f / 2], [e / 2, f / 2, c]])
    Gi = np.linalg.inv(G)
    B = [math.isqrt(int(N * Gi[i, i])) + 2 for i in range(3)]           # |x_i| ≤ √(N (G⁻¹)_ii) on Q ≤ N
    Y, Z = np.meshgrid(np.arange(-B[1], B[1] + 1), np.arange(-B[2], B[2] + 1), indexing="ij")
    Y, Z = Y.ravel(), Z.ravel()
    base = b * Y * Y + c * Z * Z + f * Y * Z
    r = np.zeros(N + 1, dtype=np.int64)
    for x in range(-B[0], B[0] + 1):
        q = a * x * x + d * x * Y + e * x * Z + base
        r += np.bincount(q[q <= N], minlength=N + 1)[: N + 1]
    return r


def lalg(p):
    """L(d) for d = p, 2p, as fractions"""
    try:
        import cypari2
        pari = cypari2.Pari(sizemax=4 * 10**9)
        pari.set_real_precision(40)
        E = pari.ellinit([1, -1, 0, -2, -1])
        om = pari.real(E.omega()[0])
        rvz = pari("gamma(1/7)*gamma(2/7)*gamma(4/7)/(4*Pi^2)")
        assert abs(float(om - 2 * pari.Pi() * rvz / pari.sqrt(7))) < 1e-30
        out = []
        for d in (p, 2 * p):
            D = pari.quaddisc(d)
            Ed = pari.ellinit(pari.elltwist(E, D))
            v = pari.ellL1(Ed) * pari.sqrt(D) / (2 * om)
            q = pari.bestappr(v, 10**9)
            assert abs(float(v - q)) < 1e-25, (d, v)
            out.append(str(q))
        return p, out
    except Exception as e:                                              # PARI errors do not unpickle in the pool
        return p, str(e)


def zk(k, mod):
    """Z₄(k), Z₈(k) mod `mod`"""
    a, b = taylor_quad(k, mod, -7, X34, E34, (0, 0), Fraction(3, 2))
    z4 = pow(8, k, mod) * (pow(-7, k // 2, mod) * a if k % 2 == 0 else pow(-7, (k + 1) // 2, mod) * b) % mod
    a, b = taylor_quad(k, mod, 7, X7, E7, (0, 0), Fraction(3, 2))
    z8 = pow(128, k, mod) * (pow(7, k // 2, mod) * a if k % 2 == 0 else pow(7, (k + 1) // 2, mod) * b) % mod
    return z4, z8


def z(p):
    """Z₄(m), Z₈(m) mod p"""
    return zk((p - 3) // 4, p)


def zlift(p):
    """Z₄(m′), Z₈(m′) mod p² at m′ = pm + (p − 1)/2"""
    return zk((p * p - p - 2) // 4, p * p)


def xy(p):
    """p = x² + 7y² with y ≡ 1 mod 4, at (p/7) = 1"""
    y = next(y for y in range(1, math.isqrt(p // 7) + 1) if math.isqrt(p - 7 * y * y) ** 2 == p - 7 * y * y)
    return math.isqrt(p - 7 * y * y), (y if y % 4 == 1 else -y)


def sigma(p, m, sign7=True):
    """σ of (45) at (p/7) = 1"""
    if m % 2 == 0:
        return pow(-7, m // 2, p)
    x, y = xy(p)
    return pow(-7, (m - 1) // 2, p) * (legendre(x, 7) if sign7 else 1) * x * pow(y, -1, p) % p


def roots(p):
    """s̃ ≡ (x/7) x/y with s̃² ≡ −7 mod p², and ρ₇ = (a/7)(a + b s̃)/2 ≢ 0 mod p with a² + 7b² = 4p"""
    mod = p * p
    x, y = xy(p)
    r = legendre(x, 7) * x * pow(y, -1, p) % p
    s = (r - (r * r + 7) * pow(2 * r, -1, mod)) % mod                    # Hensel step from mod p to mod p²
    b = next(b for b in range(1, math.isqrt(4 * p // 7) + 1) if math.isqrt(4 * p - 7 * b * b) ** 2 == 4 * p - 7 * b * b)
    a = math.isqrt(4 * p - 7 * b * b)
    rho = next(v for v in (legendre(a, 7) * (a + c * s) * pow(2, -1, mod) % mod for c in (b, -b)) if v % p)
    return s, rho


def sigma_inert(p):
    """σ of (45) at (p/7) = −1: (α²/√−7)^((p+1)/4) in F_p[√−7], α = (1 + √−7)/2"""
    def mul(u, v):
        return (u[0] * v[0] - 7 * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p

    h = pow(2, -1, p)
    a2 = mul((h, h), (h, h))
    x = mul(a2, (0, -pow(7, -1, p)))                                    # 1/√−7 = −√−7/7
    r, e = (1, 0), (p + 1) // 4
    while e:
        if e & 1:
            r = mul(r, x)
        x = mul(x, x)
        e >>= 1
    assert r[1] == 0
    return r[0]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--lift", type=int, default=500)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    ps = [p for p in range(11, args.max, 4) if isprime(p)]
    lp = sorted((p for p in ps if p < args.lift), reverse=True)           # the largest first, as they take longest
    with multiprocessing.Pool(args.jobs) as pool:
        L = dict(pool.map(lalg, ps))
        Z = dict(zip(ps, pool.map(z, ps)))
        Zl = dict(zip(lp, pool.map(zlift, lp, 1)))
    bad = [p for p in ps if isinstance(L[p], str)]
    assert not bad, (bad[:3], L[bad[0]] if bad else None)
    th = {k: theta(v, 2 * args.max) for k, v in FORMS.items()}
    c = Counter()
    for p in ps:
        m = (p - 3) // 4
        cls = legendre(p, 7)
        cl = "+" if cls == 1 else "−"
        own, other = (("Q4", "Q7"), ("Q12", "Q13")) if cls == 1 else (("Q12", "Q13"), ("Q4", "Q7"))
        T = [(int(th[own[0]][d]) - int(th[own[1]][d])) // 2 for d in (p, 2 * p)]
        To = [(int(th[other[0]][d]) - int(th[other[1]][d])) // 2 for d in (p, 2 * p)]
        k = Fraction(3 - cls, 2)
        for i in (0, 1):
            x, zz, t = Fraction(L[p][i]), Z[p][i], T[i]

            def mod(q):
                return q.numerator * pow(q.denominator, -1, p) % p

            def sq(lv, sign=cls, g=-7):
                return (zz * zz - sign * pow(g, m, p) * mod(lv)) % p == 0

            key = (i, cl)
            c[key] += 1
            c[key, "L = 0"] += x == 0
            c[key, "count"] += x == k * t * t
            c[key, "count other"] += x == k * To[i] ** 2
            c[key, "sq"] += sq(x)
            c[key, "sq zeros"] += (x == 0) == (zz == 0)
            c[key, "sq no g"] += sq(x, g=1)
            c[key, "sq no sign"] += sq(x, sign=1)
            c[key, "sq other"] += sq(Fraction(L[p][1 - i]))
            if cls == 1:
                c[key, "Θ even"] += t % 2 == 0
                if t % p:
                    s = sigma(p, m)
                    c[key, "sign n"] += 1
                    c[key, "sign"] += (zz + (-1) ** (t // 2) * s * t) % p == 0
                    c[key, "sign no 2"] += (zz + s * t) % p == 0
                    if m % 2:
                        c[key, "sign n odd"] += 1
                        c[key, "sign no (x/7)"] += (zz + (-1) ** (t // 2) * sigma(p, m, False) * t) % p == 0
            elif t % p:
                s = sigma_inert(p)
                e = -1 if i == 0 else (-1) ** m
                qr = pow(-2 * pow(-7, m, p), (p + 1) // 4, p)
                c[key, "sign n"] += 1
                c[key, "sign"] += (zz - e * s * t) % p == 0
                c[key, "sign qr"] += (zz - e * qr * t) % p == 0
                c[key, "sign no (-1)^m"] += (zz + s * t) % p == 0
        if T[0] % p and T[1] % p:
            c[cl, "prod n"] += 1
            c[cl, "prod"] += (Z[p][0] * T[1] - (-1) ** (m + 1) * Z[p][1] * T[0]) % p == 0
            c[cl, "prod no sign"] += (Z[p][0] * T[1] - Z[p][1] * T[0]) % p == 0
    for p in ps:
        if legendre(p, 7) == 1:
            c["ρ₇ n"] += 1
            c["ρ₇ ≡ 1"] += pow(roots(p)[1], (p - 1) // 2, p) == 1
    for p in sorted(lp):
        P2, m, k = p * p, (p - 3) // 4, (p * p - p - 2) // 4
        cls = legendre(p, 7)
        cl = "+" if cls == 1 else "−"
        own = ("Q4", "Q7") if cls == 1 else ("Q12", "Q13")
        T = [(int(th[own[0]][d]) - int(th[own[1]][d])) // 2 for d in (p, 2 * p)]
        z4, z8 = Zl[p]
        c["lift", cl] += 1
        if T[0] and T[1]:
            c["lift prod n", cl] += 1
            c["lift prod", cl] += (z4 * T[1] - (-1) ** m * z8 * T[0]) % P2 == 0
        if cls == -1:
            c["lift p |", 0] += z4 % p == 0
            c["lift p |", 1] += z8 % p == 0
            continue
        s, rho = roots(p)
        rf = pow(rho, -((p - 1) // 2), P2)
        for i, (zz, t, e) in enumerate(((z4, T[0], 1), (z8, T[1], -1))):
            sg = e * (-1) ** ((m + t // 2) % 2)
            key = ("lift", i)
            if t == 0:
                c[key, "zero n"] += 1
                c[key, "zero"] += zz % P2 == 0
                continue
            law = sg * pow(s, k, P2) * t % P2
            c[key, "n"] += 1
            c[key, "holds"] += (rf * zz - law) % P2 == 0
            c[key, "no ρ"] += (zz - law) % P2 == 0
            c[key, "pm"] += (rf * zz + (-1) ** m * sg * pow(s, p * m, P2) * t) % P2 == 0
    print(f"(45) at the {len(ps)} primes p ≡ 3 mod 4 with 11 ≤ p < {args.max}")
    print("  d    (p/7)  primes  L = 0  count      control  second line  Z = 0 exactly at L = 0  "
          "controls: no (−7)^m  no (p/7)  other twist")
    for i in (0, 1):
        for cl in "+−":
            k = (i, cl)
            n = c[k]
            print(f"  {['p', '2p'][i]:3s}  {cl:5s}  {n:6d}  {c[k, 'L = 0']:5d}  {c[k, 'count']:4d}/{n:<4d}  "
                  f"{c[k, 'count other']:7d}  {c[k, 'sq']:5d}/{n:<5d}  {c[k, 'sq zeros']:5d}/{n:<5d}             "
                  f"{c[k, 'sq no g']:19d}  {c[k, 'sq no sign']:8d}  {c[k, 'sq other']:11d}")
    print("\n  third line, (p/7) = 1, at Θ(d) ≢ 0 mod p")
    print("  d    Θ(d) even  sign       controls: no (−1)^{Θ/2}  no (x/7), odd m")
    for i in (0, 1):
        k = (i, "+")
        print(f"  {['p', '2p'][i]:3s}  {c[k, 'Θ even']:4d}/{c[k]:<4d}  {c[k, 'sign']:4d}/{c[k, 'sign n']:<4d}"
              f"  {c[k, 'sign no 2']:24d}  {c[k, 'sign no (x/7)']:8d}/{c[k, 'sign n odd']}")
    print("\n  third line, (p/7) = −1, at Θ(d) ≢ 0 mod p")
    print("  d    sign       controls: square root that is a square  no (−1)^m")
    for i in (0, 1):
        k = (i, "−")
        print(f"  {['p', '2p'][i]:3s}  {c[k, 'sign']:4d}/{c[k, 'sign n']:<4d}  {c[k, 'sign qr']:34d}  "
              f"{c[k, 'sign no (-1)^m'] if i else '':>9}")
    print("\n  fourth line, at Θ(p) Θ(2p) ≢ 0 mod p")
    print("  (p/7)  holds      control: no (−1)^{m+1}")
    for cl in "+−":
        print(f"  {cl:5s}  {c[cl, 'prod']:4d}/{c[cl, 'prod n']:<4d}  {c[cl, 'prod no sign']:22d}")
    print(f"\n  (18), lift mod p² at m′ = pm + (p − 1)/2, (p/7) = 1, below {args.lift}: {c['lift', '+']} primes; "
          f"ρ₇^((p−1)/2) ≡ 1 mod p at {c['ρ₇ ≡ 1']}/{c['ρ₇ n']} below {args.max}")
    print("  d    holds    p² | Z(m′) at Θ(d) = 0   controls: no ρ₇  −(−1)^m s̃^(pm) for s̃^m′")
    for i in (0, 1):
        k = ("lift", i)
        print(f"  {['p', '2p'][i]:3s}  {c[k, 'holds']:3d}/{c[k, 'n']:<3d}  {c[k, 'zero']:9d}/{c[k, 'zero n']:<10d}"
              f"  {c[k, 'no ρ']:15d}  {c[k, 'pm']:24d}")
    print(f"  (p/7) = −1, below {args.lift}: p | Z₄(m′) at {c['lift p |', 0]}/{c['lift', '−']}, "
          f"p | Z₈(m′) at {c['lift p |', 1]}/{c['lift', '−']}")
    print("  fourth line mod p², Z₄(m′) Θ(2p) ≡ (−1)^m Z₈(m′) Θ(p), at Θ(p) Θ(2p) ≠ 0: "
          + ", ".join(f"(p/7) = {cl}1: {c['lift prod', cl]}/{c['lift prod n', cl]}" for cl in "+−"))


if __name__ == "__main__":
    main()
