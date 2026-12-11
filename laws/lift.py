"""Law 18: (5), (6), (11), (12), (15), (16) and (21)–(25) mod p², with Taylor index pm and the unit root of Frobenius.

The rule: replace m = (p − 1)/4 by pm in every exponent and index, lift each root mod p to a root mod p², and multiply
the Taylor side by ρ^(−(p−1)/2), where ρ is the unit root of Frobenius at p: π(r̃) over Z[i], with π primary of norm p
and r̃² ≡ −1 mod p² chosen so that π(r̃) ≢ 0 mod p; a + bω̃ over Z[ω], for a + bω of norm p and ω̃ ≡ (−1 + s̃ĩ)/2, where
any associate gives the same ρ^((p−1)/2). Then, mod p²:

    (5), (6)  A − 2B ≡ −2 (−1)^((p−1)/8) ρ^(−(p−1)/2) T_θ₃(i) at pm,   C − 2D ≡ −2 · 8^(pm) ρ^(−(p−1)/2) T_θ₄(i) at pm
    (11)      2s̃ M_p ≡ (3/ĩ)^(pm) ρ^(−(p−1)/2) T_θ₄(√−3) at pm,   M_p = √c₂ (M_p/√c₂), √3 ↦ s̃, ĩ lifts ((p−1)/2)!
    (12)      2 M'_p ≡ (3/2ĩ)^(pm) ρ^(−(p−1)/2) T_θ₃(√−3) at pm,   s ≡ −i(2ω + 1) mod q, both i
    (16)      (A − 2B)_np ≡ r̃^(pm) π_n(r̃)^(2pm) E⁺_pm(n)(r̃) ρ^(−(p−1)/2)
              (C − 2D)_np ≡ 2^(−pm) π_n(r̃)^(2pm) E⁻_pm(n)(r̃) ρ^(−(p−1)/2)
    (15)      t_p ≡ −Γ_p(2/3) (2ω̃ + 1)^((p(p−1)−9)/3) B_(p(p−1)/9) ρ^(2(p−1)²/3)   (mod π̄₁²),  m = (p − 1)/9

    (21)      ε t'_p ≡ −(2ω̃ + 1)^((p(p−1)−18)/6) B_(p(p−1)/18) ρ^((p−1)²/3) / (−Γ_p(2/3))   (mod π̄₁²)

    (22)      9T ≡ B_(p(p−1)/36) B_(5p(p−1)/36) ρ^(−(p−1))   (mod p²),  p ≡ 1 mod 36
    (23)      T ≡ σ (−3)^(3n₁) c_n₁ c_n₅ ρ^(−(p−1))   (mod p²),  p ≡ 19 mod 36,  n₁ = (p(p−1) − 6)/12,  n₅ = 5n₁ + 2

    (24), (25)  8U ≡ T_θ₃(i) at pm · T_θ₃(i) at 3pm · ρ^(−(p−1)),  2W ≡ T_θ₄(i) at pm · T_θ₄(i) at 3pm · ρ^(−(p−1))
                (mod p²),  m = (p − 1)/8

In (15) and (21) the factorial ((p−1)/3)! becomes −Γ_p(2/3), Morita's p-adic Gamma, and ρ = π₁(ω̃) enters as
(ρ^(p−1))^(−2/3), which is ρ^(2(p−1)²/3) mod p², and as (ρ^(p−1))^(−1/3), which is ρ^((p−1)²/3). In every law the
exponent is −2k/(p − 1) for the Taylor index k: (p − 1)/4 in the theta laws, (p − 1)/3 for B_((p−1)/9) =
a_((p−1)/3)(0) in (15), and (p − 1)/6 for B_((p−1)/18) in (21). In (22) the indices are (p − 1)/12 and 5(p − 1)/12,
so the exponent is −1, and the factorials of its two factors cancel. In (23), mod p, the indices (p − 7)/12 =
((p − 1) − 6)/12 and (5p − 11)/12 = (5(p − 1) − 6)/12 and the exponent (p − 7)/4 of −3 contain p − 1, which becomes
p(p − 1). The exponent of ρ is −1, as in (22), if each index k of the odd character counts as 2k + 1: (p − 1)/6 +
5(p − 1)/6 = p − 1. In (24) and (25) the indices are (p − 1)/8 and 3(p − 1)/8, and the exponent is again −1.

Controls: ρ^((p−1)/2) replaced by its residue ±1, and at (15) ρ left out; at (15) also ±((p−1)/3)! for −Γ_p(2/3);
at (21) ρ left out, and the exponents −2/3 of (15) and −1/2 of the theta laws in place of −1/3;
at (22), (23), (24) and (25) ρ left out, and the exponents −1/2 and +1 in place of −1; at (23) also (−3)^((p−7)/4)
not lifted;
at (5) and (6) also ρ replaced by (2/p)·H, with
H = E_{p−1}(i)/θ₃(i)^(2(p−1)) from the Weierstrass recurrence of Z[i], where G₆ = 0. That is Katz's normalization,
and it agrees with ρ mod p.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/lift.py [--max 300] [--hex 200] [--cubic 640]
           [--sextic 440] [--odd 440] [--quartic 420] [--bases 5,13,17] [--primes 5,13,17,29]
"""

import argparse
import math
from fractions import Fraction

from common import isprime, legendre
from cubic import gauss3, rosu, rvz_b
from hexagon import W, sign4
from hexagon import primary as primary3
from hexagonal_sign import integers
from quartic import TH4, point, theta
from sextic import normal, rvz_c, sums
from square import TH3, ggcd, primary, tunnell
from taylor import LOG3, LOG4, at_i, at_r3
from twisted import sequences


def bernoulli(n):
    """B_0, …, B_n"""
    b = [Fraction(1)]
    for k in range(1, n + 1):
        b.append(-sum(math.comb(k + 1, j) * b[j] for j in range(k)) / (k + 1))
    return b


def hasse(p, bern):
    """H = E_{p−1}(i)/θ₃(i)^(2(p−1)) exactly"""
    n = (p - 1) // 2
    c = {2: Fraction(1), 3: Fraction(0)}                 # c_k/c_2^(k/2), ℘ = z⁻² + Σ c_k z^(2k−2), c_3 = 5G₆ = 0
    for k in range(4, n + 1):
        c[k] = Fraction(3, (2 * k + 1) * (k - 3)) * sum(c[j] * c[k - j] for j in range(2, k - 1))
    g = (c[n] / (2 * n - 1)) / Fraction(1, 3) ** ((p - 1) // 4)     # G_{p−1}/G₄^((p−1)/4), c_2 = 3G₄
    two_zeta = (-1) ** (n + 1) * bern[p - 1]             # 2ζ(p − 1) = (2π)^(p−1)·this/(p − 1)!
    return g * Fraction(1, 60) ** ((p - 1) // 4) * math.factorial(p - 1) / (2 ** (p - 1) * two_zeta)


def hensel(a, r, mod):
    """the root of x² ≡ a mod p² that lifts r"""
    return (r - (r * r - a) * pow(2 * r, -1, mod)) % mod


def unit_i(p, pi_, r, mod):
    """ρ = π(r̃) over Z[i], using π̄ where π(r) ≡ 0 mod p"""
    w = pi_ if (pi_[0] + pi_[1] * r) % p else (pi_[0], -pi_[1])
    return (w[0] + w[1] * hensel(-1, r, mod)) % mod


def gamma_p(x, p, mod):
    """Morita's Γ_p at the integer x ≥ 1, mod p²: (−1)^x times the product of 1 ≤ j < x prime to p"""
    out = 1
    for j in range(1, x):
        if j % p:
            out = out * j % mod
    return (-1) ** x * out % mod


def factors(rho, p, mod):
    """ρ^(−(p−1)/2) mod p², and its residue ±1 for the control"""
    g = pow(rho, (p - 1) // 2, mod)
    return pow(g, -1, mod), 1 if g % p == 1 else mod - 1


class Tally:
    def __init__(self):
        self.c = {}

    def add(self, key, value, law, *controls):
        row = self.c.setdefault((key, value == 0), [0, 0] + [0] * len(controls))
        row[0] += 1
        row[1] += law
        for j, ok in enumerate(controls):
            row[2 + j] += value != 0 and ok

    def line(self, name, key, where, labels):
        n = self.c.get((key, False), [0, 0] + [0] * len(labels))
        z = self.c.get((key, True), [0, 0])
        ctl = "; ".join(f"{lab}: {n[2 + j]}" for j, lab in enumerate(labels))
        return (f"(18) {name}, {where}: {n[1]} of {n[0]} nonzero; p² divides the right side at {z[1]} of {z[0]} "
                f"zeros. Controls on the nonzero: {ctl}")


def congruent(top, t):
    bern = bernoulli(top)
    for p in (p for p in range(5, top, 4) if isprime(p)):
        mod, m = p * p, (p - 1) // 4
        h = hasse(p, bern)
        hm = h.numerator * pow(h.denominator, -1, mod) % mod
        s = legendre(2, p)
        u, v = tunnell(p)
        b = next(b for b in range(0, 2 * mod, 2) if (b * b + 1) % mod == 0)
        pi_ = primary(ggcd((b, -1), (p, 0)))
        r0 = next(r for r in range(2, p) if r * r % p == p - 1)
        t3 = at_i(p * m, mod, LOG3) if p % 8 == 1 else None
        t4 = at_i(p * m, mod, LOG4)
        for r in (r0, p - r0):
            rho = unit_i(p, pi_, r, mod)
            assert (rho - s * hm) % p == 0
            g, res = factors(rho, p, mod)
            gk, _ = factors(s * hm % mod, p, mod)
            if t3 is not None:
                f = -2 * (-1) ** ((p - 1) // 8) * t3
                t.add("5", u, (f * g - u) % mod == 0, (f * res - u) % mod == 0, (f * gk - u) % mod == 0)
            f = -2 * pow(8, p * m, mod) * t4
            t.add("6", v, (f * g - v) % mod == 0, (f * res - v) % mod == 0, (f * gk - v) % mod == 0)


def hexagonal(top, t):
    for p in (p for p in range(13, top, 12) if isprime(p)):
        mod, m = p * p, (p - 1) // 4
        i0 = math.factorial((p - 1) // 2) % p
        s0 = next(x for x in range(2, p) if x * x % p == 3)
        a, b = next((a, b) for a in range(-p, p) for b in range(p) if a * a - a * b + b * b == p)
        t4 = {s: at_r3(p * m, mod, hensel(3, s, mod), LOG4) for s in (s0, p - s0)}
        t3 = {s: at_r3(p * m, mod, hensel(3, s, mod), LOG3) for s in (s0, p - s0)}

        def rho(it, st):
            w = (-1 + st * it) * pow(2, -1, mod) % mod
            return next(v for v in ((a + b * w) % mod, (a - b - b * w) % mod) if v % p)    # a + bω or a + bω̄

        for j, bb in enumerate(c for c in range(1, 2 * mod, 2) if (c * c + 3) % (4 * mod) == 0):
            got = integers(p, bb)
            if got is None:
                continue
            mint, mh, wq = got
            if j == 0:
                it = hensel(-1, i0, mod)
                for s in (s0, p - s0):
                    st = hensel(3, s, mod)
                    lhs = 2 * st * mint * (st if p % 8 == 1 else 1) % mod
                    f = pow(3, p * m, mod) * pow(pow(it, p * m, mod), -1, mod) * t4[s] % mod
                    g, res = factors(rho(it, st), p, mod)
                    t.add("11", mint, (f * g - lhs) % mod == 0, (f * res - lhs) % mod == 0)
            for i in (i0, p - i0):
                s = -i * (2 * wq + 1) % p
                it, st = hensel(-1, i, mod), hensel(3, s, mod)
                f = pow(3, p * m, mod) * pow(pow(2 * it, p * m, mod), -1, mod) * t3[s] % mod
                g, res = factors(rho(it, st), p, mod)
                t.add("12", mh, (f * g - 2 * mh) % mod == 0, (f * res - 2 * mh) % mod == 0)


def twisted(bases, primes, t):
    for n in bases:
        ps = [p for p in primes if p != n]
        seq = sequences(n, max(p * (p - 1) // 4 for p in ps))
        pin = seq["pi"]
        for p in ps:
            mod, m = p * p, (p - 1) // 4
            u, v = tunnell(n * p)
            b = next(b for b in range(0, 2 * mod, 2) if (b * b + 1) % mod == 0)
            pi_ = primary(ggcd((b, -1), (p, 0)))
            r0 = next(r for r in range(2, p) if r * r % p == p - 1)
            i16 = pow(16, -p * m % (p * (p - 1)), mod)
            for r in (r0, p - r0):
                rt = hensel(-1, r, mod)
                g, res = factors(unit_i(p, pi_, r, mod), p, mod)
                pn = pow((pin[0] + pin[1] * rt) % mod, 2 * p * m, mod)
                units = (pow(rt, p * m, mod), pow(2, -p * m % (p * (p - 1)), mod))
                for key, val, unit in (("16+", u, units[0]), ("16−", v, units[1])):
                    re, im = seq["odd" if key == "16+" else "even"][p * m]
                    f = unit * pn * (re + rt * im) * i16 % mod
                    t.add(key, val, (f * g - val) % mod == 0, (f * res - val) % mod == 0)


def cubic(top, t):
    for p in (p for p in range(19, top, 18) if isprime(p)):
        a, b = primary3(p)
        rp, _, w1 = rosu(p, a, b)
        mod, m = p * p, (p - 1) // 9
        wb = w1 * w1 % p                                            # ω mod π̄₁
        wt = wb
        for _ in range(3):
            wt = (wt - (wt * wt + wt + 1) * pow(2 * wt + 1, -1, mod)) % mod
        rho = next(v for v in ((-(a + b * wt)) % mod, (-(a + b * (-1 - wt))) % mod) if v % p)
        g = -gamma_p(2 * pow(3, -1, mod) % mod, p, mod)
        core = pow((2 * wt + 1) % mod, (p * (p - 1) - 9) // 3, mod) * rvz_b(p * m, mod) % mod
        law = g * core * pow(rho, 2 * (p - 1) ** 2 // 3, mod) % mod
        if round(abs(rp) ** 2 / (27 * p ** (2 / 3))) == 0:
            t.add("15", 0, law == 0)
            continue
        gs = gauss3(p, wb)
        tp = round((rp * p ** (2 / 3) / (3j * math.sqrt(3) * gs * gs * W ** (((a + 1) // 3) % 3))).real)
        f = math.factorial((p - 1) // 3) % mod
        fact = any((sg * f * core * pow(rho, 2 * (p - 1) ** 2 // 3, mod) - tp) % mod == 0 for sg in (1, -1))
        t.add("15", tp, (law - tp) % mod == 0, (g * core - tp) % mod == 0, fact)


def cubic2(top, t):
    for p in (p for p in range(19, top, 18) if isprime(p)):
        a, b = primary3(p)
        _, rc, w1 = rosu(p, a, b)
        mod = p * p
        wb = w1 * w1 % p                                            # ω mod π̄₁
        wt = wb
        for _ in range(3):
            wt = (wt - (wt * wt + wt + 1) * pow(2 * wt + 1, -1, mod)) % mod
        rho = next(v for v in ((-(a + b * wt)) % mod, (-(a + b * (-1 - wt))) % mod) if v % p)
        g = -gamma_p(2 * pow(3, -1, mod) % mod, p, mod)
        core = -pow((2 * wt + 1) % mod, (p * (p - 1) - 18) // 6, mod) * rvz_b(p * (p - 1) // 18, mod) \
            * pow(g, -1, mod) % mod
        law = core * pow(rho, (p - 1) ** 2 // 3, mod) % mod
        if round(abs(rc) ** 2 / (27 * p ** (1 / 3))) == 0:
            t.add("21", 0, law == 0)
            continue
        gs = gauss3(p, wb)
        tq = sign4((-a, -b)) * round((rc * p ** (1 / 3) / (3j * math.sqrt(3) * gs * W ** ((-(a + 1) // 3) % 3))).real)
        t.add("21", tq, (law - tq) % mod == 0, (core - tq) % mod == 0,
              (core * pow(rho, 2 * (p - 1) ** 2 // 3, mod) - tq) % mod == 0,
              (core * pow(rho, (p - 1) ** 2 // 2, mod) - tq) % mod == 0)


def rho3(p, a, b, mod):
    """ρ = a + bω̃ mod p² for the root ω̃ where it is a unit, ω̃ lifted from ω mod π̄₁"""
    _, _, w1 = rosu(p, a, b)
    wt = w1 * w1 % p                                                # ω mod π̄₁
    for _ in range(3):
        wt = (wt - (wt * wt + wt + 1) * pow(2 * wt + 1, -1, mod)) % mod
    return next(v for v in ((-(a + b * wt)) % mod, (-(a + b * (-1 - wt))) % mod) if v % p)


def sextic(top, t):
    for p in (p for p in range(37, top, 36) if isprime(p)):
        a, b = primary3(p)
        (r1, r5), pib, _ = sums(p, False)
        T = round((r1 * r5 / (9 * pib)).real)
        mod = p * p
        rho = rho3(p, a, b, mod)
        core = rvz_b(p * (p - 1) // 36, mod) * rvz_b(5 * p * (p - 1) // 36, mod) % mod
        law = core * pow(rho, -(p - 1), mod) % mod
        if T == 0:
            t.add("22", 0, law == 0)
            continue
        half = core * pow(rho, -((p - 1) // 2), mod) % mod
        t.add("22", T, (law - 9 * T) % mod == 0, (core - 9 * T) % mod == 0, (half - 9 * T) % mod == 0,
              (core * pow(rho, p - 1, mod) - 9 * T) % mod == 0)


def sextic_odd(top, t):
    for p in (p for p in range(19, top, 36) if isprime(p)):
        a, b = primary3(p)
        (r1, r5), pib, _ = sums(p, True, normal(p))
        T = round((r1 * r5 / (4 * pib)).real)
        sig = -sign4((-a, -b))
        mod = p * p
        rho = rho3(p, a, b, mod)
        n1 = (p * (p - 1) - 6) // 12
        core = sig * pow(-3, 3 * n1, mod) * rvz_c(n1, mod) * rvz_c(5 * n1 + 2, mod) % mod
        law = core * pow(rho, -(p - 1), mod) % mod
        if T == 0:
            t.add("23", 0, law == 0)
            continue
        half = core * pow(rho, -((p - 1) // 2), mod) % mod
        t.add("23", T, (law - T) % mod == 0, (core - T) % mod == 0, (half - T) % mod == 0,
              (core * pow(rho, p - 1, mod) - T) % mod == 0, (law * pow(-3, (p - 7) // 4 - 3 * n1, mod) - T) % mod == 0)


def quartic(top, t):
    for p in (p for p in range(17, top, 8) if isprime(p)):
        b, pi_ = point(p)
        r = (-pi_[0] * pow(pi_[1], -1, p)) % p                    # i mod π
        mod, m = p * p, (p - 1) // 8
        rho = unit_i(p, pi_, r, mod)
        for key, half, nrm, f, lin in (("24", False, 8 * TH3 ** 2, 8, LOG3), ("25", True, 2 * TH4 ** 2, 2, LOG4)):
            v = theta(p, b, r, 1, half) * theta(p, b, r, 3, half) / (nrm * complex(*pi_))
            v = f * round(v.real)
            core = at_i(p * m, mod, lin) * at_i(3 * p * m, mod, lin) % mod
            law = core * pow(rho, -(p - 1), mod) % mod
            if v == 0:
                t.add(key, 0, law == 0)
                continue
            half_ = core * pow(rho, -((p - 1) // 2), mod) % mod
            t.add(key, v, (law - v) % mod == 0, (core - v) % mod == 0, (half_ - v) % mod == 0,
                  (core * pow(rho, p - 1, mod) - v) % mod == 0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=300)
    ap.add_argument("--hex", type=int, default=200)
    ap.add_argument("--cubic", type=int, default=640)
    ap.add_argument("--sextic", type=int, default=440)
    ap.add_argument("--odd", type=int, default=440)
    ap.add_argument("--quartic", type=int, default=420)
    ap.add_argument("--bases", default="5,13,17")
    ap.add_argument("--primes", default="5,13,17,29")
    args = ap.parse_args()
    t = Tally()
    congruent(args.max, t)
    hexagonal(args.hex, t)
    cubic(args.cubic, t)
    cubic2(args.cubic, t)
    sextic(args.sextic, t)
    sextic_odd(args.odd, t)
    quartic(args.quartic, t)
    twisted([int(x) for x in args.bases.split(",")], [int(x) for x in args.primes.split(",")], t)
    print(f"H = E_(p−1)(i)/θ₃(i)^(2(p−1)) is a p-adic unit and ρ ≡ (2/p) H mod p at every prime 5 ≤ p < {args.max}")
    res, katz = "residue ±1 for ρ^((p−1)/2)", "(2/p) H for ρ"
    print(t.line("lift of (5), A − 2B", "5", f"p ≡ 1 mod 8 below {args.max}, both r̃", [res, katz]))
    print(t.line("lift of (6), C − 2D", "6", f"p ≡ 1 mod 4 below {args.max}, both r̃", [res, katz]))
    print(t.line("lift of (11), M_p", "11", f"p ≡ 1 mod 12 below {args.hex}, both s̃", [res]))
    print(t.line("lift of (12), M'_p", "12", f"(p, b) with p ≡ 1 mod 12 below {args.hex}, both i", [res]))
    print(t.line("lift of (15), t_p", "15", f"p ≡ 1 mod 9 below {args.cubic}", ["no ρ", "±((p−1)/3)! for −Γ_p(2/3)"]))
    print(t.line("lift of (21), t'_p", "21", f"p ≡ 1 mod 9 below {args.cubic}",
                 ["no ρ", "(ρ^(p−1))^(−2/3) of (15)", "(ρ^(p−1))^(−1/2) of the theta laws"]))
    print(t.line("lift of (22), T", "22", f"p ≡ 1 mod 36 below {args.sextic}",
                 ["no ρ", "(ρ^(p−1))^(−1/2) of the theta laws", "(ρ^(p−1))^(+1)"]))
    print(t.line("lift of (23), T", "23", f"p ≡ 19 mod 36 below {args.odd}",
                 ["no ρ", "(ρ^(p−1))^(−1/2) of the theta laws", "(ρ^(p−1))^(+1)", "(−3)^((p−7)/4) not lifted"]))
    for key, nm in (("24", "8U"), ("25", "2W")):
        print(t.line(f"lift of ({key}), {nm}", key, f"p ≡ 1 mod 8 below {args.quartic}",
                     ["no ρ", "(ρ^(p−1))^(−1/2) of the theta laws", "(ρ^(p−1))^(+1)"]))
    where = f"bases {args.bases}, p in {args.primes}, p ∤ n, both r̃"
    print(t.line("lift of (16), (A − 2B)_np", "16+", where, [res]))
    print(t.line("lift of (16), (C − 2D)_np", "16−", where, [res]))


if __name__ == "__main__":
    main()
