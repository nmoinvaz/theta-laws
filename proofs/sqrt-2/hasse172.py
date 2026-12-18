"""Check the steps of the proofs of laws (172) and (173) in proofs/sqrt-2-congruences.md.

Weights are doubled as in lean/ThetaLaws/Eta27.lean: on weight κ/2, 𝒟 = D − κP with P = φ/24, Q = 2P² − DP, and
F_(n+1) = D F_n − (κ + 4n) P F_n − n(κ + 2n − 2) Q F_(n−1). With h = (p − 1)/2 and ε = 2^(−h) for θ₄, θ₃ and 8^(−h) for
η³, the proof shows

    F_(M+h) ≡ ε (F_M + (2M + δ − 1) P F_(M−1)) mod p, for M ≥ 1 − δ,

by induction on M, and then moves the E₂ in P to E_(p+1) and divides by the Hasse invariant E_(p−1).

(a) The induction step: with 2h + 1 = 0, the recursion of F_(M+h) is that of ε (F_M + (2M + δ − 1) P F_(M−1)), for
    δ = 0, 1; symbolic in M. Control: 2M + δ for 2M + δ − 1.
(b) The base cases F_h ≡ 8^(−h) η³ and F_(h+1) ≡ 2^(−h) (F_1 + P F_0) at θ₄ and θ₃, and the congruence for M ≤ h + 3,
    as q-series mod p, for D = −8 (θ₄, η³ with φ = E₂ − (θ₂⁴ + θ₃⁴)/4) and D = −4 (θ₃ with φ = E₂), p = 5, …, 31.
    Control: 2M + δ for 2M + δ − 1.
(c) E_(p+1) ≡ E₂ and E_(p−1) ≡ 1 as q-series mod p, p = 5, …, 31.
(d) Step 2 at D = −4: F_r = θ₃ (θ₃⁴/48)^r P_r(u) with u = (θ₂⁴ − θ₄⁴)/θ₃⁴ and Romik's P_r, symbolically for r ≤ 8.
(e) The Hasse invariant at the CM points: H_p((√2 − 1)²) ≡ 0 mod p at the inert p < 400 of Q(√−2), and H_p(1/2) ≡ 0
    at the p ≡ 3 mod 4 below 400; the split p (control) give no zeros.
(f) The factorial step: J!/(pt)! ≡ (j + t)! mod p for J = j + t(p + 1), j + t < p, p < 60.
(g) Sharpness: gcd(q⁽¹⁾_h, q⁽⁰⁾_(h+1)) = 1 in F_p[y] and gcd(H_p((1 + u)/2), P_(h+1)) = 1 in F_p[u], as Katz's
    Theorem 3.1 (E_(p−1) and E_(p+1) have no common zero mod p) implies, at 5 ≤ p < 400. Control: index h for h + 1.

usage: uv run --with numpy --with cypari2 --with mpmath --with sympy python proofs/sqrt-2/hasse172.py
"""

import math
import os
import sys

import sympy as sp

from recursion168 import mul, series_mod

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from inert_taylor import hasse_u, romik_polys as romik_int  # noqa: E402
from sqrt2_recursion import qpolys  # noqa: E402

PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31)


def part_a(shift=0):
    """the residual of the induction step at 2h + 1 = 0, for δ = 0, 1"""
    M, h, P, Q = sp.symbols("M h P Q")
    F = {i: sp.Symbol(f"F{i + 2}") for i in range(-2, 3)}     # F[i] stands for F_(M+i)
    out = []
    for d in (0, 1):
        kap = 1 + 2 * d

        def dF(i):
            return F[i + 1] + (kap + 4 * (M + i)) * P * F[i] + (M + i) * (kap + 2 * (M + i) - 2) * Q * F[i - 1]

        def D(e):
            e = sp.expand(e)
            return sp.expand(sp.diff(e, P) * (2 * P ** 2 - Q) + sum(sp.diff(e, F[i]) * dF(i) for i in (-1, 0)))

        def alpha(m):
            return 2 * m + d - 1 + shift
        b = F[0] + alpha(M) * P * F[-1]
        b_prev = F[-1] + alpha(M - 1) * P * F[-2]
        nxt = D(b) - (kap + 4 * (M + h)) * P * b - (M + h) * (kap + 2 * (M + h) - 2) * Q * b_prev
        res = sp.expand(nxt - (F[1] + alpha(M + 1) * P * F[0]))
        out.append(sp.expand(res.subs(h, sp.Rational(-1, 2))) == 0)
    return out


def sig(n):
    return sum(d for d in range(1, n + 1) if n % d == 0)


def part_b(shift=0):
    """F_(M+h) ≡ ε (F_M + (2M + δ − 1) P F_(M−1)) mod p as series in s = q^(1/8)"""
    ok = tot = 0
    for p in PRIMES:
        h = (p - 1) // 2
        L = 8 * (p + 3)
        t3, t4, eta3 = series_mod(p, L)

        def inv(a):
            return pow(a % p, p - 2, p)

        def D(a):
            return [c * i * inv(8) % p for i, c in enumerate(a)]
        t34 = mul(mul(t3, t3, p, L), mul(t3, t3, p, L), p, L)
        t44 = mul(mul(t4, t4, p, L), mul(t4, t4, p, L), p, L)
        E2 = [1] + [0] * (L - 1)
        for n in range(1, (L - 1) // 8 + 1):
            E2[8 * n] = -24 * sig(n) % p
        g8 = [(2 * a - b) * inv(4) % p for a, b in zip(t34, t44)]      # (θ₂⁴ + θ₃⁴)/4 = (2θ₃⁴ − θ₄⁴)/4
        cases = [(t4, 0, [(e - g) * inv(24) % p for e, g in zip(E2, g8)]),
                 (eta3, 1, [(e - g) * inv(24) % p for e, g in zip(E2, g8)]),
                 (t3, 0, [e * inv(24) % p for e in E2])]
        for f, d, P in cases:
            Q = [(2 * a - b) % p for a, b in zip(mul(P, P, p, L), D(P))]
            kap = 1 + 2 * d
            eps = pow(2 if d == 0 else 8, (-h) % (p - 1), p)
            F = [f, [(a - kap * b) % p for a, b in zip(D(f), mul(P, f, p, L))]]
            for n in range(2 * h + 6):
                F.append([(a - (kap + 4 * (n + 1)) * b - (n + 1) * (kap + 2 * n) * c) % p
                          for a, b, c in zip(D(F[n + 1]), mul(P, F[n + 1], p, L), mul(Q, F[n], p, L))])
            for M in range(1 - d, h + 4):
                rhs = F[M] if M == 0 else [(a + (2 * M + d - 1 + shift) * b) % p
                                           for a, b in zip(F[M], mul(P, F[M - 1], p, L))]
                tot += 1
                ok += F[M + h] == [eps * c % p for c in rhs]
    return ok, tot


def part_c():
    ok = 0
    for p in PRIMES:
        N = 4 * p
        bp1 = sp.bernoulli(p + 1)
        bm1 = sp.bernoulli(p - 1)
        e_p1 = [sp.Integer(1)] + [-2 * (p + 1) / bp1 * sum(d ** p for d in range(1, n + 1) if n % d == 0)
                                  for n in range(1, N)]
        e_m1 = [sp.Integer(1)] + [-2 * (p - 1) / bm1 * sum(d ** (p - 2) for d in range(1, n + 1) if n % d == 0)
                                  for n in range(1, N)]
        e2 = [1] + [-24 * sig(n) for n in range(1, N)]

        def red(x):
            x = sp.Rational(x)
            return int(x.p) * pow(int(x.q), -1, p) % p
        ok += all(red(a) == b % p for a, b in zip(e_p1, e2)) and all(red(a) == (1 if i == 0 else 0)
                                                                       for i, a in enumerate(e_m1))
    return ok


def romik_polys(top):
    u = sp.Symbol("u")
    prev, cur, out = sp.Integer(0), sp.Integer(1), [sp.Integer(1)]
    for n in range(top):
        nxt = sp.expand(12 * (1 - u ** 2) * sp.diff(cur, u) + 2 * (4 * n + 1) * u * cur
                        - 2 * n * (2 * n - 1) * (u ** 2 + 3) * prev)
        prev, cur = cur, nxt
        out.append(cur)
    return out


def part_d(top=8):
    """F_r/θ₃ through Jacobi's equations, against (θ₃⁴/48)^r P_r(u)"""
    t2, t3, E2, u = sp.symbols("t2 t3 E2 u")
    t4 = t3 - t2
    E4 = t2 ** 2 + t2 * t4 + t4 ** 2
    dl2 = (E2 + t2 + 2 * t4) / 24                                 # D log θ₂, θ₃
    dl3 = (E2 + t2 - t4) / 24
    Dt = {t2: 4 * t2 * dl2, t3: 4 * t3 * dl3, E2: (E2 ** 2 - E4) / 12}

    def D(x):
        return sum(sp.diff(x, v) * dv for v, dv in Dt.items())
    P = E2 / 24
    Q = sp.expand(2 * P ** 2 - D(P))
    # F_r = θ₃ X_r, D(θ₃ X) = θ₃ (D X + X D log θ₃)
    X = [sp.Integer(1)]
    X.append(sp.expand(dl3 - P))
    for n in range(top - 1):
        X.append(sp.expand(D(X[n + 1]) + X[n + 1] * dl3 - (1 + 4 * (n + 1)) * P * X[n + 1]
                           - (n + 1) * (1 + 2 * n) * Q * X[n]))
    R = romik_polys(top)
    ok = 0
    for r in range(top + 1):
        want = (t3 / 48) ** r * R[r].subs(u, (t2 - t4) / t3)
        ok += sp.simplify(X[r] - want) == 0
    return ok, top + 1


def hasse(p, lam_pow):
    """H_p(λ) = Σ C(h, i)² λ^i with λ^i given by lam_pow(i), in pairs (a, b) = a + b√2 mod p"""
    h = (p - 1) // 2
    a = b = 0
    for i in range(h + 1):
        x, y = lam_pow(i)
        c = math.comb(h, i) ** 2
        a, b = (a + c * x) % p, (b + c * y) % p
    return a, b


def part_e(top=400):
    ps = [p for p in range(3, top) if all(p % q for q in range(2, int(p ** 0.5) + 1))]
    out = {}
    for p in ps:
        pw = [(1, 0)]
        for _ in range((p - 1) // 2):
            x, y = pw[-1]
            pw.append(((3 * x - 4 * y) % p, (3 * y - 2 * x) % p))   # (x + y√2)(3 − 2√2)
        z8 = hasse(p, lambda i: pw[i]) == (0, 0)
        z4 = hasse(p, lambda i: (pow(2, -i % (p - 1), p), 0))[0] == 0
        out[p] = (z8, z4)
    i8 = [p for p in ps if p % 8 in (5, 7)]
    s8 = [p for p in ps if p % 8 in (1, 3)]
    i4 = [p for p in ps if p % 4 == 3]
    s4 = [p for p in ps if p % 4 == 1]
    return (sum(out[p][0] for p in i8), len(i8), sum(out[p][0] for p in s8), len(s8),
            sum(out[p][1] for p in i4), len(i4), sum(out[p][1] for p in s4), len(s4))


def part_f(top=60):
    ok = tot = 0
    for p in [p for p in range(3, top) if all(p % q for q in range(2, int(p ** 0.5) + 1))]:
        for t in range(p):
            for j in range(p - t):
                J = j + t * (p + 1)
                num, den = math.factorial(J), math.factorial(p * t)
                tot += 1
                ok += num % den == 0 and (num // den - math.factorial(j + t)) % p == 0 and (num // den) % p != 0
    return ok, tot


def trim(a, p):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def gcd_deg(a, b, p):
    """degree of gcd(a, b) in F_p[x]"""
    a, b = trim(a, p), trim(b, p)
    while b:
        inv = pow(b[-1], p - 2, p)
        while a and len(a) >= len(b):
            c, s = a[-1] * inv % p, len(a) - len(b)
            for i, x in enumerate(b):
                a[s + i] = (a[s + i] - c * x) % p
            a = trim(a, p)
        a, b = b, a
    return len(a) - 1


def part_g(top=400):
    ps = [p for p in range(5, top) if all(p % q for q in range(2, int(p ** 0.5) + 1))]
    q0, q1 = qpolys(top // 2 + 2, 0), qpolys(top // 2 + 2, 1)
    R = romik_int(top // 2 + 2)
    out = [0, 0, 0, 0]
    for p in ps:
        h = (p - 1) // 2
        hu = hasse_u(p)
        out[0] += gcd_deg(q1[h], q0[h + 1], p) == 0
        out[1] += gcd_deg(hu, R[h + 1], p) == 0
        out[2] += gcd_deg(q1[h], q0[h], p) == 0
        out[3] += gcd_deg(hu, R[h], p) == 0
    return len(ps), out


def main():
    a, ac = part_a(), part_a(shift=1)
    print(f"(a) the induction step at 2h + 1 = 0, δ = 0, 1: {a}; 2M + δ for 2M + δ − 1 (control): {ac}")
    ok, tot = part_b()
    okc, _ = part_b(shift=1)
    print(f"(b) F_(M+h) ≡ ε (F_M + (2M + δ − 1) P F_(M−1)) mod p, θ₄, η³ and θ₃, p = 5, …, 31, M ≤ h + 3: {ok} of "
          f"{tot}; 2M + δ for 2M + δ − 1 (control): {okc}, the {len(PRIMES)} rows M = 0 of η³ where it changes nothing")
    print(f"(c) E_(p+1) ≡ E₂ and E_(p−1) ≡ 1 as q-series mod p, p = 5, …, 31: {part_c()} of {len(PRIMES)}")
    ok, tot = part_d()
    print(f"(d) D = −4: F_r = θ₃ (θ₃⁴/48)^r P_r(u) for r < {tot}: {ok} of {tot}")
    z8, n8, s8, m8, z4, n4, s4, m4 = part_e()
    print(f"(e) H_p((√2 − 1)²) ≡ 0 at {z8} of the {n8} inert p < 400 of Q(√−2), at {s8} of {m8} split p (control); "
          f"H_p(1/2) ≡ 0 at {z4} of the {n4} p ≡ 3 mod 4, at {s4} of {m4} p ≡ 1 mod 4 (control)")
    ok, tot = part_f()
    print(f"(f) J!/(pt)! ≡ (j + t)! ≢ 0 mod p, J = j + t(p + 1), j + t < p, p < 60: {ok} of {tot}")
    n, g = part_g()
    print(f"(g) gcd(q⁽¹⁾_h, q⁽⁰⁾_(h+1)) = 1 at {g[0]} of the {n} p with 5 ≤ p < 400, gcd(H_p((1 + u)/2), P_(h+1)) = 1 "
          f"at {g[1]} of {n}; index h for h + 1 (control): {g[2]} and {g[3]} of {n}")


if __name__ == "__main__":
    main()
