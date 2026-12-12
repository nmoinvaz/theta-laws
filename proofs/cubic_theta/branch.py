"""Law (47) from the cubic theta functions on Γ_0(3).

a(τ) = Σ q^(m² + mn + n²), b = η(τ)³/η(3τ), c = 3η(3τ)³/η(τ), F_b = η(3τ)³, F_c = t F_b = aη/6, with t = a/(2c),
G = c²/6, φ = E_2 − a², φ* = E_2* − a², ϑ_k = D − (k/12)φ and Ω = (φ² − 12Dφ)/144. ρ_3 = (ω − 1)/3,
τ_1 = 9ρ_3 + 4 = (−1 + 3√−3)/2.

    (I) a² = (3E_2(3τ) − E_2)/2, a³ = b³ + c³, E_4 = a(a³ + 8c³), a(τ) = b(τ) + 3c(3τ), as q-series.
    (W) a(−1/3τ) = −i√3 τ a(τ), and (F_b − 2F_c)(−1/3τ) = −9(−iτ)^(3/2) η(9τ)³.
    (D) Dt = (1 − 8t³)G, ϑ_2 G = 16t²G², ϑ_(3/2) F_b = 9t²G F_b, Ω = 8tG².
    (Z) ∂^n f = Σ_r C(n, r) (k + r)_(n−r) (φ*/12)^(n−r) ϑ^[r] f for weight k,
        with ϑ^[n+1] = ϑ ϑ^[n] − n(k + n − 1)Ω ϑ^[n−1].
    (X) ϑ^[n] F_b = b_n(t) G^n F_b and ϑ^[n] F_c = c_n(t) G^n F_b, with RVZ's b_n and c_n.
    (V) a(ρ_3) = 0 and E_2*(ρ_3) = 0.
    (E) ∂^n F/F(ρ_3) = x_n(0) G(ρ_3)^n for F = F_b, F_b − 2F_c and x = b, b − 2c, by RVZ's Proposition 1.
    (N) G(ρ_3)/(27(ρ_3 + 1)²) = −E_2*(τ_1)/16.
Controls: (I) 3E_2(3τ) + E_2, b³ − c³, a(a³ − 8c³), b − 3c(3τ); (W) +i√3τ, F_b + 2F_c; (D) 1 + 8t³, −16t²G²,
−9t²G F_b, −8tG²; (Z) without Ω; (X) without the term in t x_(n−1); (V) a(ω); (E) at ρ_3 + i/20; (N) +E_2*/16.
usage: python branch.py [nmax], default 12
"""

import math
import random
import sys
from fractions import Fraction

import mpmath as mp
import sympy as sp

N_Q = 600


def mul(u, v):
    w = [0] * N_Q
    for i, x in enumerate(u):
        if x:
            for j in range(N_Q - i):
                w[i + j] += x * v[j]
    return w


def lin(*terms):
    return [sum(c * s[i] for c, s in terms) for i in range(N_Q)]


def euler(m, e):
    """∏ (1 − q^(mn))^e, e = ±1, to N_Q terms"""
    s = [0] * N_Q
    s[0] = 1
    for n in range(1, N_Q):
        if m * n >= N_Q:
            break
        if e > 0:
            for i in range(N_Q - 1, m * n - 1, -1):
                s[i] -= s[i - m * n]
        else:
            for i in range(m * n, N_Q):
                s[i] += s[i - m * n]
    return s


def power(s, e):
    out = [1] + [0] * (N_Q - 1)
    for _ in range(e):
        out = mul(out, s)
    return out


def shift(s, k):
    return [0] * k + s[:N_Q - k]


def eis(k, m=1):
    c = {2: -24, 4: 240}[k]
    s = [0] * N_Q
    s[0] = 1
    for n in range(1, N_Q):
        if m * n >= N_Q:
            break
        s[m * n] = c * sum(d ** (k - 1) for d in range(1, n + 1) if n % d == 0)
    return s


def series_checks():
    a = [0] * N_Q
    r = math.isqrt(2 * N_Q) + 2
    for m in range(-r, r + 1):
        for n in range(-r, r + 1):
            e = m * m + m * n + n * n
            if e < N_Q:
                a[e] += 1
    p1, p3, p9 = euler(1, 1), euler(3, 1), euler(9, 1)
    i1, i3 = euler(1, -1), euler(3, -1)
    b1 = mul(power(p1, 3), i3)
    b3 = power(b1, 3)
    c3 = shift(lin((27, mul(power(p3, 9), power(i1, 3)))), 1)
    c_3 = shift(lin((3, mul(power(p9, 3), i3))), 1)
    a2 = mul(a, a)
    e2, e2_3, e4 = eis(2), eis(2, 3), eis(4)
    cub = mul(a2, a)
    rows = [
        ("a² = (3E_2(3τ) − E_2)/2", lin((2, a2)), lin((3, e2_3), (-1, e2)), lin((3, e2_3), (1, e2))),
        ("a³ = b³ + c³", cub, lin((1, b3), (1, c3)), lin((1, b3), (-1, c3))),
        ("E_4 = a(a³ + 8c³)", e4, mul(a, lin((1, cub), (8, c3))), mul(a, lin((1, cub), (-8, c3)))),
        ("a(τ) = b(τ) + 3c(3τ)", a, lin((1, b1), (3, c_3)), lin((1, b1), (-3, c_3))),
    ]
    good = sum(x == y for _, x, y, _ in rows)
    bad = sum(x == z for _, x, _, z in rows)
    print(f"(I) {'; '.join(r[0] for r in rows)}, to q^{N_Q - 1}: {good} of {len(rows)}; control: {bad} of {len(rows)}")


def eta(t):
    return mp.exp(2j * mp.pi * t / 24) * mp.qp(mp.exp(2j * mp.pi * t))


def acub(t):
    return (eta(t) ** 3 + 9 * eta(9 * t) ** 3) / eta(3 * t)


def ccub(t):
    return 3 * eta(3 * t) ** 3 / eta(t)


def eis_num(k, t):
    q = mp.exp(2j * mp.pi * t)
    c = {2: -24, 4: 240}[k]
    return 1 + c * mp.nsum(lambda n: n ** (k - 1) * q ** n / (1 - q ** n), [1, mp.inf])


def e2star(t):
    return eis_num(2, t) - 3 / (mp.pi * mp.im(t))


def Fb(t):
    return eta(3 * t) ** 3


def Fc(t):
    return acub(t) * eta(t) / 6


def tt(t):
    return acub(t) / (2 * ccub(t))


def GG(t):
    return ccub(t) ** 2 / 6


def phi(t):
    return eis_num(2, t) - acub(t) ** 2


def dq(f, t):
    return mp.diff(f, t) / (2j * mp.pi)


def random_points(count, seed):
    rnd = random.Random(seed)
    return [mp.mpc(rnd.uniform(-0.5, 0.5), rnd.uniform(0.35, 1.2)) for _ in range(count)]


def close(x, y, tol):
    return abs(x - y) <= tol * max(1, abs(y))


def fricke_checks():
    pts = random_points(20, 1)
    good = bad = 0
    for t in pts:
        w = -1 / (3 * t)
        lhs = acub(w)
        good += close(lhs, -1j * mp.sqrt(3) * t * acub(t), mp.mpf(10) ** -30)
        bad += close(lhs, 1j * mp.sqrt(3) * t * acub(t), mp.mpf(10) ** -30)
        rhs = -9 * (-1j * t) ** mp.mpf(1.5) * eta(9 * t) ** 3
        good += close(Fb(w) - 2 * Fc(w), rhs, mp.mpf(10) ** -30)
        bad += close(Fb(w) + 2 * Fc(w), rhs, mp.mpf(10) ** -30)
    print(f"(W) a and F_b − 2F_c under τ ↦ −1/3τ, at 20 random τ: {good} of 40; control: {bad} of 40")


def derivative_checks():
    pts = random_points(20, 2)
    good = bad = 0
    tol = mp.mpf(10) ** -20
    for t in pts:
        t0, g0, f0, p0 = tt(t), GG(t), Fb(t), phi(t)
        rows = [
            (dq(tt, t), (1 - 8 * t0 ** 3) * g0, (1 + 8 * t0 ** 3) * g0),
            (dq(GG, t) - p0 * g0 / 6, 16 * t0 ** 2 * g0 ** 2, -16 * t0 ** 2 * g0 ** 2),
            (dq(Fb, t) - p0 * f0 / 8, 9 * t0 ** 2 * g0 * f0, -9 * t0 ** 2 * g0 * f0),
            ((p0 ** 2 - 12 * dq(phi, t)) / 144, 8 * t0 * g0 ** 2, -8 * t0 * g0 ** 2),
        ]
        good += sum(close(x, y, tol) for x, y, _ in rows)
        bad += sum(close(x, z, tol) for x, _, z in rows)
    print(f"(D) the four derivative identities at 20 random τ: {good} of 80; control: {bad} of 80")


def lemma_check(nmax):
    """formal check in Q[k, Y, φ_j, f_j] with D Y = Y², Y = 1/(4πy), φ* = φ_0 − 12Y"""
    k, Y = sp.symbols("k Y")
    ph = sp.symbols(f"p0:{nmax + 2}")
    fs = sp.symbols(f"f0:{nmax + 2}")

    def D(e):
        out = sp.diff(e, Y) * Y ** 2
        for j in range(nmax + 1):
            out += sp.diff(e, ph[j]) * ph[j + 1] + sp.diff(e, fs[j]) * fs[j + 1]
        return sp.expand(out)

    star = ph[0] - 12 * Y
    omega = (ph[0] ** 2 - 12 * ph[1]) / 144

    def brackets(use_omega):
        th = [fs[0], sp.expand(D(fs[0]) - k * ph[0] * fs[0] / 12)]
        for n in range(1, nmax):
            w = k + 2 * n
            nxt = D(th[n]) - w * ph[0] * th[n] / 12
            if use_omega:
                nxt -= n * (k + n - 1) * omega * th[n - 1]
            th.append(sp.expand(nxt))
        return th

    good = bad = 0
    th, th0 = brackets(True), brackets(False)
    d = fs[0]
    for n in range(1, nmax + 1):
        d = sp.expand(D(d) - (k + 2 * (n - 1)) * Y * d)

        def rhs(t):
            return sum(sp.binomial(n, r) * sp.rf(k + r, n - r) * (star / 12) ** (n - r) * t[r] for r in range(n + 1))
        good += sp.expand(d - rhs(th)) == 0
        bad += n > 1 and sp.expand(d - rhs(th0)) == 0
    print(f"(Z) ∂^n f in terms of ϑ^[r] f and φ*, formally for n ≤ {nmax}: {good} of {nmax};"
          f" control from n = 2: {bad} of {nmax - 1}")


def poly_branch(x0, nmax, drop=False):
    """RVZ's recursion x_(n+1) = (1 − 8t³)x_n′ + (16n + 9)t² x_n − 4n(2n + 1)t x_(n−1), and the formal ϑ^[n]"""
    t = sp.symbols("t")
    xs = [sp.expand(x0)]
    th = [sp.expand(x0)]
    # ϑ(x(t) G^n F_b) = [(1 − 8t³)x′ + 16n t² x + 9t² x] G^(n+1) F_b, Ω = 8tG²
    for n in range(nmax):
        x = th[n]
        nxt = (1 - 8 * t ** 3) * sp.diff(x, t) + 16 * n * t ** 2 * x + 9 * t ** 2 * x
        if n > 0 and not drop:
            nxt -= n * (sp.Rational(3, 2) + n - 1) * 8 * t * th[n - 1]
        th.append(sp.expand(nxt))
    for n in range(nmax):
        x = xs[n]
        nxt = (1 - 8 * t ** 3) * sp.diff(x, t) + (16 * n + 9) * t ** 2 * x
        if n > 0:
            nxt -= 4 * n * (2 * n + 1) * t * xs[n - 1]
        xs.append(sp.expand(nxt))
    return t, xs, th


def branch_checks(nmax):
    good = bad = 0
    for x0, x1 in ((1, "9*t**2"), ("t", "1 + t**3")):
        t, xs, th = poly_branch(sp.sympify(x0), nmax)
        _, _, th_bad = poly_branch(sp.sympify(x0), nmax, drop=True)
        assert sp.expand(xs[1] - sp.sympify(x1, locals={"t": t})) == 0
        good += sum(sp.expand(a - b) == 0 for a, b in zip(xs, th))
        bad += sum(sp.expand(a - b) == 0 for a, b in zip(xs[2:], th_bad[2:]))
    print(f"(X) ϑ^[n] F_b/(G^n F_b) = b_n(t), ϑ^[n] F_c/(G^n F_b) = c_n(t), n ≤ {nmax}: {good} of {2 * (nmax + 1)};"
          f" control from n = 2: {bad} of {2 * (nmax - 1)}")
    return xs


def constant_terms(nmax):
    _, bs, _ = poly_branch(sp.Integer(1), nmax)
    t, cs, _ = poly_branch(sp.symbols("t"), nmax)
    return [int(b.subs(t, 0)) for b in bs], [int(c.subs(t, 0)) for c in cs]


def taylor_ratios(f, z0, k, nmax, m=128, r=mp.mpf("0.4")):
    """∂^n f/f(z0) from the Taylor coefficients of (1 − w)^(−k) f((z0 − z̄0 w)/(1 − w)), RVZ's Proposition 1"""
    y0 = mp.im(z0)
    vals = []
    for j in range(m):
        w = r * mp.expjpi(2 * mp.mpf(j) / m)
        vals.append((1 - w) ** (-k) * f((z0 - mp.conj(z0) * w) / (1 - w)))
    f0 = f(z0)
    out = []
    for n in range(nmax + 1):
        cn = sum(v * mp.expjpi(-2 * mp.mpf(j) * n / m) for j, v in enumerate(vals)) / m / r ** n
        out.append(cn * mp.factorial(n) / (-4 * mp.pi * y0) ** n / f0)
    return out


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    mp.mp.dps = 50
    series_checks()
    fricke_checks()
    derivative_checks()
    lemma_check(6)
    branch_checks(nmax)
    om = mp.expjpi(mp.mpf(2) / 3)
    rho3 = (om - 1) / 3
    tau1 = 9 * rho3 + 4
    tol = mp.mpf(10) ** -40
    good = (abs(acub(rho3)) < tol) + (abs(e2star(rho3)) < tol)
    bad = abs(acub(om)) < tol
    print(f"(V) a(ρ_3) = 0 and E_2*(ρ_3) = 0: {good} of 2; control a(ω) = 0: {int(bad)} of 1")
    bn, cn = constant_terms(nmax)
    g = GG(rho3)
    good = bad = total = 0
    for f, x in ((Fb, bn), (lambda z: Fb(z) - 2 * Fc(z), [u - 2 * v for u, v in zip(bn, cn)])):
        for z0, count in ((rho3, True), (rho3 + mp.mpc(0, 0.05), False)):
            rat = taylor_ratios(f, z0, mp.mpf(1.5), nmax)
            hits = sum(close(rat[n], x[n] * g ** n, mp.mpf(10) ** -25) for n in range(1, nmax + 1))
            if count:
                good += hits
                total += nmax
            else:
                bad += hits
    print(f"(E) ∂^n F/F(ρ_3) = x_n(0) G(ρ_3)^n for F_b and F_b − 2F_c, 1 ≤ n ≤ {nmax}: {good} of {total};"
          f" control at ρ_3 + i/20: {bad} of {total}")
    lhs = g / (27 * (rho3 + 1) ** 2)
    rhs = -e2star(tau1) / 16
    print(f"(N) G(ρ_3)/(27(ρ_3 + 1)²) = −E_2*(τ_1)/16: {int(close(lhs, rhs, tol))} of 1;"
          f" control: {int(close(lhs, -rhs, tol))} of 1")
    print("x_n(0) for b − 2c, n ≤ 12:", [str(Fraction(u - 2 * v)) for u, v in zip(bn[:13], cn[:13])])


if __name__ == "__main__":
    main()
