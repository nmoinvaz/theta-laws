"""Numerical checks of each step of proofs/rvz-twists.md, to 40 digits or more.

A. RVZ's factorization formula (23) at a = 1, α = 0, at each case's (μ, ν, z), p ≤ 5.
B. θ_(2h)[μ; ν] = (−8)^h ∂^h θ and θ_(2h+1)[1/2; 1/2] = 2 (−8)^h ∂^h η³ at each case's z, h ≤ 3, with ∂^h from
   Laguerre's form (RVZ (9)) on the q-series.
C. (★): (4A/D′)^p ∂^p Φ(w₀) = (−1)^p √(2y) |θ_(p)[μ; ν](z)|², with Φ = Σ_t a_t Θ_O(t w) from cases.py, p ≤ 5.
D. End to end: L(ψ^(2k−1) ⊗ χ, k) from PARI against 4π√(2y) / (w √D p! κ) · (π √D′/2A)^p |θ_(p)|², k ≤ 8.
F. (42) at χ = 1: the q-series Φ₂ + Φ₄ = 2 Θ_O(4w), Re Φ_× = Θ_O(4w) and Φ₄ − Φ₂ = 4 Σ_N Σ_{de=N} (12/d)(−4/e) q^N
   through q^300; (23) at a = 2 at z = (−1 + √−3)/2; its right side against F(h) ∂^hθ₂ ∂^hθ₄ at √−3; the cross
   identity cos φ_h ∂^hθ₂ ∂^hθ₄ = (∂^hθ₂² + ∂^hθ₄²)/2√2; 64^h (∂^hθ₂² + ∂^hθ₄²) = 4L/N_p; and
   X_1(2m+1) = ε_m g(m) ḡ(m)/(6·36^m), at k ≤ 9.
E. The periods: Chowla–Selberg values of |η| at z₇, i, z₃, the real periods, and the relations among θ₃, η and Ω
   at each point that the laws use; and the exact singular moduli λ = θ₂⁴/θ₃⁴ from j.

usage: uv run -q --with mpmath --with cypari2 python proofs/rvz-twists/checks.py
"""
import os
import sys
from fractions import Fraction as Fr

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))

mp.mp.dps = 50
IM = mp.mpc(0, 1)
H = mp.mpf(1) / 2

# name: D, χ, (μ, ν), (A, B, C), a_t (from cases.py), κ (from cases.py), PARI conductor, the k with root number +1
T3 = Fr(1, 3)
CASES = {
    "RVZ": (7, "1", (H, 0), (1, 1, 2), {1: -1, 2: 4, 4: -2}, 2, 49, lambda k: k % 2 == 1),
    "(41)": (7, "8", (0, 0), (1, 0, 7), {1: 1, 2: -2, 4: 2, 8: -4, 16: 4}, 4, 3136, lambda k: k % 2 == 1),
    "(44) -4": (7, "-4", (H, H), (2, 3, 2), {1: -1, 4: 2}, 4, 784, lambda k: k % 2 == 0),
    "(44) -8": (7, "-8", (H, H), (1, 0, 7), {1: -1, 2: 2, 8: -4, 16: 4}, 4, 3136, lambda k: k % 2 == 0),
    "(43) Y1, θ₃": (4, "1", (0, 0), (1, 0, 1), {1: 1, 2: -2, 4: 2}, 4, 32, lambda k: k % 4 == 1),
    "(43) Y1, η³": (4, "1", (H, H), (1, 0, 1), {1: -1, 4: 2}, 4, 32, lambda k: k % 4 == 2),
    "(43) Y8, θ₄": (4, "8", (0, H), (1, 0, 1), {2: 1}, 2, 64, lambda k: k % 2 == 1),
    "(42) X−4, θ₃": (3, "-4", (0, 0), (1, 1, 1), {1: T3, 4: 2 * T3}, 4 * T3, 144, lambda k: k % 2 == 1),
    "(42) X−8, θ₃": (3, "-8", (0, 0), (1, 0, 3), {1: T3, 4: -2 * T3, 16: 4 * T3}, 4 * T3, 576, lambda k: k % 2 == 1),
    "(42) X8, η³": (3, "8", (H, H), (1, 0, 3), {1: -T3, 16: 4 * T3}, 4 * T3, 576, lambda k: k % 2 == 0),
}


def theta_p(p, mu, nu, z, N=40):
    """RVZ's θ_(p)[μ; ν](z) = i^(−p) (2πy)^(−p/2) Σ_{n ∈ Z+μ} H_p(n √(2πy)) e^(πi n² z + 2πi n ν)"""
    y = mp.im(z)
    c = mp.sqrt(2 * mp.pi * y)
    s = 0
    for k in range(-N, N + 1):
        n = k + mu
        s += mp.hermite(p, n * c) * mp.exp(IM * mp.pi * n * n * z + 2 * IM * mp.pi * n * nu)
    return IM ** (-p) * c ** (-p) * s


def lhs23(p, mu, nu, z, N=30):
    """(−1)^p p!/(πy)^p Σ_{m,n} e^(2πi(mν + nμ)) L_p(2π Q_z) e^(π(imn − Q_z)), Q_z = |mz − n|²/2y"""
    y = mp.im(z)
    s = 0
    for m in range(-N, N + 1):
        for n in range(-N, N + 1):
            Q = abs(m * z - n) ** 2 / (2 * y)
            if Q > 60:
                continue
            s += mp.exp(2 * IM * mp.pi * (m * nu + n * mu)) * mp.laguerre(p, 0, 2 * mp.pi * Q) * \
                mp.exp(mp.pi * (IM * m * n - Q))
    return (-1) ** p * mp.factorial(p) / (mp.pi * y) ** p * s


def dpart(h, k, terms, z):
    """∂^h of Σ a(N) e^(2πiNz) of weight k, by RVZ (9)"""
    y = mp.im(z)
    s = 0
    for N, a in terms:
        s += a * mp.laguerre(h, k - 1, 4 * mp.pi * N * y) * mp.exp(2 * IM * mp.pi * N * z)
    return (-1) ** h * mp.factorial(h) / (4 * mp.pi * y) ** h * s


def series(name, top=40):
    if name == "th3":
        return [(mp.mpf(n * n) / 2, 1) for n in range(-top, top + 1)]
    if name == "th4":
        return [(mp.mpf(n * n) / 2, (-1) ** n) for n in range(-top, top + 1)]
    if name == "th2":
        return [((n + H) ** 2 / 2, 1) for n in range(-top, top + 1)]
    if name == "eta3":
        return [(mp.mpf((2 * n + 1) ** 2) / 8, (-1) ** n * (2 * n + 1)) for n in range(top)]


def classical(mu, nu):
    return {(0, 0): ("th3", H), (H, 0): ("th2", H), (0, H): ("th4", H), (H, H): ("eta3", 3 * H)}[(mu, nu)]


def theta_O(D, N=30):
    """q-exponents N(α) of Θ_O, α = x + yω"""
    dl = 0 if D == 4 else 1
    c0 = (D + dl) // 4
    out = {}
    for x in range(-N, N + 1):
        for y in range(-N, N + 1):
            n = x * x + dl * x * y + c0 * y * y
            if n <= N * N // 4:
                out[n] = out.get(n, 0) + 1
    return out


def point(A, B, C):
    Dp = 4 * A * C - B * B
    return (B + IM * mp.sqrt(Dp)) / (2 * A), Dp


def part_a(cases):
    print("A. RVZ (23) at a = 1, α = 0: max relative error over p ≤ 5")
    for name, (D, chi, (mu, nu), (A, B, C), at, kap, cond, par) in cases.items():
        z, Dp = point(A, B, C)
        worst = 0
        for p in range(6):
            lv, rv = lhs23(p, mu, nu, z), (-1) ** p * mp.sqrt(2 * mp.im(z)) * abs(theta_p(p, mu, nu, z)) ** 2
            if abs(rv) > mp.mpf(10) ** -30:
                worst = max(worst, abs(lv - rv) / abs(rv))
            else:
                worst = max(worst, abs(lv))
        print(f"   {name}: {mp.nstr(worst, 3)}")


def part_b(cases):
    print("B. θ_(p)[μ; ν](z) against ∂^h of θ₃, θ₂, θ₄ or η³: max relative error over h ≤ 3 "
          "(absolute where both are below 10^−20)")
    for name, (D, chi, (mu, nu), (A, B, C), at, kap, cond, par) in cases.items():
        z, Dp = point(A, B, C)
        f, k = classical(mu, nu)
        worst = 0
        zero = 0
        for h in range(4):
            if f == "eta3":
                lhs, rhs = theta_p(2 * h + 1, mu, nu, z), 2 * (-8) ** h * dpart(h, k, series(f), z)
                zero = max(zero, abs(theta_p(2 * h, mu, nu, z)))
            else:
                lhs, rhs = theta_p(2 * h, mu, nu, z), (-8) ** h * dpart(h, k, series(f), z)
                zero = max(zero, abs(theta_p(2 * h + 1, mu, nu, z)))
            size = max(abs(lhs), abs(rhs))
            worst = max(worst, abs(lhs - rhs) / (size if size > mp.mpf(10) ** -20 else 1))
        print(f"   {name}: {f}, {mp.nstr(worst, 3)}; the other parity of p: |θ_(p)| ≤ {mp.nstr(zero, 3)}")


def part_c(cases):
    print("C. (4A/D′)^p ∂^p Φ(w₀) = (−1)^p √(2y) |θ_(p)|², Φ = Σ a_t Θ_O(t w): max relative error over p ≤ 5")
    for name, (D, chi, (mu, nu), (A, B, C), at, kap, cond, par) in cases.items():
        z, Dp = point(A, B, C)
        w0 = IM / (2 * mp.sqrt(Dp))
        TO = theta_O(D)
        terms = []
        for t, a in at.items():
            a = mp.mpf(Fr(a).numerator) / Fr(a).denominator
            for n, r in TO.items():
                terms.append((mp.mpf(t * n), a * r))
        worst = 0
        for p in range(6):
            lv = (mp.mpf(4 * A) / Dp) ** p * dpart(p, 1, terms, w0)
            rv = (-1) ** p * mp.sqrt(2 * mp.im(z)) * abs(theta_p(p, mu, nu, z)) ** 2
            worst = max(worst, abs(lv - rv) / max(abs(rv), mp.mpf(10) ** -20))
        print(f"   {name}: {mp.nstr(worst, 3)}")


def part_d(cases, kmax=8):
    print("D. L(ψ^(2k−1) ⊗ χ, k) from PARI over the master formula, at the k of the right parity, k ≤ 8")
    from hecke import central, pari
    pari.set_real_precision(45)
    w = {7: 2, 4: 4, 3: 6}
    for name, (D, chi, (mu, nu), (A, B, C), at, kap, cond, ks) in cases.items():
        z, Dp = point(A, B, C)
        y = mp.im(z)
        worst = 0
        kap = mp.mpf(kap.numerator) / kap.denominator if isinstance(kap, Fr) else kap
        for k in range(1, kmax + 1):
            p = k - 1
            if not ks(k):
                continue
            L, feq = central(D, k, chi, cond, 150)
            L = mp.mpf(str(L))
            sq = 2 if D == 4 else mp.sqrt(D)
            m = 4 * mp.pi * mp.sqrt(2 * y) / (w[D] * sq * mp.factorial(p) * kap) * \
                (mp.pi * mp.sqrt(Dp) / (2 * A)) ** p * abs(theta_p(p, mu, nu, z)) ** 2
            worst = max(worst, abs(L - m) / abs(L)) if abs(L) > 1e-30 else max(worst, abs(m))
        print(f"   {name}: {mp.nstr(worst, 3)}")


class Q2:
    """a + b √r with rational a, b"""

    def __init__(self, r, a, b=0):
        self.r, self.a, self.b = r, Fr(a), Fr(b)

    def __add__(self, o):
        o = o if isinstance(o, Q2) else Q2(self.r, o)
        return Q2(self.r, self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Q2(self.r, -self.a, -self.b)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Q2) else Q2(self.r, o)))

    def __rsub__(self, o):
        return Q2(self.r, o) - self

    def __mul__(self, o):
        o = o if isinstance(o, Q2) else Q2(self.r, o)
        return Q2(self.r, self.a * o.a + self.r * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Q2(self.r, 1)
        for _ in range(n):
            out = out * self
        return out

    def __eq__(self, o):
        o = o if isinstance(o, Q2) else Q2(self.r, o)
        return self.a == o.a and self.b == o.b

    def num(self):
        return self.a + self.b * mp.sqrt(self.r) if self.r > 0 else self.a + self.b * IM * mp.sqrt(-self.r)


def lam(z):
    return (mp.jtheta(2, 0, mp.exp(IM * mp.pi * z)) / mp.jtheta(3, 0, mp.exp(IM * mp.pi * z))) ** 4


def th(n, z):
    return mp.jtheta(n, 0, mp.exp(IM * mp.pi * z))


def eta(z):
    q = mp.exp(2 * IM * mp.pi * z)
    return mp.exp(2 * IM * mp.pi * z / 24) * mp.qp(q)


def part_e():
    print("E. Periods and singular moduli")
    r7, r3 = mp.sqrt(7), mp.sqrt(3)
    z7, z3 = (1 + IM * r7) / 2, (1 + IM * r3) / 2
    zz = (3 + IM * r7) / 4
    # singular moduli, exactly: 256 (1 − X + X²)³ = j X² (1 − X)²
    sing = [("√−7", IM * r7, Q2(7, Fr(1, 2), Fr(-3, 16)), 255 ** 3),
            ("(3 + √−7)/4", zz, Q2(-7, Fr(1, 2), Fr(3, 2)), -3375),
            ("√−3", IM * r3, Q2(3, Fr(1, 2), Fr(-1, 4)), 54000),
            ("z₃", z3, Q2(-3, Fr(1, 2), Fr(1, 2)), 0),
            ("i", IM, Q2(-1, Fr(1, 2)), 1728)]
    for nm, z, X, j in sing:
        exact = 256 * (1 - X + X * X) ** 3 == j * X * X * (1 - X) ** 2
        jn = 256 * (1 - lam(z) + lam(z) ** 2) ** 3 / (lam(z) ** 2 * (1 - lam(z)) ** 2)
        print(f"   λ({nm}) = {X.a} + {X.b}·√{X.r}: root of the j = {j} sextic exactly: {exact}; "
              f"|λ − X| = {mp.nstr(abs(lam(z) - X.num()), 3)}; |j(z) − j| = {mp.nstr(abs(jn - j), 3)}")
    # the other five roots of each sextic are far from λ(z), so X is λ(z)
    O7 = mp.gamma(mp.mpf(1) / 7) * mp.gamma(mp.mpf(2) / 7) * mp.gamma(mp.mpf(4) / 7) / (4 * mp.pi ** 2)
    O4 = mp.gamma(mp.mpf(1) / 4) ** 2 / (2 * mp.sqrt(2 * mp.pi))
    O3 = r3 * mp.gamma(mp.mpf(1) / 3) ** 3 / (2 ** (mp.mpf(4) / 3) * mp.pi)
    from hecke import pari
    pari.set_real_precision(60)
    e4 = mp.mpf(str(pari("real(ellinit([0,0,0,-1,0]).omega[1])")))
    e3 = mp.mpf(str(pari("real(ellinit([0,0,0,0,1]).omega[1])")))
    rel = [
        ("Ω(y² = x³ − x) from PARI = Γ(1/4)²/(2√(2π))", e4, O4),
        ("Ω(y² = x³ + 1) from PARI = √3 Γ(1/3)³/(2^(4/3) π)", e3, O3),
        ("Chowla–Selberg: Ω₇ = 7^(1/4) |η(z₇)|²", O7, 7 ** (mp.mpf(1) / 4) * abs(eta(z7)) ** 2),
        ("Chowla–Selberg: |η(i)| = Γ(1/4)/(2π^(3/4))", abs(eta(IM)),
         mp.gamma(mp.mpf(1) / 4) / (2 * mp.pi ** (mp.mpf(3) / 4))),
        ("Chowla–Selberg: |η(z₃)| = 3^(1/8) Γ(1/3)^(3/2)/(2π)", abs(eta(z3)),
         3 ** (mp.mpf(1) / 8) * mp.gamma(mp.mpf(1) / 3) ** (mp.mpf(3) / 2) / (2 * mp.pi)),
        ("θ₃(τ) = e^(−πi/12) η((τ+1)/2)²/η(τ) at τ = √−7", th(3, IM * r7),
         mp.exp(-IM * mp.pi / 12) * eta(z7) ** 2 / eta(IM * r7)),
        ("2η³ = θ₂θ₃θ₄ at (3 + √−7)/4", 2 * eta(zz) ** 3, th(2, zz) * th(3, zz) * th(4, zz)),
        ("θ₃(√−7)² = 2Ω₇/7^(1/4)", th(3, IM * r7) ** 2, 2 * O7 / 7 ** (mp.mpf(1) / 4)),
        ("η(√−7)⁶ = θ₃(√−7)⁶/64", eta(IM * r7) ** 6, th(3, IM * r7) ** 6 / 64),
        ("|η((3 + √−7)/4)|² = √2 Ω₇/7^(1/4)", abs(eta(zz)) ** 2, mp.sqrt(2) * O7 / 7 ** (mp.mpf(1) / 4)),
        ("|θ₃((3 + √−7)/4)| = |η((3 + √−7)/4)|", abs(th(3, zz)), abs(eta(zz))),
        ("Ω(x³ − x) = π θ₃(i)²/√2", O4, mp.pi * th(3, IM) ** 2 / mp.sqrt(2)),
        ("θ₄(i)⁴ = θ₃(i)⁴/2", th(4, IM) ** 4, th(3, IM) ** 4 / 2),
        ("η(i)³ = θ₃(i)³/(2√2)", eta(IM) ** 3, th(3, IM) ** 3 / (2 * mp.sqrt(2))),
        ("Ω(x³ + 1) = 3^(1/4) π θ₃(√−3)²", O3, 3 ** (mp.mpf(1) / 4) * mp.pi * th(3, IM * r3) ** 2),
        ("|θ₃(z₃)| = θ₃(√−3)", abs(th(3, z3)), th(3, IM * r3)),
        ("θ₃(√−3)⁶ = 16 η(√−3)⁶", th(3, IM * r3) ** 6, 16 * eta(IM * r3) ** 6),
    ]
    for nm, a, b in rel:
        print(f"   {nm}: relative error {mp.nstr(abs(a - b) / abs(b), 3)}")


def lhs23a(p, mu, nu, z, a, N=30):
    """the left side of RVZ (23) at α = 0 and this a"""
    y = mp.im(z)
    s = 0
    for m in range(-N, N + 1):
        for n in range(-N, N + 1):
            Q = abs(m * z - n) ** 2 / (2 * y)
            if Q > 60 * a:
                continue
            s += mp.exp(2 * IM * mp.pi * (m * nu + n * mu)) * mp.laguerre(p, 0, 2 * mp.pi * Q / a) * \
                mp.exp(mp.pi * (IM * m * n - Q) / a)
    return (-1) ** p * mp.factorial(p) / (mp.pi * y) ** p * s


def part_f(kmax=9):
    print("F. (42) at χ = 1")
    top = 300
    phi2, phi4, cross, th4w = {}, {}, {}, {}
    for m in range(-20, 21):
        for n in range(-25, 26):
            f = 3 * m * m + n * n
            if f <= top:
                phi2[f] = phi2.get(f, 0) + (-1) ** ((n * (m + 1)) % 2)
                phi4[f] = phi4.get(f, 0) + (-1) ** ((m * (n + 1)) % 2)
            f = m * m + m * n + n * n
            if f <= top:
                cross[f] = cross.get(f, 0) + (-1) ** (n % 2) * {0: 1, 2: -1}.get((m * n) % 4, 0)
            f = 4 * (m * m + m * n + n * n)
            if f <= top:
                th4w[f] = th4w.get(f, 0) + 1
    ok1 = all(phi2.get(N, 0) + phi4.get(N, 0) == 2 * th4w.get(N, 0) for N in range(top + 1))
    ok2 = all(cross.get(N, 0) == th4w.get(N, 0) for N in range(top + 1))
    c12 = {1: 1, 11: 1, 5: -1, 7: -1}
    sig = {N: sum(c12.get(d % 12, 0) * (0, 1, 0, -1)[(N // d) % 4] for d in range(1, N + 1) if N % d == 0)
           for N in range(1, top + 1)}
    ok3 = all(phi4.get(N, 0) - phi2.get(N, 0) == 4 * sig[N] for N in range(1, top + 1))
    print(f"   through q^{top}: Φ₂ + Φ₄ = 2 Θ_O(4w) {ok1}, Re Φ_× = Θ_O(4w) {ok2}, "
          f"Φ₄ − Φ₂ = 4 Σ (Σ_(de=N) (12/d)(−4/e)) q^N {ok3}")
    from hecke import central, pari
    pari.set_real_precision(45)
    r3 = mp.sqrt(3)
    t0 = IM * r3
    zc = (-1 + IM * r3) / 2
    O3 = r3 * mp.gamma(mp.mpf(1) / 3) ** 3 / (2 ** (mp.mpf(4) / 3) * mp.pi)
    th3 = th(3, t0)
    for k in range(1, kmax + 1, 2):
        p, m = k - 1, (k - 1) // 2
        d2 = dpart(m, H, series("th2"), t0)
        d4 = dpart(m, H, series("th4"), t0)
        lh, rh = lhs23a(p, H, 0, zc, 2), mp.sqrt(2 * r3) * theta_p(p, 0, 0, zc / 2) * theta_p(p, H, 0, -2 * mp.conj(zc))
        Fh = 2 * mp.mpf(3) ** (mp.mpf(1) / 4) * 256 ** m * mp.exp(IM * mp.pi * (mp.mpf(1) / 6 + mp.mpf(2 * m) / 3))
        cosf = mp.cos(mp.pi * (mp.mpf(1) / 6 + mp.mpf(2 * m) / 3))
        sq = 64 ** m * (d2 ** 2 + d4 ** 2)
        Np = 4 * mp.pi * mp.sqrt(2 * r3) / (6 * r3 * mp.factorial(p)) * (mp.pi * mp.sqrt(12) / 2) ** p
        L = mp.mpf(str(central(3, k, "1", 36, 150, root=1)[0])) if k % 6 != 5 else mp.mpf(0)
        g = (16 * r3) ** m * d2 / (th(2, t0) * th3 ** (4 * m))
        gb = (16 * r3) ** m * d4 / (th(4, t0) * th3 ** (4 * m))
        X1 = mp.factorial(p) * (mp.pi / r3) ** p * L / O3 ** (2 * k - 1)
        eps = {0: 1, 1: -1, 2: 0}[m % 3]
        e1 = abs(rh - Fh * mp.re(d2) * mp.re(d4)) / max(abs(rh), 1)        # relative, or absolute at h ≡ 2 mod 3
        e2 = abs(cosf * d2 * d4 - (d2 ** 2 + d4 ** 2) / (2 * mp.sqrt(2))) / max(abs(d2 ** 2 + d4 ** 2), 1e-30)
        e3 = abs(X1 - eps * mp.re(g * gb) / (6 * 36 ** m))
        print(f"   k = {k}: (23) at a = 2 {mp.nstr(abs(lh - rh), 3)}, right side − F(h) ∂θ₂ ∂θ₄ {mp.nstr(e1, 3)}, "
              f"cos φ ∂θ₂ ∂θ₄ − (∂θ₂² + ∂θ₄²)/2√2 {mp.nstr(e2, 3)}, "
              f"64^h (∂θ₂² + ∂θ₄²) − 4L/N {mp.nstr(abs(sq - 4 * L / Np), 3)}, "
              f"X₁ = {mp.nstr(X1, 10)}, X₁ − ε g ḡ/(6·36^m) {mp.nstr(e3, 3)}, g = {mp.nstr(mp.re(g), 10)}")


if __name__ == "__main__":
    which = sys.argv[1:] or ["A", "B", "C", "D", "E", "F"]
    if "A" in which:
        part_a(CASES)
    if "B" in which:
        part_b(CASES)
    if "C" in which:
        part_c(CASES)
    if "D" in which:
        part_d(CASES)
    if "E" in which:
        part_e()
    if "F" in which:
        part_f()
