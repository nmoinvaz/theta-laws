"""The T congruence of (23), at p ≡ 19 mod 36, using law (47). 𝔓 | π_1, ω ↦ w1, s3 = 1 + 2 w1 is √−3 at 𝔓.

    (R) T = f_φ f_φ̄(z_V/8)/(π̄_1 η(w_R)²), f_φ = Σ_{m>0} φ(m)(−4/m) q^(m²), w_R = τ_R/3, z_V = 3τ_R/p².
    (L) z_V = M_V τ_1 with M_V ∈ SL2(Z) and j(M_V, τ_1) = π̄_1², w_R = M_W ω with M_W = [[a, 2a − 1], [1, 2]],
        a = (3 − b′)/6; the annihilator of 1/p² on C/(Z + Z z_V) is (π_1²).
    (M) χ_2(M) = η(Mτ)²/((cτ + d) η(τ)²) is a character of SL2(Z), trivial on Γ(12); χ_2(M_V)³/χ_2(M_W) = e^(−πi/6)
        at every p, and on every class of (π_1 mod 4, b′ mod 72).
    (C) λ² = e^(πi/6) η(τ_1)⁶/η(ω)²: E_4(τ_1) = 1440 λ⁴, E_6(τ_1) = 54648 λ⁶, E_2*(τ_1) = 24 λ². The model
        Y² = 4X³ − 120X + 253 is 27a4.
    (H) the Hasse invariant A_p of that model is ≡ a_p(27a4) = π_1 + π̄_1 mod p.
    (S) σ = ((1 + 2ω)/π_1)_2, constant on each class of π_1 mod 4.
    (A) 4 π̄_1⁻¹ (−12)^((p−3)/2) (π̄_1²/s3)/A_p ≡ s3⁻³, and T ≡ s3⁻³ c_a c_b ≡ σ (−3)^((p−7)/4) c_a c_b mod p,
        a = (p − 7)/12, b = (5p − 11)/12.
    (P) T ≡ s~3⁻³ ρ^(−(p−1)) c_n c_(5n+2) mod p², n = (p(p − 1) − 6)/12, ρ = π̄_1(w~1), w~1 ≡ ω mod π_1².
Controls: (R) π_1 for π̄_1; (L) π̄_1² for π_1²; (M) e^(πi/6); (C) the model's twist by −1; (H) −(π_1 + π̄_1);
(S) π̄_1 for π_1; (A) −s3⁻³; (P) without ρ^(−(p−1)).
usage: python sextic23.py [pmax] [p2max], defaults 1600 and 560
"""

import itertools
import math
import os
import random
import sys
from fractions import Fraction

import cypari2
import mpmath as mp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from common import isprime, legendre  # noqa: E402
from fermat import point  # noqa: E402
from hexagon import primary  # noqa: E402
from sextic import normal, rvz_c, sums  # noqa: E402

pari = cypari2.Pari()
mp.mp.dps = 40
S3 = mp.sqrt(3)
OM = mp.mpc(-0.5, S3 / 2)
TAU1 = (-1 + 3j * S3) / 2
Z6 = mp.exp(mp.pi * 1j / 3)
TALLY = {}


def add(key, ok, ctl):
    t = TALLY.setdefault(key, [0, 0, 0])
    t[0] += bool(ok)
    t[1] += 1
    t[2] += bool(ctl)


def eta(t):
    return mp.exp(2j * mp.pi * t / 24) * mp.qp(mp.exp(2j * mp.pi * t))


def eis(k, t):
    q = mp.exp(2j * mp.pi * t)
    c = {2: -24, 4: 240, 6: -504}[k]
    return 1 + c * mp.nsum(lambda n: n ** (k - 1) * q ** n / (1 - q ** n), [1, mp.inf])


def dedekind(h, k):
    s = Fraction(0)
    for r in range(1, k):
        y = Fraction(h * r % k, k)
        if y:
            s += (Fraction(r, k) - Fraction(1, 2)) * (y - Fraction(1, 2))
    return s


def chi2(M):
    """twelfths: χ_2(M) = e^(2πi n/12), by Rademacher's formula for c > 0"""
    (a, b), (c, d) = M
    flip = 0
    if c < 0 or (c == 0 and d < 0):
        a, b, c, d, flip = -a, -b, -c, -d, 6
    if c == 0:
        return (b + flip) % 12
    phi = Fraction(a + d, c) - 12 * dedekind(d, c)
    n = phi - 3                                                 # (−i) e^(πiΦ/6) = e^(2πi (Φ − 3)/12)
    assert n.denominator == 1
    return (int(n) + flip) % 12


def mm(A, B):
    return [[A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
            [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]]]


def rand_sl2(rng, lim=30):
    while True:
        a, c = rng.randint(-lim, lim), rng.randint(1, lim)
        if math.gcd(a, c) == 1:
            d = pow(a, -1, c) if c > 1 else 1
            b = (a * d - 1) // c
            return [[a, b], [c, d]]


def lift4(M4):
    """an element of SL2(Z) ≡ M4 mod 4"""
    for a, b, c, d in itertools.product(range(-8, 9), repeat=4):
        if a * d - b * c == 1 and [[a % 4, b % 4], [c % 4, d % 4]] == M4:
            return [[a, b], [c, d]]


def matrices(p, b, x, y):
    """M_V and M_W for π_1 = x + yτ_1 and b′"""
    u, v = x * x - 7 * y * y, 2 * x * y - y * y                 # π_1² = u + vτ_1, τ_1² = −τ_1 − 7
    k = (1 - 3 * b) // 2
    e1, e2 = u - k * v, 7 * v + k * (u - v)
    a = (3 - b) // 6
    return (e1, e2, u, v), [[a, 2 * a - 1], [1, 2]]


def multiplier_checks():
    rng = random.Random(7)
    for _ in range(200):
        A, B = rand_sl2(rng), rand_sl2(rng)
        add("Mh", chi2(mm(A, B)) == (chi2(A) + chi2(B)) % 12, False)
        G = [[1, 0], [0, 1]]
        for _ in range(3):
            e = rng.randint(-2, 2)
            G = mm(G, [[1, 12 * e], [0, 1]] if rng.random() < 0.5 else [[1, 0], [12 * e, 1]])
        add("M12", chi2(mm(A, G)) == chi2(A), False)
        G4 = [[1, 0], [0, 1]]
        for _ in range(3):
            e = rng.randint(-2, 2)
            G4 = mm(G4, [[1, 4 * e], [0, 1]] if rng.random() < 0.5 else [[1, 0], [4 * e, 1]])
        add("M4", 3 * chi2(mm(A, G4)) % 12 == 3 * chi2(A) % 12, False)
        tau = mp.mpc(rng.uniform(-0.5, 0.5), rng.uniform(0.9, 1.5))
        (a, b), (c, d) = A
        lhs = eta((a * tau + b) / (c * tau + d)) ** 2
        rhs = mp.exp(2j * mp.pi * chi2(A) / 12) * (c * tau + d) * eta(tau) ** 2
        if abs(mp.im((a * tau + b) / (c * tau + d))) > 0.004:
            add("Mr", abs(lhs - rhs) < 1e-20 * abs(lhs), abs(lhs + rhs) < 1e-20 * abs(lhs))
    # every class: (x, y) mod 4 with N(π_1) ≡ 3 mod 4, b′ ≡ 9 or 45 mod 72
    for x, y, b in itertools.product(range(4), range(4), (9, 45)):
        if (x * x - x * y + 7 * y * y) % 4 != 3:
            continue
        (e1, e2, u, v), MW = matrices(1, b, x, y)
        MV = lift4([[e1 % 4, e2 % 4], [-v % 4, (u - v) % 4]])  # p² ≡ 1 mod 8 leaves M_V mod 4
        n = (3 * chi2(MV) - chi2(MW)) % 12
        add("Mc", n == 11, n == 1)


def model_checks():
    mp.mp.dps = 60
    s3 = mp.sqrt(3)
    t1, om = (-1 + 3j * s3) / 2, mp.mpc(-0.5, s3 / 2)
    L = eta(t1) ** 6 / eta(om) ** 2
    lam2 = mp.exp(mp.pi * 1j / 6) * L
    e2s = eis(2, t1) - 3 / (mp.pi * mp.im(t1))
    e4, e6 = eis(4, t1), eis(6, t1)
    ok = abs(e4 - 1440 * lam2 ** 2) < 1e-50 and abs(e6 - 54648 * lam2 ** 3) < 1e-45 and abs(e2s - 24 * lam2) < 1e-50
    add("C", ok, abs(e6 + 54648 * lam2 ** 3) < 1e-45)
    E = pari.ellinit([0, 0, 1, -30, 63])
    c27 = int(pari.ellglobalred(E)[0]) == 27 and int(E[12]) == -12288000
    # (2y + 1)² = 4x³ + b2 x² + 2 b4 x + b6 = 4x³ − 120x + 253
    add("C", c27 and int(E[5]) == 0 and 2 * int(E[6]) == -120 and int(E[7]) == 253, int(E[7]) == -253)
    mp.mp.dps = 40


def hasse(p):
    n = (p - 1) // 2
    poly = [1]
    for _ in range(n):
        out = [0] * (len(poly) + 3)
        for i, c in enumerate(poly):
            if c:
                out[i] = (out[i] + 253 * c) % p
                out[i + 1] = (out[i + 1] - 120 * c) % p
                out[i + 3] = (out[i + 3] + 4 * c) % p
        poly = out
    return poly[p - 1]


def sigma(c, d):
    """σ = ±1 with −σπ_1 ≡ ω^k or ω^k (1 + 2ω) mod 4, π_1 = c + dω"""
    def mul(u, v):
        return ((u[0] * v[0] - u[1] * v[1]) % 4, (u[0] * v[1] + u[1] * v[0] - u[1] * v[1]) % 4)
    good = {mul(w, z) for w in ((1, 0), (0, 1), (-1, -1)) for z in ((1, 0), (1, 2))}
    return next(s for s in (1, -1) if ((-s * c) % 4, (-s * d) % 4) in good)


def fphi(p, b, phi):
    tot = mp.mpc(0)
    for m in range(1, 14 * p, 2):
        if m % p:
            ph = (-3 * b * m * m) % (16 * p * p)
            tot += phi(m) * (1 if m % 4 == 1 else -1) * mp.exp(
                mp.pi * 1j * mp.mpf(ph) / (8 * p * p) - 2 * mp.pi * m * m * 3 * S3 / (16 * p * p))
    return tot


def main(pmax, p2max):
    multiplier_checks()
    model_checks()
    E27 = pari.ellinit([0, 0, 1, -30, 63])
    sclass = {}
    for p in (q for q in range(19, pmax, 36) if isprime(q)):
        A_, B_ = primary(p)
        c, d = -A_, -B_                                         # π_1 = c + dω
        (v1, v5), pib, pi1 = sums(p, True, normal(p))
        T = round((v1 * v5 / (4 * pib)).real)
        b, w1 = point(p)
        b += 6 * p * p * normal(p)
        e = (p - 1) // 6
        pw = [pow((-w1 * w1) % p, j, p) for j in range(6)]

        def phi(m, conj=False):
            j = pw.index(pow(m % p, e, p))
            return Z6 ** (-j if conj else j)
        wR = mp.mpc(-b, S3) / 6
        f1, f2 = fphi(p, b, phi), fphi(p, b, lambda m: phi(m, True))
        lhs = f1 * f2 / eta(wR) ** 2
        add("R", abs(lhs / complex(pib) - T) < 1e-8, abs(lhs / complex(pi1) - T) < 1e-8 and T)
        # (L)
        x, y = c - d // 3, d // 3                               # π_1 = x + yτ_1, as ω = (τ_1 − 1)/3
        (e1, e2, u, v), MW = matrices(p, b, x, y)
        integral = e1 % (p * p) == 0 and e2 % (p * p) == 0
        MV = [[e1 // (p * p), e2 // (p * p)], [-v, u - v]]
        zV = 3 * mp.mpc(-b, S3) / (2 * p * p)
        nu = -v * TAU1 + u - v
        pib2 = complex(pib) ** 2
        okV = integral and MV[0][0] * MV[1][1] - MV[0][1] * MV[1][0] == 1 and abs(
            (MV[0][0] * TAU1 + MV[0][1]) / nu - zV) < 1e-30 and abs(nu - pib2) < 1e-8
        okW = abs((MW[0][0] * OM + MW[0][1]) / (OM + 2) - wR) < 1e-30

        def in_lattice(Ar, Bs):                                 # (Ar + Bs√−3)/p² ∈ Z + Z z_V, Ar, Bs ∈ Q
            tt = Fraction(2) * Bs / 3
            ss = (Ar + b * Bs) / (p * p)
            return tt.denominator == 1 and ss.denominator == 1
        # π_1² = (c + dω)², ω = (−1 + √−3)/2
        def sq(cc, dd):
            re, im = Fraction(2 * cc - dd, 2), Fraction(dd, 2)  # cc + dd ω = re + im √−3
            return re * re - 3 * im * im, 2 * re * im
        ann = in_lattice(*sq(c, d)) and not in_lattice(*sq(c - d, -d))
        add("L", okV and okW and ann, in_lattice(*sq(c - d, -d)))
        # (M) at p
        n = (3 * chi2(MV) - chi2(MW)) % 12
        add("Mp", n == 11, n == 1)
        # (H)
        ap = int(pari.ellap(E27, p))
        tr = 2 * c - d
        Ap = hasse(p)
        add("H", ap == tr and (Ap - ap) % p == 0, ap == -tr)
        # (S)
        s3 = (1 + 2 * w1) % p
        sg = sigma(c, d)
        leg = legendre(s3, p)
        sclass.setdefault((c % 4, d % 4), set()).add(leg)
        add("S", sg == leg, sg == legendre((1 + 2 * w1 * w1) % p, p))
        # (A)
        pib_m = (-(A_ + B_ * (-1 - w1))) % p
        const = 4 * pow(pib_m, -1, p) * pow(-12, (p - 3) // 2, p) * pib_m * pib_m * pow(s3, -1, p) * pow(Ap, -1, p) % p
        s3i3 = pow(s3, -3, p)
        ca, cb = rvz_c((p - 7) // 12, p), rvz_c((5 * p - 11) // 12, p)
        add("Ac", const == s3i3, const == (-s3i3) % p)
        okA = (T - s3i3 * ca * cb) % p == 0 and (s3i3 - sg * pow(-3, (p - 7) // 4, p)) % p == 0
        add("A", okA, (T + s3i3 * ca * cb) % p == 0 and (T % p))
        # (P)
        if p < p2max and T % p:
            M = p * p
            wt = w1
            for _ in range(3):
                wt = (wt - (wt * wt + wt + 1) * pow(2 * wt + 1, -1, M)) % M
            rho = (-(A_ + B_ * (-1 - wt))) % M
            st = (1 + 2 * wt) % M
            n1 = (p * (p - 1) - 6) // 12
            core = pow(st, -3, M) * rvz_c(n1, M) * rvz_c(5 * n1 + 2, M) % M
            add("P", (core * pow(rho, -(p - 1), M) - T) % M == 0, (core - T) % M == 0)
        print(f"p={p}: T = {T}, T mod p = {T % p}, s3⁻³ c_a c_b mod p = {s3i3 * ca * cb % p}, σ = {sg}", flush=True)
    for v in sclass.values():
        add("Sc", len(v) == 1, False)
    for key, text in (
        ("R", "T = f_φ f_φ̄(z_V/8)/(π̄_1 η(w_R)²)"),
        ("L", "M_V, M_W integral of determinant 1, j(M_V, τ_1) = π̄_1², annihilator of 1/p² is (π_1²)"),
        ("Mh", "χ_2 multiplicative, random pairs"),
        ("M12", "χ_2 trivial on Γ(12), random"),
        ("M4", "χ_2³ trivial on Γ(4), random"),
        ("Mr", "η(Mτ)² = χ_2(M)(cτ + d)η(τ)², random M, τ"),
        ("Mc", "χ_2(M_V)³/χ_2(M_W) = e^(−πi/6) on every class (π_1 = x + yτ_1 mod 4, b′ mod 72)"),
        ("Mp", "χ_2(M_V)³/χ_2(M_W) = e^(−πi/6) at each p"),
        ("C", "E_4, E_6, E_2* at τ_1 through λ², and 27a4"),
        ("H", "A_p ≡ a_p(27a4) = π_1 + π̄_1 mod p"),
        ("S", "σ = ((1 + 2ω)/π_1)_2"),
        ("Sc", "((1 + 2ω)/π_1)_2 constant on each class of π_1 mod 4 met"),
        ("Ac", "4 π̄_1⁻¹ (−12)^((p−3)/2) (π̄_1²/s3)/A_p ≡ s3⁻³ mod p"),
        ("A", "T ≡ s3⁻³ c_a c_b ≡ σ (−3)^((p−7)/4) c_a c_b mod p"),
        ("P", "T ≡ s~3⁻³ ρ^(−(p−1)) c_n c_(5n+2) mod p²"),
    ):
        ok, n, ct = TALLY.get(key, [0, 0, 0])
        print(f"({key}) {text}: {ok} of {n}; control: {ct} of {n}")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1600, int(sys.argv[2]) if len(sys.argv) > 2 else 560)
