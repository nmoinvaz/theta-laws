"""Law (180), the L lines of (19), (158), (177), (178) and (181) at every conductor built from split primes, and each
step of their proofs.

Each line holds at every primitive character Φ of (Z/N)*, with N for n, at every N built from primes split in K,
prime powers included. The proof of each is that of its squarefree case with the lines of (179): n' = gcd(u − 1, N),
m = N/n', v = (u − 1)/n', and A₀ in place of n'x, with −A₀v ≡ b(1 + u) mod m (−A₀v ≡ uw − w² over Z[ω], w ≡ ω) and A₀
in the class of n'x: mod 2d and odd at (177), odd at (178), mod 8 at (158) and mod 3 at (19). The lattice is
mZ + γZ with γ = (A₀ + n'√−d)/2, A₀ + n'i, A₀ + n'√−2 or A₀ + n'ω.

    (177) L(E ⊗ Φ, 1) = π|ϑ_Φ(τ)|²/(d^(1/4) N), τ = (b + √−d)/(16N²), ϑ with weights (−4/k)
    (178) L(E₀ ⊗ Φ, 1) = π|S_Φ(w)|²/(2N), b odd; L(E₃ ⊗ Φ, 1) = π|S_Φ(w)|²/N, b even;
          L(E₂ ⊗ Φ, 1) = π|θ_Φ(8w)|²/(2√2 N), b odd; w = (b + i)/(16N²)
    (158) L(E⁽⁻¹⁾ ⊗ Φ, 1) = π|θ_Φ(τ)|²/(2^(3/4) N), b odd; L(E ⊗ Φ, 1) = π|ϑ_Φ(τ/4)|²/(2^(3/4) N);
          τ = (b + √−2)/(2N²)
    (19)  the first line at Φ(w) = 1, ω, the third and the fourth, τ = (b + √−3)/(2N²)
    (181) L(E⁽⁻¹⁾ ⊗ Φ, 1) = π|θ_Φ(τ/2)|²/(48^(1/4) N), τ as in (19), at both classes of b mod 4N²

Checks: at every line of 29 pairs of field and N, each with a prime square or higher power: the line set against the
lattice over a period of N·O_K, and each expansion, Poisson sum and per-line identity of the squarefree proof; each
line against PARI at every primitive Φ of 17 such pairs.

Controls, counted where they predict a different value: those of the squarefree scripts (the wrong class of A₀ in the
expansion, conj Θ for Θ or the other line's theta in the Poisson sum, Θ(4v) + A(v) for S(v) at (181), the other
weight or 1/u in the per-line identity, θ_Φ̄ for θ_Φ against PARI), and at the lines where an odd prime divides
gcd(m, n'), the squarefree lattice mZ + n'(x + ·)Z, which needs n' | A₀.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/powerlines.py
"""

import cmath
import math
import multiprocessing as mp_
import os
import sys

import cypari2
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import gaussianlines as G  # noqa: E402
import hextwist4 as H  # noqa: E402
import inert2lines as I2  # noqa: E402
import ringcomposite as RC  # noqa: E402
import sqrt2lines as Q  # noqa: E402
from hexcomposite import crt  # noqa: E402
from ringclass import hecke, odd_k, theta_k  # noqa: E402
from sqrt2lines import close  # noqa: E402
from sqrt7conductors import characters, factor  # noqa: E402
from sqrt7lines import lseries  # noqa: E402

LINES = {"177": [(11, "3^2"), (11, "3^3"), (11, "5^2"), (11, "3^2 5"), (19, "5^2"), (19, "7^2"), (43, "11^2"),
                 (67, "17^2")],
         "178": ["5^2", "5^3", "13^2", "5^2 13", "17^2"],
         "158": ["3^2", "3^3", "3^4", "11^2", "3^2 11", "17^2"],
         "19": ["7^2", "7^3", "13^2", "7^2 13", "19^2"],
         "181": ["7^2", "7^3", "13^2", "7^2 13", "19^2"]}
PARI = {"177": [(11, "3^2"), (11, "3^3"), (11, "5^2"), (19, "5^2")], "178": ["5^2", "5^3", "13^2"],
        "158": ["3^2", "3^3", "11^2"], "19": ["7^2", "13^2"], "181": ["7^2", "7^3", "13^2", "7^2 13", "19^2"]}


def root(D, p, e):
    """r² ≡ −D mod p^e, by Hensel"""
    r = next(r for r in range(p) if (r * r + D) % p == 0)
    m = p
    while m < p ** e:
        m *= p
        r = (r - (r * r + D) * pow(2 * r, -1, m)) % m
    return r


def base(fac, D, res, mod):
    """N and b with b² ≡ −D mod N², b ≡ res mod `mod`"""
    N = math.prod(p ** e for p, e in fac.items())
    r = crt([root(D, p, 2 * e) for p, e in fac.items()], [p ** (2 * e) for p, e in fac.items()])
    b = crt([r, res], [N * N, mod])
    assert (b * b + D) % (N * N) == 0
    return N, b


def cut(N, u):
    """n', m and v of the line of u"""
    n1 = math.gcd(u - 1, N)
    return n1, N // n1, (u - 1) // n1


def first(N, u, rhs, res, mod):
    """A₀ with −A₀v ≡ rhs mod m and A₀ ≡ res mod `mod`"""
    n1, m, v = cut(N, u)
    if m == 1:
        return res % mod
    return crt([-rhs * pow(v, -1, m) % m, res], [m, mod])


def odd_gcd(m, n1):
    g = math.gcd(m, n1)
    while g % 2 == 0:
        g //= 2
    return g


def members(N, u, b, a0, half, cond):
    """mismatches between the line set and mZ + γZ over a period of N·O_K; cond(a, c) is 0 on the line"""
    n1, m, _ = cut(N, u)
    A, C = np.meshgrid(np.arange((2 if half else 1) * N, dtype=np.int64), np.arange(N, dtype=np.int64))
    A, C = A.ravel(), C.ravel()
    if half:
        ok = (A - C) % 2 == 0
        A, C = A[ok], C[ok]
    in_line = cond(A, C) == 0
    mod = 2 * m if half else m
    in_lat = (C % n1 == 0) & ((A - (C // n1) * (a0 % mod)) % mod == 0)
    return int(np.sum(in_line != in_lat))


def new_counts(keys):
    c = dict(n=0, mixed=0, mem=0, gcd=0, shape=0)
    for k in keys:
        c[k] = 0
        c[k + "_ctl"], c[k + "_lines"] = 0, 0
    return c


def control(c, key, lhs, good, bad):
    """a control counts only where it predicts a different value"""
    if not close(good, bad):
        c[key + "_lines"] += 1
        c[key + "_ctl"] += close(lhs, bad)


def common(c, N, u, m, n1, a0, bad):
    c["n"] += 1
    c["mixed"] += 1 < m < N
    c["mem"] += bad == 0
    g = odd_gcd(m, n1)
    if g > 1:
        c["gcd"] += 1
        c["shape"] += a0 % g == 0


def steps177(d, fac):
    N, b = base(fac, d, 1, 2)
    assert (b * b + d) % (4 * N * N) == 0
    t = I2.partial(N, b, d)
    idx = np.arange(N)
    c = new_counts(("exp", "poi", "line"))
    E = {}
    br = b % (2 * N)
    for u in (u for u in range(1, N + 1) if math.gcd(u, N) == 1):
        n1, m, _ = cut(N, u)
        a0 = first(N, u, b * (1 + u), d, 2 * d)
        bad = members(N, u, b, a0, True, lambda A, C: (A * (1 - u) - C * br % (2 * N) * (1 + u)) % (2 * N))
        common(c, N, u, m, n1, a0, bad)
        z = (a0 + n1 * 1j * math.sqrt(d)) / (2 * m)
        e = I2.eis((2 * m, 0), (a0, n1), d, lambda a: I2.leg(2 * a, d))
        e_ctl = I2.eis((2 * m, 0), (a0, n1), d, lambda a: 1)
        g = I2.big_theta(z / d, d)
        T = np.sum(t[u * idx % N] * t.conjugate())
        lhs = math.sqrt(d) * m / (2 * math.pi) * e
        c["exp"] += close(lhs, g.conjugate())
        control(c, "exp", lhs, g.conjugate(), I2.big_theta((z + 1) / d, d).conjugate())
        k = N / (m * d ** 0.25)
        c["poi"] += close(T, k * g.conjugate())
        control(c, "poi", T, k * g.conjugate(), k * g)
        k = d ** 0.25 * N / (2 * math.pi)
        c["line"] += close(T, k * e)
        control(c, "line", T, k * e, k * e_ctl)
        E[u % N] = e
    return N, b, c, t, E


def steps178(fac):
    N, bo = base(fac, 1, 1, 2)
    _, be = base(fac, 1, 0, 2)
    t = G.sums(N, (bo, be))
    idx = np.arange(N)
    c = new_counts(("exp", "poi", "line"))
    c.update(exp0=0, exp2=0, exp3=0, zero=0, poi0=0, poi2=0, poi3=0, line0=0, line2=0, line3=0)
    E = {}
    for u in (u for u in range(1, N + 1) if math.gcd(u, N) == 1):
        n1, m, _ = cut(N, u)
        a0 = first(N, u, bo * (1 + u), 1, 2)
        bad = members(N, u, bo, a0, False, lambda A, C: (A * (1 - u) - C * (bo % N) * (1 + u)) % N)
        common(c, N, u, m, n1, a0, bad)
        z = (a0 + n1 * 1j) / m
        e = {k: G.eis((m, 0), (a0, n1), G.weight(k)) for k in range(4)}
        g0, g3, g2 = G.theta(z / 2).conjugate(), G.theta(z / 2, True).conjugate(), G.theta(z / 2 + 0.5).conjugate()
        c["zero"] += abs(e[1]) < 1e-9
        lhs = 4 * m / math.pi * e[0]
        c["exp0"] += close(lhs, g0)
        control(c, "exp", lhs, g0, G.theta((z + 1) / 2).conjugate())
        c["exp3"] += close(2 * m / math.pi * e[3], g3)
        c["exp2"] += close(4 * m / math.pi * e[2], g2)
        T0, T3, T2 = (np.sum(t[s][u * idx % N] * t[s].conjugate()) for s in ("S0", "S3", "th"))
        k = N / (2 * m)
        c["poi0"] += close(T0, k * g0)
        control(c, "poi", T0, k * g0, k * g0.conjugate())
        c["poi3"] += close(T3, k * g3)
        c["poi2"] += close(T2, N / (math.sqrt(2) * m) * g2)
        c["line0"] += close(T0, 2 * N / math.pi * e[0])
        control(c, "line", T3, N / math.pi * e[3], 2 * N / math.pi * e[0])
        c["line3"] += close(T3, N / math.pi * e[3])
        c["line2"] += close(T2, 2 * math.sqrt(2) * N / math.pi * e[2])
        E[u % N] = e
    for k in ("exp", "poi", "line"):
        c[k] = min(c[k + "0"], c[k + "2"], c[k + "3"])
    return N, bo, c, t, E


def steps158(fac, four, res, mod):
    N, b = base(fac, 2, res, mod)
    t = Q.partial(N, b, four)
    idx = np.arange(N)
    c = new_counts(("exp", "poi", "line"))
    E = {}
    for u in (u for u in range(1, N + 1) if math.gcd(u, N) == 1):
        n1, m, _ = cut(N, u)
        a0 = first(N, u, b * (1 + u), 0, 8)
        bad = members(N, u, b, a0, False, lambda A, C: (A * (1 - u) - C * (b % N) * (1 + u)) % N)
        common(c, N, u, m, n1, a0, bad)
        z = (a0 + n1 * 1j * Q.R2) / m
        e = Q.eis((m, 0), (a0, n1), Q.weight(four))
        e_ctl = Q.eis((m, 0), (a0, n1), Q.weight(not four))
        z4 = (first(N, u, b * (1 + u), 4, 8) + n1 * 1j * Q.R2) / m
        g, g_ctl = Q.gser(z, four), Q.gser(z, not four)
        T = np.sum(t[u * idx % N] * t.conjugate())
        lhs = Q.R2 * m / math.pi * e
        c["exp"] += close(lhs, g.conjugate())
        control(c, "exp", lhs, g.conjugate(), Q.gser(z4, four).conjugate())
        c["poi"] += close(2 ** 0.75 * T, N / m * g.conjugate())
        control(c, "poi", 2 ** 0.75 * T, N / m * g.conjugate(), N / m * g_ctl.conjugate())
        k = 2 ** -0.25 * N / math.pi
        c["line"] += close(T, k * e)
        control(c, "line", T, k * e, k * e_ctl)
        E[u % N] = e
    return N, b, c, t, E


def eis19(m, n1, a0, sym):
    """Σ_{β ∈ mZ + (A₀ + n'ω)Z, β ≡ 1 mod 2√−3} (sym/Nβ)/β̄, Hecke-regularized"""
    v1, v2 = (m, 0), (a0, n1)
    while True:
        if RC.nrm(v2) < RC.nrm(v1):
            v1, v2 = v2, v1
        p = v2[0] * (v1[0] - v1[1]) + v2[1] * v1[1]
        q = v2[1] * v1[0] - v2[0] * v1[1]
        t = (2 * p - q + RC.nrm(v1)) // (2 * RC.nrm(v1))
        if t == 0:
            break
        v2 = (v2[0] - t * v1[0], v2[1] - t * v1[1])
    if v2[1] * v1[0] - v2[0] * v1[1] < 0:
        v2 = (-v2[0], -v2[1])
    c = np.zeros((24, 24))
    for j in range(24):
        for k in range(24):
            re, im = j * v1[0] + k * v2[0], j * v1[1] + k * v2[1]
            if re % 2 and im % 2 == 0 and (re + im) % 3 == 1:
                c[j, k] = RC.weight(RC.nrm((re, im)), sym)
    return hecke(c, 24, RC.cx(v2) / RC.cx(v1)).conjugate() / RC.cx(v1).conjugate()


def lines19(fac):
    N, b = base(fac, 3, 1, 2)
    assert (b * b + 3) % (4 * N * N) == 0
    w = (b - 1) // 2 % N
    assert (w * w + w + 1) % N == 0
    ln = {}
    for u in (u for u in range(1, N + 1) if math.gcd(u, N) == 1):
        n1, m, _ = cut(N, u)
        a0 = first(N, u, u * w - w * w, 2, 3)
        ln[u % N] = (m, n1, a0, (a0 + n1 * RC.W) / m, (-1) ** a0 * 1j,
                     eis19(m, n1, a0, 1), eis19(m, n1, a0, -2), eis19(m, n1, a0, 2))
    return N, b, w, {md: RC.partial(N, b, md) for md in ("1", "half", "4")}, ln


def steps19(fac):
    N, b, w, th, ln = data = lines19(fac)
    c = new_counts(("exp", "poi", "line"))
    chi = 1 if N % 4 == 1 else -1
    om = cmath.exp(2j * math.pi / 3)
    idx = np.arange(N)
    for u, (m, n1, a0, z, eta, e, e2, e4) in ln.items():
        bad = members(N, u, b, a0, False, lambda S, T: (S * (1 - u) - T * ((u * w - w * w) % N)) % N)
        common(c, N, u, m, n1, a0, bad)
        E1 = sum(ln[u * pow(w, j, N) % N][5] for j in range(3))
        E2 = sum(om ** j * ln[u * pow(w, j, N) % N][5] for j in range(3))
        a, al = theta_k(2 * z / 3).conjugate(), odd_k(z / 6).conjugate()
        a2 = (theta_k(8 * z / 3) - odd_k(2 * z / 3)).conjugate()
        al2 = odd_k(z / 6, chi=True).conjugate()
        T, T2, T4 = (np.sum(th[md][u * idx % N] * th[md].conjugate()) for md in ("1", "half", "4"))
        Ti, T2i, T4i = (np.sum(th[md][pow(u, -1, N) * idx % N] * th[md].conjugate()) for md in ("1", "half", "4"))
        k = 2 * RC.S3 * m / math.pi

        def expand(f):
            return (k * E1, a + RC.S3 * f * al), (k * E2, a - RC.S3 * f * al), (k * e2, a2 + chi * f * al2), \
                (k * e4, a2 - chi * f * al2)

        def poisson(f):
            return (RC.R2 * T, N / m * (a + f * al)), (RC.R2 * T2, N / m * (a2 + chi * f * al2)), \
                (RC.R2 * T4, N / m * (a2 - chi * f * al2))

        def per_line(t, t2, t4):
            return (RC.R2 * t, N / math.pi * ((RC.S3 + 1) * E1 + (RC.S3 - 1) * E2)), (t2, RC.Q4 * N / math.pi * e2), \
                (t4, RC.Q4 * N / math.pi * e4)

        def holds(pairs):
            return all(close(x, y) for x, y in pairs)

        for key, good, bad, side in (("exp", expand(eta), expand(-eta), 1), ("poi", poisson(eta), poisson(-eta), 1),
                                     ("line", per_line(T, T2, T4), per_line(Ti, T2i, T4i), 0)):
            c[key] += holds(good)
            if any(not close(g[side], h[side]) for g, h in zip(good, bad)):
                c[key + "_lines"] += 1
                c[key + "_ctl"] += holds(bad)
    return N, c, data


def steps181(fac):
    N, b = base(fac, 3, 1, 2)
    w = (b - 1) // 2 % N
    th = H.theta(N, b)
    c = new_counts(("exp", "poi", "line"))
    idx = np.arange(N)
    E = {}
    for u in (u for u in range(1, N + 1) if math.gcd(u, N) == 1):
        n1, m, _ = cut(N, u)
        a0 = first(N, u, u * w - w * w, 2, 3)
        bad = members(N, u, b, a0, False, lambda S, T: (S * (1 - u) - T * ((u * w - w * w) % N)) % N)
        common(c, N, u, m, n1, a0, bad)
        z = (a0 + n1 * RC.W) / m
        e = E[u % N] = eis19(m, n1, a0, -1)
        T = np.sum(th[u * idx % N] * th.conjugate())
        Ti = np.sum(th[pow(u, -1, N) * idx % N] * th.conjugate())
        good = (theta_k(4 * z / 3) - odd_k(z / 3)).conjugate()
        wrong = (theta_k(4 * z / 3) + odd_k(z / 3)).conjugate()
        lhs = 2 * RC.S3 * m / math.pi * e
        rhs = math.sqrt(2 * RC.S3) * m / (math.sqrt(2) * N) * T
        for key, x, y, z_ in (("exp", lhs, good, wrong), ("poi", rhs, good, wrong),
                              ("line", H.C * N / math.pi * e, T, Ti)):
            c[key] += close(x, y)
            control(c, key, x, y, z_)
    return N, c, (b, w, th, E)


def pari_new():
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(40)
    return pari


def pari177(args):
    d, fac = args
    pari = pari_new()
    N, b, _, t, E = steps177(d, fac)
    c = dict(n=0, ok=0, zero=0, hecke=0, ctl=0, cplx=0, feq=-999)
    top = 40 * d * N
    Nb, beta, u, A = I2.lattice(N, b, d, top)
    wt = np.array([I2.leg(2 * int(a), d) for a in A])
    for ch in characters(fac):
        c["n"] += 1
        a = np.zeros(top + 1)
        np.add.at(a, Nb, (beta * ch[u]).real * wt / 2)
        lv, feq = lseries(pari, a, d * d * N * N)
        c["feq"] = max(c["feq"], feq)
        val = math.pi * abs(np.sum(ch * t)) ** 2 / (d ** 0.25 * N)
        c["ok"] += close(lv, val)
        c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
        c["hecke"] += close(sum(ch[k] * v for k, v in E.items()) / 2, lv)
        bar = math.pi * abs(np.sum(ch.conjugate() * t)) ** 2 / (d ** 0.25 * N)
        if not close(bar, val):
            c["cplx"] += 1
            c["ctl"] += close(lv, bar)
    return f"(177) d = {d}", N, c


def pari178(fac):
    pari = pari_new()
    N, bo, _, t, E = steps178(fac)
    top = 40 * 256 * N
    Nb, beta, u, C = G.lattice(N, bo, top)
    c = dict(n=0, ok=0, zero=0, hecke=0, ctl=0, cplx=0, feq=-999)
    for kappa, (_, cond, _) in G.CURVES.items():
        wt = 1j ** (kappa * (C // 2) % 4)
        for ch in characters(fac):
            c["n"] += 1
            a = np.zeros(top + 1, complex)
            np.add.at(a, Nb, beta * wt * ch[u])
            lv, feq = lseries(pari, a.real, cond * N * N)
            c["feq"] = max(c["feq"], feq)
            val = G.value(kappa, ch, t, N)
            c["ok"] += close(lv, val)
            c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
            c["hecke"] += close(sum(ch[k] * v[kappa] for k, v in E.items()), lv)
            if kappa in (0, 3):
                bar = G.value(kappa, ch.conjugate(), t, N)
                if not close(bar, val):
                    c["cplx"] += 1
                    c["ctl"] += close(lv, bar)
    return "(178), the four curves", N, c


def pari158(fac):
    pari = pari_new()
    N = math.prod(p ** e for p, e in fac.items())
    top = int(20 * 16 * N)
    c = dict(n=0, ok=0, zero=0, hecke=0, ctl=0, cplx=0, feq=-999)
    for four in (False, True):
        _, b, _, t, E = steps158(fac, four, 0 if four else 1, 8 if four else 2)
        Nb, beta, u, A, C = Q.lattice(N, b, top)
        wt = np.array([Q.weight(four)(a, cc) for a, cc in zip(A, C)])
        for ch in characters(fac):
            c["n"] += 1
            a = np.zeros(top + 1)
            np.add.at(a, Nb, (beta * ch[u]).real * wt / 2)
            lv, feq = lseries(pari, a, 256 * N * N)
            c["feq"] = max(c["feq"], feq)
            val = math.pi * abs(np.sum(ch * t)) ** 2 / (2 ** 0.75 * N)
            c["ok"] += close(lv, val)
            c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
            c["hecke"] += close(sum(ch[k] * v for k, v in E.items()) / 2, lv)
            bar = math.pi * abs(np.sum(ch.conjugate() * t)) ** 2 / (2 ** 0.75 * N)
            if not close(bar, val):
                c["cplx"] += 1
                c["ctl"] += close(lv, bar)
    return "(158), both lines", N, c


def pari19(fac):
    pari = pari_new()
    N, _, (_, b, w, th, ln) = steps19(fac)
    c = dict(n=0, ok=0, zero=0, hecke=0, ctl=0, cplx=0, feq=-999, w2=0, w2_n=0)
    tops = {1: int(20 * 6 * N), -2: int(20 * 24 * N), 2: int(20 * 24 * N)}
    lats = {s: RC.lattice(N, w, tp) for s, tp in tops.items()}
    for ch in characters(fac):
        kd = min(range(3), key=lambda j: abs(ch[w] - cmath.exp(2j * math.pi * j / 3)))
        for i, (sym, md) in enumerate(((1, "1"), (-2, "half"), (2, "4"))):
            if sym == 1 and kd == 2:
                c["w2_n"] += 1
                c["w2"] += abs(np.sum(ch * th["1"])) < 1e-9 * np.abs(th["1"]).max()
                continue
            c["n"] += 1
            lv, feq, _ = RC.lvalue(pari, ch, lats[sym], sym, (36 if sym == 1 else 576) * N * N, tops[sym])
            c["feq"] = max(c["feq"], feq)
            cst = (RC.C9 if kd == 0 else RC.C6) if sym == 1 else RC.Q4
            val = math.pi * abs(np.sum(ch * th[md])) ** 2 / (cst * N)
            c["ok"] += close(lv, val)
            c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
            c["hecke"] += close(sum(ch[u] * v[5 + i] for u, v in ln.items()), lv)
            bar = math.pi * abs(np.sum(ch.conjugate() * th[md])) ** 2 / (cst * N)
            if not close(bar, val):
                c["cplx"] += 1
                c["ctl"] += close(lv, bar)
    return "(19), lines 1, 3, 4", N, c


def pari181(fac):
    pari = pari_new()
    N, _, (b, w, th, E) = steps181(fac)
    th2 = H.theta(N, b + 2 * N * N)
    top = int(20 * 12 * N)
    lat = RC.lattice(N, w, top)
    c = dict(n=0, ok=0, ok2=0, zero=0, hecke=0, ctl=0, cplx=0, feq=-999)
    for ch in characters(fac):
        lv, feq, _ = RC.lvalue(pari, ch, lat, -1, 144 * N * N, top)
        c["n"] += 1
        c["feq"] = max(c["feq"], feq)
        val, val2 = (math.pi * abs(np.sum(ch * t)) ** 2 / (H.C * N) for t in (th, th2))
        c["ok"] += close(lv, val)
        c["ok2"] += close(lv, val2)
        c["zero"] += abs(lv) < 1e-9 and abs(val) < 1e-9
        c["hecke"] += close(sum(ch[u] * e for u, e in E.items()), lv)
        bar = math.pi * abs(np.sum(ch.conjugate() * th)) ** 2 / (H.C * N)
        if not close(bar, val):
            c["cplx"] += 1
            c["ctl"] += close(lv, bar)
    return "(181)", N, c


def run_lines(job):
    law, arg = job
    if law == "177":
        d, s = arg
        N, _, c, _, _ = steps177(d, factor(s))
        return f"(177) d = {d}", N, s, c
    if law == "178":
        N, _, c, _, _ = steps178(factor(arg))
        return "(178)", N, arg, c
    if law == "158":
        out = []
        for four, res, mod in ((False, 1, 2), (True, 0, 8), (True, 1, 2)):
            N, b, c, _, _ = steps158(factor(arg), four, res, mod)
            out.append((four, res, mod, c))
        return "(158)", N, arg, out
    if law == "181":
        N, c, _ = steps181(factor(arg))
        return "(181)", N, arg, c
    N, c, _ = steps19(factor(arg))
    return "(19)", N, arg, c


def run_pari(job):
    law, arg = job
    if law == "177":
        return pari177((arg[0], factor(arg[1])))
    return {"178": pari178, "158": pari158, "19": pari19, "181": pari181}[law](factor(arg))


def fmt(c):
    shape = f"; the squarefree lattice at {c['shape']} of {c['gcd']}" if c["gcd"] else ""
    return (f"{c['n']} lines ({c['mixed']} mixed, {c['gcd']} with an odd prime in gcd(m, n')); line = lattice at "
            f"{c['mem']}{shape}; expansions at {c['exp']}, control at {c['exp_ctl']} of {c['exp_lines']}; Poisson "
            f"sums at {c['poi']}, control at {c['poi_ctl']} of {c['poi_lines']}; per-line identities at {c['line']}, "
            f"control at {c['line_ctl']} of {c['line_lines']}")


def main():
    jobs = [(law, a) for law, args in LINES.items() for a in args]
    pjobs = [(law, a) for law, args in PARI.items() for a in args]
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for law, N, s, c in pool.imap(run_lines, jobs):
            if law == "(158)":
                for four, res, mod, cc in c:
                    line = "E, ϑ_Φ(τ/4)" if four else "E⁽⁻¹⁾, θ_Φ(τ)"
                    print(f"{law} {line}, b ≡ {res} mod {mod}, N = {N} = {s}: {fmt(cc)}", flush=True)
            else:
                extra = f"; E₁ = 0 at {c['zero']}" if law == "(178)" else ""
                print(f"{law}, N = {N} = {s}: {fmt(c)}{extra}", flush=True)
        for name, N, c in pool.imap(run_pari, pjobs):
            w2 = (f"; at the {c['w2_n']} Φ with Φ(w) = ω², θ_Φ(τ) = 0 at {c['w2']}" if "w2" in c else "")
            b2 = f", at b + 2N² at {c['ok2']}" if "ok2" in c else ""
            print(f"{name}, N = {N}: {c['n']} L-values at the primitive Φ; the line at {c['ok']}{b2} ({c['zero']} "
                  f"with both sides 0), the Hecke step at {c['hecke']}; worst functional equation "
                  f"2^{c['feq']:.0f}; θ_Φ̄ (control) at {c['ctl']} of {c['cplx']}{w2}", flush=True)


if __name__ == "__main__":
    main()
