"""Law (183): law (20) at squarefree n, the ring class twists of x³ + y³ = 1 at composite conductor.

Let n be squarefree with every prime ≡ 1 mod 3, π₁ = ∏ π_p with π_p ≡ 1 mod 3 of norm p, w₁ ≡ ω mod π₁, and φ a
character of (Z/n)* nontrivial at each prime of n. Let b′ be odd with b′ ≡ 0 mod 3 and b′ ≡ 2w₂ + 1 mod n², where
w₂ ≡ ω mod π₁², τ_R = (−b′ + √−3)/2, and θ_r, ϑ_r, θ_φ, ϑ_φ and F as in (20) with n for p. Then

    (183) L(F ⊗ φ, 1) = 2π·|θ_φ|²/(9·3^(1/4)·n)          if φ(w₁) = 1
          L(F ⊗ φ, 1) = π·|ϑ_φ|²/(c·n), φ odd,  c = 2·3^(3/4) if φ(w₁) = 1,  c = 3^(3/4) if φ(w₁) = ω
          ϑ_φ = 0 and L(F ⊗ φ, 1) = 0 if φ(w₁) = ω²;  L(F ⊗ φ, 1) = 0 if φ(w₁) = ω and φ is even

With q = π̄₁ in (19), φ(w) = φ(w₁)², so the second line at φ(w₁) = ω gives L(E ⊗ φ, 1) = 3^(1/4)·π·|ϑ_φ|²/(2n) at
odd φ with φ(w) = ω², and at φ(w₁) = 1, F ⊗ φ is E⁽¹⁶⁾ ⊗ φ of (182): y² = x³ + 16 at φ(w) = 1.

The proof is that of (20) on the lines of (19) at composite n: 𝔟_u = mZ + n′(x + ω)Z with u keyed mod q = π̄₁,
z = n′(x + ω)/m and z₉ = n′(x₉ + ω)/m, x₉ ≡ x mod m, x₉ ≡ 5 mod 9. At every line,

    Poisson  X_u = Σ_k θ_{uk}·conj θ_k = 3^(−1/4)(n/m) Σ (−1)^d e^(−πit/3) e^(πi·h n′ t d/m) e^(−π|dτ_R − nt|²/(√3m²))
             Y_u = Σ_k ϑ_{uk}·conj ϑ_k = 3^(−3/4)(n/m) Σ (−1)^(d+t) e^(πi·h n′ t d/m) e^(−π|3dτ_R − nt|²/(3√3m²))
    closed   X_u = 3^(−1/4)(n/m)·conj B(z/3),  Y_u = 3^(−3/4)(n/m)·conj Θ₃(z₉/9)
    Hecke    m·G_5(𝔟_u) = 4π/(3√3)·conj B(z/3),  m·[H(𝔟_u) − H(𝔟_−u)] = 4π/√3·conj Θ₃(z₉/9),  H = G_3 + 2G_5

with h odd, h ≡ (u + 1)/(u − 1) mod m.

Checks: each line against PARI at every φ of five n, with the Hecke step and the root number; the coefficients of
y² = x³ + 16, x³ + 1, x³ + 4 against F ⊗ φ at φ(w₁) = 1, ω, ω²; (19) at φ(w) = ω² by Hecke's step; the cubic φ
against x³ + y³ = D; each step at every line of five n; the table of κ at every class of m and n′ mod 9.

Controls, counted where they predict a different value: θ_φ̄ and ϑ_φ̄ for θ_φ and ϑ_φ; the opposite root number;
the other two curves; −u for u in the per-line identities; the phase without n′ in the Poisson sums; z + 1 and
x₉ ≡ 2 mod 9 in the closed forms and the table.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/fermatcomposite.py
"""

import cmath
import math
import multiprocessing as mp_
import os
import sys

import cypari2
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import fermat as FM  # noqa: E402
import hexcube4 as HC  # noqa: E402
import ringcomposite as R  # noqa: E402
from hexagon import primary  # noqa: E402
from ringclass import hecke  # noqa: E402

S3 = math.sqrt(3)
OM = complex(-0.5, S3 / 2)
CR, CO = 2 * math.pi / (9 * 3 ** 0.25), [math.pi / (2 * 3 ** 0.75), math.pi / 3 ** 0.75]
PARI_PS = ([7, 13], [7, 19], [7, 31], [13, 19], [7, 37])
POISSON_TOP = 300
LINE_PS = ([7, 13], [7, 19], [13, 19], [7, 31], [7, 13, 19])


def point(ps):
    """n, b′ odd ≡ 0 mod 3 with b′ ≡ 2w₂ + 1 mod n², and w₁ ≡ ω mod π₁"""
    w1s, w2s = [], []
    for p in ps:
        a, b = primary(p)
        c, d = -a, -b
        s, t = c * c - d * d, 2 * c * d - d * d                  # π_p² = s + tω
        w2s.append((-s * pow(t, -1, p * p)) % (p * p))
        w1s.append((-c * pow(d, -1, p)) % p)
    n = math.prod(ps)
    b0 = (2 * R.crt(w2s, [p * p for p in ps]) + 1) % (n * n)
    bp = next(x for x in range(b0, b0 + 6 * n * n + 1, n * n) if x % 2 and x % 3 == 0)
    return n, bp, R.crt(w1s, list(ps))


def thetas(n, b):
    """θ_{r(k)} and ϑ_{r(k)} for k mod n, by (20)'s sums with n for p"""
    th, va = np.zeros(n, complex), np.zeros(n, complex)
    for k in range(n):
        r = next(x for x in range(k, 7 * n, n) if x % 6 == 1)
        kk = np.arange(-(r // n) - 12, -(r // n) + 13)
        m = 6 * n * kk + 6 * r - n
        ph = (-(b * m * m)) % (144 * n * n)
        th[k] = np.sum((-1.0) ** kk * np.exp(1j * np.pi * ph / (72 * n * n) - np.pi * S3 / 2 * m * m / (36 * n * n)))
        r = next(x for x in range(k, 3 * n, n) if x % 2)
        kk = np.arange(-(r // n) - 12, -(r // n) + 13)
        m = 2 * n * kk + 2 * r + n
        ph = (-3 * b * m * m) % (16 * n * n)
        va[k] = np.sum((-1.0) ** kk * np.exp(1j * np.pi * ph / (8 * n * n) - np.pi * 3 * S3 * m * m / (8 * n * n)))
    return th, va


def lattice(n, w1, top, kind):
    """Nβ, β, u = β/β̄ mod π₁ and j(β) over β prime to n with Nβ ≤ top: β ≡ 1 mod 3 for F, mod 2√−3 for E"""
    lim = math.isqrt(4 * top // 3) + 2
    X, Y = np.meshgrid(np.arange(-lim, lim + 1), np.arange(-lim, lim + 1))
    X, Y = X.ravel(), Y.ravel()
    N = X * X - X * Y + Y * Y
    ok = (N > 0) & (N <= top) & (np.gcd(N, n) == 1)
    ok &= (X % 3 == 1) & (Y % 3 == 0) if kind == "F" else (X % 2 == 1) & (Y % 2 == 0) & ((X + Y) % 3 == 1)
    X, Y, N = X[ok], Y[ok], N[ok]
    u = np.array([(x + y * w1) * pow(int(x + y * w1 * w1), -1, n) % n for x, y in zip(X, Y)])
    jc = np.array([HC.JCLS[(x % 3, y % 3)] for x, y in zip(X, Y)]) if kind == "E" else np.zeros(len(X), int)
    return N, X - Y / 2 + 1j * Y * S3 / 2, u, jc


def coeffs(lat, ch, e, top):
    N, beta, u, jc = (v[lat[0] <= top] for v in lat)
    a = np.zeros(top + 1)
    np.add.at(a, N, (beta * ch[u] * OM ** (e * jc)).real)
    return a


def lval(pari, a, level):
    """L(1) with the root number ±1 that passes the functional equation, and the worse value of the other"""
    vec = pari("[" + ",".join(f"{v:.17g}" for v in a[1:]) + "]")
    res = {}
    for rt in (1, -1):
        ld = pari.lfuncreate([vec, 0, [0, 1], 2, level, rt])
        res[rt] = (float(pari.lfuncheckfeq(ld)), ld)
    best = min(res, key=lambda rt: res[rt][0])
    return float(pari.real(pari.lfun(res[best][1], 1))), res[best][0], best, res[-best][0]


def g_a(m, n1, x, a):
    """G_a(𝔟) = Σ ζ_β^a/β̄ over β ∈ mZ + n′(x + ω)Z prime to 3, by Hecke's expansion"""
    v1, v2 = R.reduced(m, n1, x)
    t = np.zeros((3, 3), complex)
    for j in range(3):
        for k in range(3):
            re, im = j * v1[0] + k * v2[0], j * v1[1] + k * v2[1]
            if (re % 3, im % 3) in FM.ZETA:
                t[j, k] = FM.ZETA[re % 3, im % 3] ** a
    return hecke(t.conjugate(), 3, R.cx(v2) / R.cx(v1)).conjugate() / R.cx(v1).conjugate()


def kind(v):
    return min(range(3), key=lambda j: abs(v - OM ** j))


def against_pari(ps):
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(30)
    n, bp, w1 = point(ps)
    w = w1 * w1 % n                                          # w ≡ ω mod q = π̄₁, and u = β̄/β mod q is β/β̄ mod π₁
    th, va = thetas(n, bp)
    us = [u for u in range(1, n) if math.gcd(u, n) == 1]
    Fl = {}
    for u in us:
        m, n1, x, _, _ = R.line(ps, n, w, u)
        Fl[u] = sum(g_a(m, n1, x, a) for a in (1, 3, 5)) / 6
    top9, top27 = int(20 * 3 * n), int(20 * math.sqrt(27) * n)
    latF = {9: lattice(n, w1, top9, "F"), 27: lattice(n, w1, top27, "F")}
    topE = int(20 * 6 * n)
    latE = lattice(n, w1, topE, "E")
    E19 = {u: R.eis(*R.line(ps, n, w, u)[:3], 1) for u in us}
    odd6 = np.array([math.gcd(k, 6 * n) == 1 for k in range(top27 + 1)])
    c = dict(n=0, kinds=[0, 0, 0], feq=-99, root=0, other=0, hecke=0, ok=0, k0=0, ctl=0, cplx=0, odd=[0, 0],
             odd_ok=[0, 0], odd_ctl=[0, 0], odd_cn=[0, 0], vz=0, vz_n=0, zero=0, zero_n=0, e19=0, e19_n=0,
             fam=0, fam_ctl=0, e19z=0, e19z_n=0)
    for ch in R.characters(ps):
        kd, par = kind(ch[w1]), 1 if ch[n - 1].real > 0 else -1
        want = 1 if kd == 0 else -1 if kd == 2 else -par
        level = (9 if kd == 1 else 27) * n * n
        top = top9 if kd == 1 else top27
        a = coeffs(latF[9 if kd == 1 else 27], ch, 0, top)
        lv, feq, root, other = lval(pari, a, level)
        c["n"] += 1
        c["kinds"][kd] += 1
        c["feq"] = max(c["feq"], feq)
        c["root"] += root == want
        c["other"] += other < -10
        c["hecke"] += R.close(sum(ch[u] * v for u, v in Fl.items()), lv)
        if kd == 0:
            c["k0"] += 1
            val = CR * abs(np.sum(ch * th)) ** 2 / n
            c["ok"] += R.close(lv, val)
            bar = CR * abs(np.sum(ch.conjugate() * th)) ** 2 / n
            if not R.close(bar, val):
                c["cplx"] += 1
                c["ctl"] += R.close(lv, bar)
        if par < 0 and kd < 2:
            val = CO[kd] * abs(np.sum(ch * va)) ** 2 / n
            bar = CO[kd] * abs(np.sum(ch.conjugate() * va)) ** 2 / n
            c["odd"][kd] += 1
            c["odd_ok"][kd] += R.close(lv, val)
            if not R.close(bar, val):
                c["odd_cn"][kd] += 1
                c["odd_ctl"][kd] += R.close(lv, bar)
        if kd == 2:
            c["vz_n"] += 1
            c["vz"] += abs(np.sum(ch * va)) < 1e-9 * np.abs(va).max()
        if kd == 2 or (kd == 1 and par > 0):
            c["zero_n"] += 1
            c["zero"] += abs(lv) < 1e-10
        for e in range(3):                                    # E⁽ᵉ⁾: y² = x³ + 4^e, weighted by ω^(e·j(β))
            hit = np.abs((coeffs(latE, ch, e, top) - a)[odd6[:top + 1]]).max() < 1e-9
            c["fam" if e == (2 + kd) % 3 else "fam_ctl"] += hit
        if kd == 1:
            le = sum(ch[u] * v for u, v in E19.items()).real
            if par < 0:
                c["e19_n"] += 1
                c["e19"] += R.close(le, 3 ** 0.25 * math.pi * abs(np.sum(ch * va)) ** 2 / (2 * n))
            else:
                c["e19z_n"] += 1
                c["e19z"] += abs(le) < 1e-9
    return n, c


def cubic(ps):
    """the cubic φ nontrivial at each prime against x³ + y³ = D, D = ∏ p^e, e = 1, 2"""
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    n, _, w1 = point(ps)
    lat = lattice(n, w1, 400, "F")
    Ds = [math.prod(p ** (e + 1) for p, e in zip(ps, es)) for es in np.ndindex(*([2] * len(ps)))]
    curves = {D: pari.ellinit(pari.ellfromeqn(f"x^3+y^3-{D}")) for D in Ds}
    ans = {D: [int(v) for v in pari.ellan(e, 400)] for D, e in curves.items()}
    c = dict(n=0, an=0)
    for ch in R.characters(ps):
        if np.abs(ch[np.gcd(np.arange(n), n) == 1] ** 3 - 1).max() > 1e-9:
            continue
        a = np.rint(coeffs(lat, ch, 0, 400)[1:]).astype(int)
        hit = [D for D in Ds if all(a[k - 1] == ans[D][k - 1] for k in range(1, 401) if math.gcd(k, 3 * n) == 1)]
        c["n"] += 1
        c["an"] += len(hit) == 1
    return n, c


def theta3(z9):
    if z9.imag / 9 > 50:
        return 1.0
    return FM.theta3(z9)


def poisson(n, bp, m, n1, u, odd, with_n1=True):
    """the Poisson sums of X_u or Y_u, times m/n"""
    tau = complex(-bp / 2, S3 / 2)
    h = next(h for h in range(1, 2 * m + 1, 2) if (h * (u - 1) - (u + 1)) % m == 0) if m > 1 else 1
    k = n1 if with_n1 else 1
    s = 3 if odd else 1
    D, T = np.meshgrid(np.arange(-6 * m - 8, 6 * m + 9), np.arange(-6 * m // n - 8, 6 * m // n + 9))
    T = T + np.rint(-s * D * bp / (2 * n)).astype(np.int64)
    g = np.abs(s * D * tau - n * T) ** 2 / (s * S3 * m * m)
    ok = g < 60
    D, T, g = D[ok], T[ok], g[ok]
    ph = np.exp(1j * np.pi * (h * k * T * D % (2 * m)) / m)
    if odd:
        return 3 ** -0.75 * np.sum(ph * (-1.0) ** (D + T) * np.exp(-np.pi * g))
    return 3 ** -0.25 * np.sum(ph * np.exp(-1j * np.pi * T / 3) * (-1.0) ** D * np.exp(-np.pi * g))


def z9(n1, m, x, shift=5):
    x9 = next(y for y in range(x % m, x % m + 9 * m, m) if y % 9 == shift) if m > 1 else shift
    return n1 * complex(x9 - 0.5, S3 / 2) / m


def per_line(ps):
    n, bp, w1 = point(ps)
    w = w1 * w1 % n
    th, va = thetas(n, bp)
    idx = np.arange(n)
    us = [u for u in range(1, n) if math.gcd(u, n) == 1]
    ln = {u: R.line(ps, n, w, u) for u in us}
    G = {u: {a: g_a(m, n1, x, a) for a in (1, 3, 5)} for u, (m, n1, x, _, _) in ln.items()}
    keys = ("x", "y", "bx", "bg", "ty", "th", "g1", "px", "py")
    c = dict(n=0, mixed=0, pn=0, **{k + s: 0 for k in keys for s in ("", "_ctl", "_cn")})

    def count(key, lhs, good, bad=None):
        c[key] += R.close(lhs, good)
        if bad is not None and not R.close(good, bad):
            c[key + "_cn"] += 1
            c[key + "_ctl"] += R.close(lhs, bad)

    for u, (m, n1, x, z, _) in ln.items():
        c["n"] += 1
        c["mixed"] += 1 < m < n
        X = np.sum(th[u * idx % n] * th.conjugate())
        Xm = np.sum(th[(n - u) * idx % n] * th.conjugate())
        Y = np.sum(va[u * idx % n] * va.conjugate())
        Ym = np.sum(va[(n - u) * idx % n] * va.conjugate())
        H = G[u][3] + 2 * G[u][5] - G[n - u][3] - 2 * G[n - u][5]
        bz, bc = np.conjugate(FM.borwein(z)), np.conjugate(FM.borwein(z + 1))
        t9, tc = np.conjugate(theta3(z9(n1, m, x))), np.conjugate(theta3(z9(n1, m, x, 2)))
        count("x", X, 3 ** 1.25 * n / (4 * math.pi) * G[u][5], Xm)
        count("y", Y, n / (4 * math.pi * 3 ** 0.25) * H, Ym)
        c["g1"] += abs(G[u][1]) < 1e-9
        count("bx", m / n * X, 3 ** -0.25 * bz, 3 ** -0.25 * bc)
        count("bg", m * G[u][5], 4 * math.pi / (3 * S3) * bz)
        count("ty", m / n * Y, 3 ** -0.75 * t9, 3 ** -0.75 * tc)
        count("th", m * H, 4 * math.pi / S3 * t9)
        if 1 < u and m <= POISSON_TOP:
            c["pn"] += 1
            count("px", m / n * X, poisson(n, bp, m, n1, u, False), poisson(n, bp, m, n1, u, False, False))
            count("py", m / n * Y, poisson(n, bp, m, n1, u, True), poisson(n, bp, m, n1, u, True, False))
    return n, c


def fk(k, m):
    if k % 3:
        return FM.chi(k) * (3 * (m % 9 == 0) + 2 * (m % 3 == k % 3))
    return 3 * FM.chi(m // 3) * (m % 3 == 0 and m % 9 > 0)


def tables():
    """the ϑ table of (20)'s expansion at each class of m and n′ mod 9, with x₉ ≡ 5 mod 9, and x₉ ≡ 2 (control)"""
    c = dict(k=0, ctl=0, n=0)
    for mm in (1, 4, 7):
        for nn in (1, 4, 7):
            def tab(k, M, x9):
                return sum(FM.kappa(mm * j + k * nn * x9, k * nn).conjugate() * cmath.exp(2j * math.pi * M * j / 9)
                           for j in range(9))
            c["n"] += 1
            for x9, key in ((5, "k"), (2, "ctl")):
                c[key] += all(abs(tab(k, M, x9) - 3j * S3 * fk(k, M)) < 1e-9 for k in range(9) for M in range(9))
    return c


def report_pari(n, c):
    print(f"n = {n}: {c['n']} φ nontrivial at each prime, φ(w₁) = 1, ω, ω² at {c['kinds'][0]}, {c['kinds'][1]}, "
          f"{c['kinds'][2]}; worst functional equation 2^{c['feq']:.0f}; root number as at primes at {c['root']}, "
          f"the other passing (control) at {c['other']}; Hecke step at {c['hecke']}")
    print(f"n = {n}: first line at {c['ok']} of {c['k0']}, θ_φ̄ (control) at {c['ctl']} of {c['cplx']}; second line at "
          f"φ(w₁) = 1 at {c['odd_ok'][0]} of {c['odd'][0]} and at ω at {c['odd_ok'][1]} of {c['odd'][1]}, ϑ_φ̄ "
          f"(control) at {c['odd_ctl'][0]} of {c['odd_cn'][0]} and {c['odd_ctl'][1]} of {c['odd_cn'][1]}; ϑ_φ = 0 at "
          f"{c['vz']} of the {c['vz_n']} with φ(w₁) = ω²; L = 0 at {c['zero']} of {c['zero_n']}")
    print(f"n = {n}: the a_k prime to 6n of F ⊗ φ equal those of y² = x³ + 16, 1, 4 at φ(w₁) = 1, ω, ω² at "
          f"{c['fam']} of {c['n']}, the other two curves (control) at {c['fam_ctl']}; at φ(w) = ω², L(E ⊗ φ, 1) of "
          f"y² = x³ + 1 by Hecke's step is 3^(1/4)π|ϑ_φ|²/(2n) at {c['e19']} of the {c['e19_n']} odd φ and 0 at "
          f"{c['e19z']} of the {c['e19z_n']} even φ", flush=True)


def report_line(n, c):
    def f(k):
        return f"{c[k]}" + (f", control at {c[k + '_ctl']} of {c[k + '_cn']}" if c[k + "_cn"] else "")
    print(f"n = {n}: {c['n']} lines, {c['mixed']} with 1 < m < n. Poisson sums at the {c['pn']} lines u ≠ 1 with "
          f"m ≤ {POISSON_TOP}: X_u at {f('px')} (phase without n′), Y_u at {f('py')}")
    print(f"n = {n}: X_u = 3^(5/4)n/(4π)·G_5 at {f('x')} (−u); Y_u = n/(4π·3^(1/4))·[H(𝔟_u) − H(𝔟_−u)] at "
          f"{f('y')} (−u); G_1 = 0 at {c['g1']}")
    print(f"n = {n}: X_u = 3^(−1/4)(n/m)·conj B(z/3) at {f('bx')} (z + 1); m·G_5 = 4π/(3√3)·conj B(z/3) at "
          f"{f('bg')}; Y_u = 3^(−3/4)(n/m)·conj Θ₃(z₉/9) at {f('ty')} (x₉ ≡ 2 mod 9); m·[H(𝔟_u) − H(𝔟_−u)] = "
          f"4π/√3·conj Θ₃(z₉/9) at {f('th')}", flush=True)


def main():
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        jobs = [(report_pari, pool.apply_async(against_pari, (ps,))) for ps in PARI_PS]
        jobs += [(None, pool.apply_async(cubic, (ps,))) for ps in ([7, 13], [7, 19], [13, 19])]
        jobs += [(report_line, pool.apply_async(per_line, (ps,))) for ps in LINE_PS]
        for rep, job in jobs:
            n, c = job.get()
            if rep:
                rep(n, c)
            else:
                print(f"n = {n}: the {c['n']} cubic φ match exactly one x³ + y³ = D, D = ∏ p^e with e = 1, 2, in "
                      f"a_k prime to 3n, k ≤ 400, at {c['an']}", flush=True)
    t = tables()
    print(f"the ϑ table of the expansion, all 81 entries over k, M mod 9, at {t['k']} of the {t['n']} classes of "
          f"(m, n′) mod 9, with x₉ ≡ 2 mod 9 (control) at {t['ctl']}", flush=True)


if __name__ == "__main__":
    main()
