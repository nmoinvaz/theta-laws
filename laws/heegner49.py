"""Laws 146 to 151: the higher weights at p = d where the character is ramified at 𝔭 and where it is not, the
Kummer congruences of every order at split p, and the floor and the first digit above it at inert p.

Notation as in heegner47.py: X_j(u) the value of weight 2j + 2 at 𝔫, u and k₃, N𝔣 = 2^ex d^e, γ_d = c₄²/(2c₆)
mod p, s a square root mod p of N𝔣N𝔫/d^e. At p = d where e = 1, at odd j,

    (146)  X_j(u) ≡ ±j C(j − 1, (j − 1)/2) j! (γ_d s/2)^(j−1) d^((j−1)/2) X₁(u)  mod p^(m_j + 1),
           m_j = (j + 1)/2 + v_p(j j! C(j − 1, (j − 1)/2)),

with p ∣ X₁ by (144). In the bare values Λ_j = X_j/(j! (N𝔣N𝔫)^(j/2)) this is Λ_j ≡ ±γ_d^(j−1) j m_(j−1) Λ₁ mod 𝔭
one level up, with m_i = C(i, i/2)/2^i the mean of cos^i, as (144) is Λ_j ≡ ±γ_d^j m_j Λ₀ at even j.

At p = d where e = 0 and p ∤ X₀, let S be the square root of N𝔣N𝔫 in Z_p that is ≡ s, E_j = X_j / (j! (gS)^j)
for a g ≡ γ_d mod p, a unit by (143), and ε_j = ±1 with ε_j E_j ≡ E₀ mod p. With (ΔE)_j = E_(j+1) − E_j, at every
n and every start j,

    (149)  v_p(Δⁿ εE) ≥ ⌈n/2⌉ − ⌊(n + 1)/(p + 1)⌋,

whatever g. So εE extends from j ≥ 0 to a continuous function on Z_p by its Mahler series, and where n < p mod p^k
it is a polynomial of degree at most 2(k − 1) in j. The bound is attained at most n. There is one G_d ∈ Z_p, the
same for every 𝔫 and unit, such that with g = G_d

    (147)  εE(−1 − j) = εE(j),

the map (β/β̄)^j ↦ (β/β̄)^(−1−j) that complex conjugation induces on φ_u^(0) (β/β̄)^j. Each digit of G_d is the only
one that works at any row. Mod p² it gives εE_j ≡ E₀ + j(j + 1)/2 · (ε₁E₁ − E₀).

At p = 𝔮𝔮̄ split, prime to 𝔫, with 𝔮 = (π), read π, π̄ in K_𝔮 = Q_p, where π has valuation 1. With φ_u(𝔮) = v π,
v = ±1, and t = π + π̄, let

    E_j = ∏_𝔮 (1 − v π^j / π̄^(j+1)),

the 𝔮-Euler factors of L(φ_u^(j), s) at s = j + 1, ω(t²) the Teichmüller lift of t² mod p, and
Z_m = ε_m ω(t²)^(−m) E_j X_j for j = j₀ + (p − 1)m, with ε_m = ±1 and ε_m Z_m ≡ Z₀ mod p. Where p ∤ E_(j₀) X_(j₀),
at every n,

    (148)  Δⁿ Z ≡ 0  mod pⁿ,  (Δ Z)_m = Z_(m+1) − Z_m.

At n = 1 and j ≥ 1 it is X_(j+p−1) ≡ ±t² X_j mod p: as Ω_p^(p−1) is the Hasse invariant, t² ≡ Ω_p^(2(p−1)). It is
(138) at j = 0, and at n = 2 and p = 3 it gives (142). These are the congruences of the moments of a measure, the
shape of Katz's p-adic L-function.

At p inert, for every 𝔫 and unit,

    (150)  v_p(X_j(u)) ≥ v_p(j!) − ⌊j/(p + 1)⌋,

and the least v_p(X_j(u)) over 𝔫 and u is the same at every field. It is

    v_p(j!) + min over 0 ≤ k ≤ ⌊j/(p + 1)⌋ of (v_p(C(j, k)) − k)

at every j checked but j = 31 at p = 3, where it is one more. It is the floor of (145) up to j = 11 at p = 3 and
j = 14 at p = 5, and that floor fails above. Where that least is at k = ⌊j/(p + 1)⌋ = m only, with
j = j₀ + (p + 1)m, 0 ≤ j₀ ≤ p, and v_p(X_j₀) = v_p(j₀!),

    (151)  X_j(u) ≡ ±B_p^(2m) (N𝔣N𝔫)^((p+1)m/2) j! C(j, m) p^(−m) X_j₀(u) / j₀!  mod p^(L + 1),

L = v_p(j! C(j, m)) − m, with B_p = E_(p+1)(c₄/36, c₆/216) mod p: the Eisenstein series E_(p+1), written in E₄
and E₆, at the CM point in the periods where E₄ = c₄/36 and E₆ = c₆/216, at which E_(p−1), the Hasse invariant,
vanishes. B_p² ≡ ±1 at p = 3 and 5, ±3 at (d, p) = (7, 13), (7, 19), (11, 13), (163, 7), ±4 at (7, 17), ±2 at
(11, 7), (67, 11), (163, 11), and ±1 at (19, 13), (43, 7), (67, 7), (163, 13). At m = 1 and j₀ ≤ p − 2 it is the
shift of (145) with the factor −B_p² (j₀ + 1)², which is ±1 at p = 3 and 5. At p = 3 every unit is ±1, and (151) is
v_3(X_j) = L + v_3(X_j₀). It fails with (150) at j = 31, p = 3.

The script computes X₀, X₁ by twist.py and X_j for j ≥ 2 by fixedpoint.py, at 640 bits for j ≤ 15 and 1100 above,
at one prime below --max and at products of two below --max2, with all choices of conjugates but the first, for
j ≤ 6, and up to TOP where N𝔫 < --maxhi.

Controls: (146) without the factor j, with X₀ for X₁/p, and with C(j, (j − 1)/2) for j C(j − 1, (j − 1)/2); (147)
the best G_d for j ↦ −j and j ↦ −2 − j, and mod p² linear in j and with j² for j(j + 1); (149) the bound plus one;
(148) mod p^(n+1), without E_j, and without ω(t²); (150) the bound plus one, and the floor of (145); (151)
without (N𝔣N𝔫)^((p+1)m/2), with B_p² for B_p^(2m), without j! C(j, m)/j₀!, with B_p for B_p², and with
E_(p+1)(c₄, c₆) for B_p. The test of (147) at j < 0 uses the Mahler series to n = J, the top j of the row, so it
holds mod p^k for k ≤ ⌈(J + 1)/2⌉ − ⌊(J + 2)/(p + 1)⌋ by (149).

usage: uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner49.py [--max 200] [--max2 600]
       [--maxhi 600] [--top J] [--jobs 4] [--fields 7,11,...] [--dump PREFIX] [--load PREFIX]
"""

import argparse
import math
import multiprocessing
import pickle
from collections import Counter
from fractions import Fraction

import mpmath

import fixedpoint
import heegner23
import heegner33
import twist
from heegner import CURVES
from heegner47 import gamma, same, sqrt, vp
from twist import leg, legtab

FIELDS = (7, 11, 19, 43, 67, 163)
TOP = {7: 15, 11: 15, 19: 15, 43: 13, 67: 13, 163: 13}                     # highest j where N𝔫 < --maxhi
K = 10                                                                     # p-adic digits, at least, for (149)
F = FAMS = U = MAXHI = DPS = None


def init(d, P, maxhi, top):
    global F, FAMS, U, MAXHI, DPS
    MAXHI = maxhi
    TOP[d] = top or TOP[d]
    fixedpoint.S, DPS = (640, 120) if TOP[d] <= 15 else (1100, 220)
    F = twist.Field(d)
    U = heegner33.units16() if d == 7 else dict(heegner23.UNITS)
    FAMS = {(u, k3): F.family(x, P, k3) for u, x in U.items() for k3 in (False, True)}


def hensel(x, s, p, k):
    """the square root of x mod p^k that is ≡ s mod p"""
    M = p ** k
    r = s
    for _ in range(k):
        r = (r - (r * r - x) * pow(2 * r, -1, M)) % M
    assert (r * r - x) % M == 0
    return r


def digits(X, p, g, S, k):
    """ε_j E_j mod p^k at j = 0, 1, ..."""
    M = p ** k
    out = []
    for j in range(len(X)):
        f = math.factorial(j)
        v = vp(f, p)
        y = (X[j] // p ** v) * pow(f // p ** v * pow(g * S, j, M), -1, M) % M
        out.append(y if (y - X[0]) % p == 0 else -y % M)
    return out


def bound(n, p):
    return -(-n // 2) - (n + 1) // (p + 1)


def mahler(E, M):
    D, w = [], E
    while w:
        D.append(w[0])
        w = [(w[i + 1] - w[i]) % M for i in range(len(w) - 1)]
    return D


def at(D, m, M):
    """the Mahler series at an integer m, also m < 0"""
    return sum(a * ((-1) ** n * math.comb(n - m - 1, n) if m < 0 else math.comb(m, n)) for n, a in enumerate(D)) % M


def reflects(N, s, X, p, g, k, c):
    """E(c − j) ≡ E(j) mod p^k at j = 0..J"""
    M = p ** k
    E = digits(X, p, g, hensel(N, s, p, k), k)
    D = mahler(E, M)
    return all(at(D, c - j, M) == E[j] for j in range(len(E)))


def search(rows, d, c):
    """G_d mod p^k digit by digit, each digit the one that works at the most rows"""
    p = d
    G, out = gamma(d), []
    for k in range(2, max([K] + [bound(len(r[2]), p) for r in rows]) + 1):
        use = [r for r in rows if bound(len(r[2]), p) >= k]
        if not use:
            break
        hits = sorted(((sum(reflects(N, s, X, p, G + p ** (k - 1) * t, k, c) for N, s, X in use), t)
                       for t in range(p)), reverse=True)
        G += p ** (k - 1) * hits[0][1]
        out.append((k, G, hits[0][0], hits[1][0], len(use)))
    return out


def gens(d, p):
    """for each 𝔮 ∣ p a generator A + Bω and the root r of x² − x + (d + 1)/4 mod p with A + B r ≡ 0"""
    c = (d + 1) // 4
    by = {}
    for B in range(1, 2 * math.isqrt(p) + 2):
        for A in range(-2 * math.isqrt(p) - 2, 2 * math.isqrt(p) + 3):
            if A * A + A * B + c * B * B == p:
                for r in range(p):
                    if (r * r - r + c) % p == 0 and (A + B * r) % p == 0:
                        by.setdefault(r, (A, B))
    assert len(by) == 2, (d, p, by)
    return [(by[r], r) for r in sorted(by)]


def euler(T, e, ps, rs, p, j, k):
    """E_j mod p^k"""
    d = F.d
    c = (d + 1) // 4
    M, MM = p ** k, p ** (k + j + 2)
    out = 1
    for (A, B), r in gens(d, p):
        for _ in range(k + j + 2):
            r = (r - (r * r - r + c) * pow(2 * r - 1, -1, MM)) % MM            # Hensel
        v = int(T[A % 8, B % 8]) * (int(F.legd[(A + B * (d + 1) // 2) % d]) if e else 1)
        for q, rq in zip(ps, rs):
            v *= leg(A + B * rq, q)
        pi, pib = (A + B * r) % MM, (A + B * (1 - r)) % MM
        out = out * (1 - v * pow(pi, j, MM) * pow(pib, -(j + 1), MM)) % M
    return out


def job(w):
    ps, rs, gens_ = w
    d = F.d
    names = sorted(U)
    k3 = sum(q % 4 == 3 for q in ps) % 2 == 1
    fams = [FAMS[u, k3] for u in names]
    js = [j for j in range(TOP[d] + 1) if j <= 6 or math.prod(ps) < MAXHI]
    X, c = {}, Counter()
    for j in js:
        if j <= 1:
            xs = twist.values(F, list(ps), list(rs), fams, j=j)
        else:
            xs = [abs(x) for x, _ in fixedpoint.twist_values(F, list(ps), list(rs), fams, j, legtab, DPS)]
        for u, x in zip(names, xs):
            m = int(mpmath.nint(x))
            c["err", j] = max(c["err", j], float(abs(x - m)))
            c["big", j] = max(c["big", j], float(x))
            X[j, u] = m
    return c, [(ps, rs, u, k3, [X[j, u] for j in js]) for u in names]


def ramified(d, rows):
    p = d
    g = gamma(d)
    c, good = Counter(), []
    for ps, rs, u, k3, X in rows:
        T, ex, e = FAMS[u, k3]
        N = 2 ** ex * math.prod(ps)
        s = sqrt(N, p)
        if e == 0:
            if X[0] % p:
                good.append((N, s, X))
            continue
        h = g * pow(2, -1, p) * s % p
        y1 = X[1] // p
        for j in range(3, len(X), 2):
            k = j * math.factorial(j) * math.comb(j - 1, (j - 1) // 2)
            m = (j + 1) // 2 + vp(k, p)
            y = X[j] // p ** m if X[j] % p ** m == 0 else None
            ku = k // p ** vp(k, p)
            c[j, "n"] += 1
            c[j, "ok"] += y is not None and same(y, ku * h ** (j - 1) * y1, p)
            if j % p in (0, 1, p - 1):                                         # j ≡ 0, ±1: controls are the law
                continue
            c[j, "c n"] += 1
            c[j, "no j"] += y is not None and same(y, ku // j * h ** (j - 1) * y1, p)
            c[j, "X0"] += y is not None and same(y, ku * h ** (j - 1) * X[0], p)
            b = math.comb(j, (j - 1) // 2)                                     # (144)'s binomial
            c[j, "C"] += y is not None and vp(b, p) == vp(k, p) - vp(math.factorial(j), p) and \
                same(y, math.factorial(j) * b // p ** vp(k, p) * h ** (j - 1) * y1, p)
    t = Counter()
    for j in range(3, TOP[d] + 1, 2):
        if c[j, "n"]:
            print(f"(146) d = {d}, j = {j}: {c[j, 'ok']} of {c[j, 'n']}; controls, no j {c[j, 'no j']}, "
                  f"X₀ for X₁/p {c[j, 'X0']}, C(j, (j − 1)/2) {c[j, 'C']}, of {c[j, 'c n']}")
        for name in ("n", "ok", "no j", "X0", "C", "c n"):
            t[name] += c[j, name]
    print(f"# (146) d = {d}: {t['ok']} of {t['n']}; controls, no j {t['no j']}, X₀ for X₁/p {t['X0']}, "
          f"C(j, (j − 1)/2) {t['C']}, of {t['c n']}")
    b = Counter()
    for N, s, X in good:                                                       # (149)
        k = max(K, bound(len(X), p) + 2)
        w = digits(X, p, g, hensel(N, s, p, k), k)
        for n in range(1, len(X)):
            w = [w[i + 1] - w[i] for i in range(len(w) - 1)]
            m = bound(n, p)
            b[n, "n"] += 1
            b[n, "ok"] += all(x % p ** m == 0 for x in w)
            b[n, "+1"] += all(x % p ** (m + 1) == 0 for x in w)
    ns = sorted({n for n, _ in b})
    for n in ns:
        print(f"(149) d = {d}, n = {n}, bound {bound(n, p)}: {b[n, 'ok']} of {b[n, 'n']}; control, bound + 1 "
              f"{b[n, '+1']}")
    print(f"# (149) d = {d}: {sum(b[n, 'ok'] for n in ns)} of {sum(b[n, 'n'] for n in ns)}; control, bound + 1 "
          f"{sum(b[n, '+1'] for n in ns)}")
    fe = search(good, d, -1)                                                   # (147)
    for k, G, n, second, m in fe:
        print(f"(147) d = {d}, mod p^{k}: G_d ≡ {G}, at {n} of {m}; next best digit {second}")
    for cc in (0, -2):
        print(f"# (147) control, j ↦ {cc} − j: " + ", ".join(
            f"mod p^{k} {n} of {m}" for k, G, n, second, m in search(good, d, cc)))
    q = Counter()
    for N, s, X in good:
        E = digits(X, p, fe[0][1], hensel(N, s, p, 2), 2)
        for j in range(2, len(X)):
            q["n"] += 1
            q["ok"] += (E[j] - E[0] - j * (j + 1) // 2 * (E[1] - E[0])) % (p * p) == 0
            if j % p not in (0, 1):                                            # j ≡ 0, 1: controls are the law
                q["c n"] += 1
                q["linear"] += (E[j] - E[0] - j * (E[1] - E[0])) % (p * p) == 0
                q["j²"] += (E[j] - E[0] - j * j * (E[1] - E[0])) % (p * p) == 0
    print(f"# (147) d = {d}, mod p², E_j ≡ E₀ + j(j + 1)/2 (E₁ − E₀): {q['ok']} of {q['n']}; controls, linear "
          f"{q['linear']}, j² {q['j²']}, of {q['c n']}")


def aligned(V, p):
    """V with signs flipped to ≡ V₀ mod p, or None"""
    if V[0] % p == 0:
        return None
    V = [v if (v - V[0]) % p == 0 else -v for v in V]
    return None if any((v - V[0]) % p for v in V) else V


def split(d, p, rows):
    (A, B), _ = gens(d, p)[0]
    t2 = (2 * A + B) ** 2
    c = Counter()
    for ps, rs, u, k3, X in rows:
        if p in ps:
            continue
        T, ex, e = FAMS[u, k3]
        for j0 in range(p - 1):
            cl = list(range(j0, len(X), p - 1))
            if len(cl) < 2:
                continue
            k = len(cl) + 1
            M = p ** k
            w = pow(t2, p ** k, M)                                             # Teichmüller lift of t²
            E = [euler(T, e, ps, rs, p, j, k) for j in cl]
            Z = [x * X[j] * pow(w, -m, M) % M for m, (j, x) in enumerate(zip(cl, E))]
            if Z[0] % p == 0:
                continue
            Z = aligned(Z, p)
            c["n"] += 1
            if Z is None:
                c["align fails"] += 1
                continue
            ctl = {"no E": aligned([X[j] * pow(w, -m, M) % M for m, j in enumerate(cl)], p),
                   "no ω": aligned([x * X[j] % M for j, x in zip(cl, E)], p)}
            for n in range(1, len(cl)):
                Z = [Z[i + 1] - Z[i] for i in range(len(Z) - 1)]
                c[n, "n"] += 1
                c[n, "ok"] += all(x % p ** n == 0 for x in Z)
                c[n, "+1"] += all(x % p ** (n + 1) == 0 for x in Z)
                for name, V in ctl.items():
                    if V is not None:
                        V = ctl[name] = [V[i + 1] - V[i] for i in range(len(V) - 1)]
                        c[n, name] += all(x % p ** n == 0 for x in V)
    for n in sorted({key[0] for key in c if isinstance(key, tuple)}):
        print(f"(148) d = {d}, p = {p}, t² ≡ {t2 % p}, order {n}: {c[n, 'ok']} of {c[n, 'n']}; controls, mod "
              f"p^{n + 1} {c[n, '+1']}, without E_j {c[n, 'no E']}, without ω(t²) {c[n, 'no ω']}")
    if p == 3:                                                                 # E₂ is not in E₄, E₆; t² ≡ 1
        hasse = "E_(p−1) not checked at p = 3"
    else:
        h = eis_at(d, p, p - 1)                                                # the Hasse invariant at the CM point
        hasse = f"E_(p−1)(c₄/36, c₆/216) ≡ {h}, t² ≡ E_(p−1)² {'yes' if (t2 - h * h) % p == 0 else 'no'}"
    print(f"# (148) d = {d}, p = {p}: {c['n']} classes with p ∤ Z₀, Z_m ≢ ±Z₀ mod p at {c['align fails']}; {hasse}")


def eisenstein(k):
    """E_k as a sum of x E₄^a E₆^b over 4a + 6b = k, solved from the q-expansions"""
    mons = [(a, (k - 4 * a) // 6) for a in range(k // 4 + 1) if (k - 4 * a) % 6 == 0]
    Q = len(mons) + 2

    def series(w):
        B = [Fraction(1)]
        for n in range(1, w + 1):
            B.append(-sum(math.comb(n + 1, i) * B[i] for i in range(n)) / (n + 1))
        return [Fraction(1)] + [-2 * w / B[w] * sum(e ** (w - 1) for e in range(1, n + 1) if n % e == 0)
                                for n in range(1, Q)]

    def times(a, b):
        return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(Q)]

    cols = []
    for a, b in mons:
        s = [Fraction(1)] + [Fraction(0)] * (Q - 1)
        for f in [series(4)] * a + [series(6)] * b:
            s = times(s, f)
        cols.append(s)
    n, t = len(mons), series(k)
    R = [[cols[i][r] for i in range(n)] + [t[r]] for r in range(n)]
    for i in range(n):
        q = next(r for r in range(i, n) if R[r][i] != 0)
        R[i], R[q] = R[q], R[i]
        R[i] = [x / R[i][i] for x in R[i]]
        R = [r if r is R[i] else [x - r[i] * y for x, y in zip(r, R[i])] for r in R]
    x = [R[i][n] for i in range(n)]
    assert all(sum(x[i] * cols[i][r] for i in range(n)) == t[r] for r in range(Q))
    return list(zip(mons, x))


def eis_at(d, p, k):
    """E_k(c₄/36, c₆/216) mod p: E_k at the CM point, in the periods for which E₄ = c₄/36 and E₆ = c₆/216"""
    _, c4, c6 = CURVES[d]
    v = sum(x * Fraction(c4, 36) ** a * Fraction(c6, 216) ** b for (a, b), x in eisenstein(k))
    return v.numerator * pow(v.denominator, -1, p) % p


def inert(d, p, rows):
    J = max(len(X) for *_, X in rows)
    least, hit, c = [99] * J, Counter(), Counter()
    for ps, rs, u, k3, X in rows:
        for j, x in enumerate(X):
            v = vp(x, p) if x else 99
            lo = vp(math.factorial(j), p) - j // (p + 1)
            c[j, "n"] += 1
            c[j, "ok"] += v >= lo
            c[j, "+1"] += v >= lo + 1
            if v < least[j]:
                least[j], hit[j] = v, 0
            hit[j] += v == least[j]
    A = [max(0, vp(math.factorial(j), p) - j % p) for j in range(J)]                # the floor of (145)
    B = [vp(math.factorial(j), p) + min(vp(math.comb(j, k), p) - k for k in range(j // (p + 1) + 1))
         for j in range(J)]
    for j in range(J):
        print(f"(150) d = {d}, p = {p}, j = {j}: bound {vp(math.factorial(j), p) - j // (p + 1)} at {c[j, 'ok']} "
              f"of {c[j, 'n']}, bound + 1 at {c[j, '+1']}; least {least[j]} at {hit[j]}; stated {B[j]}, (145) {A[j]}")
    print(f"# (150) d = {d}, p = {p}: bound at {sum(c[j, 'ok'] for j in range(J))} of "
          f"{sum(c[j, 'n'] for j in range(J))}; least as stated at {sum(least[j] == B[j] for j in range(J))} of {J} "
          f"weights, = (145) at {sum(least[j] == A[j] for j in range(J))}; least "
          + "".join(chr(48 + x) if x < 10 else chr(55 + x) for x in least))
    obs = []                                                                   # (151)

    def unit(n):
        return n // p ** vp(n, p) % p

    for ps, rs, u, k3, X in rows:
        T, ex, e = FAMS[u, k3]
        N = 2 ** ex * d ** e * math.prod(ps)
        for j in range(p + 1, len(X)):
            m, j0 = j // (p + 1), j % (p + 1)
            t = [vp(math.comb(j, k), p) - k for k in range(m + 1)]
            if t.index(min(t)) != m or t.count(min(t)) > 1 or vp(X[j0], p) != vp(math.factorial(j0), p):
                continue
            f = math.factorial(j) * math.comb(j, m) // math.factorial(j0)
            if vp(X[j] * p ** m, p) != vp(f * X[j0], p):
                obs.append((m, None, None, None))
                continue
            Nm = pow(N, (p + 1) * m // 2, p)
            r = unit(X[j]) * pow(unit(X[j0]), -1, p) % p                    # X_j / X_j₀, p-part removed
            x = r * pow(unit(f) * Nm, -1, p) % p
            obs.append((m, x, r * pow(unit(f), -1, p) % p, r * pow(Nm, -1, p) % p))
    if not obs:
        return
    if p == 3:                                                                 # every unit is ±1
        b = c = raw = 1
    else:
        assert eis_at(d, p, p - 1) == 0                                        # the Hasse invariant
        b = eis_at(d, p, p + 1)
        c = b * b % p
        v = sum(x * Fraction(CURVES[d][1]) ** a * Fraction(CURVES[d][2]) ** e for (a, e), x in eisenstein(p + 1))
        raw = v.numerator * pow(v.denominator, -1, p) % p                    # without the periods
    one = Counter(min(x, p - x) for m, x, _, _ in obs if m == 1 and x is not None)

    def hits(ys, w):
        return sum(y is not None and y in (w % p, -w % p) for y in ys)

    for m in sorted({o[0] for o in obs}):
        mo = [o for o in obs if o[0] == m]
        X, R, Y = [o[1] for o in mo], [o[2] for o in mo], [o[3] for o in mo]
        print(f"(151) d = {d}, p = {p}, B_p² ≡ ±{min(c, p - c)}, m = {m}: {hits(X, c ** m)} of {len(mo)}; controls, "
              f"without N^((p+1)m/2) {hits(R, c ** m)}, B_p² for B_p^(2m) {hits(X, c)}, without j! C(j, m)/j₀! "
              f"{hits(Y, c ** m)}, B_p for B_p² {hits(X, b ** m)}, E_(p+1)(c₄, c₆) for B_p {hits(X, raw ** (2 * m))}")
    print(f"# (151) d = {d}, p = {p}: B_p ≡ {b}, B_p² ≡ ±{min(c, p - c)}; most common at m = 1 from the data "
          f"±{one.most_common(1)[0][0] if one else None}")


def options():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=200)
    ap.add_argument("--max2", type=int, default=600)
    ap.add_argument("--maxhi", type=int, default=600)
    ap.add_argument("--top", type=int, default=0)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--fields", default=",".join(map(str, FIELDS)))
    ap.add_argument("--dump", default="", help="also pickle the values of each field to DUMP{d}.pkl")
    ap.add_argument("--load", default="", help="read the values from LOAD{d}.pkl instead of computing them")
    return ap


def values(d, args):
    """the 𝔫 and the rows (ps, rs, u, k₃, [X_0, X_1, ...]) at d, computed or loaded, with the error counters"""
    top = max(args.max, args.max2 // 5, 3000) + 1
    P = {q: v for q, v in twist.Field(d).primes(top).items() if q > 3}
    init(d, P, args.maxhi, args.top)
    conj = heegner33.conj if d == 7 else heegner23.conj
    work = [((q,), (r,), ((A, B),)) for q, (r, A, B) in P.items() if q < args.max]
    work += list(twist.products(P, 2, args.max2, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    c, rows = Counter(), []
    if args.load:
        with open(f"{args.load}{d}.pkl", "rb") as f:
            c, rows = pickle.load(f)
    else:
        with multiprocessing.Pool(args.jobs, initializer=init, initargs=(d, P, args.maxhi, args.top)) as pool:
            for r, rr in pool.imap_unordered(job, work, chunksize=1):
                rows += rr
                for key, v in r.items():
                    c[key] = max(c[key], v)
    if args.dump:
        with open(f"{args.dump}{d}.pkl", "wb") as f:
            pickle.dump((c, rows), f)
    errs = ", ".join(f"X_{j} within {c['err', j]:.1e} up to {c['big', j]:.1e}" for j in range(TOP[d] + 1)
                     if c['big', j])
    return work, rows, errs


def main():
    args = options().parse_args()
    for d in map(int, args.fields.split(",")):
        work, rows, errs = values(d, args)
        print(f"# d = {d}: {len({r[:2] for r in rows})} 𝔫, {len(rows)} values of each weight, "
              f"γ_d = ±{min(gamma(d), d - gamma(d))}; {errs}")
        ramified(d, rows)
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            if p == d or p > TOP[d]:
                continue
            if F.legd[p % d] == 1:                                             # (−d/p) = (p/d) as d ≡ 3 mod 4
                split(d, p, rows)
            else:
                inert(d, p, rows)


if __name__ == "__main__":
    main()
