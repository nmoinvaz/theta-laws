"""Laws 143–144: congruences between weights at the ramified prime p = d.

Notation as in heegner41.py at d = 7 and heegner35.py at d = 11, 19, 43, 67, 163: 𝔫 = 𝔭₁⋯𝔭_k, u one of the 16 or
8 units, k₃ the parity, X_j(u) the value of weight 2j + 2 of (134) and heegner44.py, with conductor 𝔣 of norm
N𝔣 = 2^ex d^e, e = 1 where the character is ramified at 𝔭 = (√−d). In O/𝔭 = F_p, β̄ ≡ β, so (β/β̄)^j ≡ 1 for every j.
With c₄, c₆ those of E: y² = x³ − 27c₄x − 54c₆, of CM by O and Δ = −d³, let

    γ_d = c₄² / (2c₆)  mod p,

a p-unit, ±3, ±5, ±4, ±19, ±9, ±19 at d = 7, 11, 19, 43, 67, 163, and s a square root mod p of N𝔣N𝔫/d^e, which
is a square. At every unit, parity and j,

    (143)  e = 0:  X_j(u) ≡ ±j! (γ_d s)^j X₀(u)  mod p^(v_p(j!) + 1)

so the bare value X_j / (j! (N𝔣N𝔫)^(j/2)) is ≡ ±γ_d^j X₀ mod 𝔭, and p ∣ X_j for j ≥ p. Where e = 1,

    (144)  j even:  X_j(u) ≡ ±C(j, j/2) j! (γ_d s/2)^j d^(j/2) X₀(u)  mod p^(j/2 + v_p(j! C(j, j/2)) + 1)
           j odd:   v_p(X_j(u)) ≥ (j + 1)/2 + v_p(j!)

so the bare value is ≡ ±γ_d^j m_j X₀ mod 𝔭, with m_j = C(j, j/2)/2^j the mean of cos^j, 0 at odd j. Andreatta–Iovita
interpolate at ramified p only characters of conductor p^n with n large; Larson–Smith show that Taylor coefficients at
CM points vanish mod p^m at high degree for inert and ramified p.

The script computes X₀, X₁ by twist.py and X_j for j ≥ 2 by fixedpoint.py, at one prime below --max and at products
of two below --max2, with all choices of conjugates but the first, for j ≤ 4, and for j > 4 where N𝔫 < --maxhi.

Controls: (143) with γ_d = 1, with 2γ_d, and without j!; (144) without C(j, j/2), with γ_d for γ_d/2, and at odd j
one power of p more.

usage: uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner47.py [--max 800] [--max2 2000]
       [--maxhi 600] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import mpmath

import fixedpoint
import heegner23
import heegner33
import twist
from heegner import CURVES
from twist import legtab

FIELDS = (7, 11, 19, 43, 67, 163)
TOP = {7: 8, 11: 8, 19: 8, 43: 6, 67: 6, 163: 6}                          # highest j at each field
F = FAMS = U = MAXHI = None


def vp(n, p):
    if n == 0:
        return 99
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def gamma(d):
    _, c4, c6 = CURVES[d]
    assert c4 % d == 0 and c6 % d ** 2 == 0
    return (c4 // d) ** 2 * pow(2 * (c6 // d ** 2), -1, d) % d


def sqrt(x, p):
    s = pow(x % p, (p + 1) // 4, p)                                        # p ≡ 3 mod 4
    assert s * s % p == x % p
    return s


def init(d, P, maxhi):
    global F, FAMS, U, MAXHI
    MAXHI = maxhi
    F = twist.Field(d)
    U = heegner33.units16() if d == 7 else dict(heegner23.UNITS)
    FAMS = {(u, k3): F.family(x, P, k3) for u, x in U.items() for k3 in (False, True)}


def same(x, y, p):
    """x ≡ ±y mod p"""
    return (x - y) % p == 0 or (x + y) % p == 0


def job(w):
    ps, rs, gens = w
    d = p = F.d
    names = sorted(U)
    k3 = sum(q % 4 == 3 for q in ps) % 2 == 1
    fams = [FAMS[u, k3] for u in names]
    js = [j for j in range(TOP[d] + 1) if j <= 4 or math.prod(ps) < MAXHI]
    X, c = {}, Counter()
    for j in js:
        if j <= 1:
            xs = twist.values(F, list(ps), list(rs), fams, j=j)
        else:
            xs = [abs(x) for x, _ in fixedpoint.twist_values(F, list(ps), list(rs), fams, j, legtab)]
        for u, x in zip(names, xs):
            m = int(mpmath.nint(x))
            c["err", j] = max(c["err", j], float(abs(x - m)))
            c["big", j] = max(c["big", j], float(x))
            X[j, u] = m
    g = gamma(d)
    for u, (T, ex, e) in zip(names, fams):
        s = sqrt(2 ** ex * math.prod(ps), p)
        x0 = X[0, u]
        for j in js[1:]:
            x = X[j, u]
            f = math.factorial(j)
            key = d, e, j
            c[key, "n"] += 1
            if e == 0:
                m = vp(f, p)
                y = x // p ** m if x % p ** m == 0 else None
                c[key, "ok"] += y is not None and same(y, f // p ** m * (g * s) ** j * x0, p)
                c[key, "γ = 1"] += y is not None and same(y, f // p ** m * s ** j * x0, p)
                c[key, "2γ"] += y is not None and same(y, f // p ** m * (2 * g * s) ** j * x0, p)
                c[key, "no j!"] += same(x, (g * s) ** j * x0, p)
            elif j % 2 == 0:
                b = math.comb(j, j // 2)
                h = g * pow(2, -1, p) * s % p
                m = j // 2 + vp(f * b, p)
                y = x // p ** m if x % p ** m == 0 else None
                k = f * b // p ** vp(f * b, p)
                c[key, "ok"] += y is not None and same(y, k * h ** j * x0, p)
                c[key, "no C"] += y is not None and same(y, k // b * h ** j * x0, p) if vp(b, p) == 0 else 0
                c[key, "γ"] += y is not None and same(y, k * (g * s) ** j * x0, p)
            else:
                m = (j + 1) // 2 + vp(f, p)
                c[key, "ok"] += vp(x, p) >= m
                c[key, "one more"] += vp(x, p) >= m + 1
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=800)
    ap.add_argument("--max2", type=int, default=2000)
    ap.add_argument("--maxhi", type=int, default=600)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--fields", default=",".join(map(str, FIELDS)))
    args = ap.parse_args()
    top = max(args.max, args.max2 // 5, 3000) + 1
    for d in map(int, args.fields.split(",")):
        P = {p: v for p, v in twist.Field(d).primes(top).items() if p > 3}
        conj = heegner33.conj if d == 7 else heegner23.conj
        work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
        work += list(twist.products(P, 2, args.max2, conj))
        work.sort(key=lambda w: -math.prod(w[0]))
        c = Counter()
        with multiprocessing.Pool(args.jobs, initializer=init, initargs=(d, P, args.maxhi)) as pool:
            for r in pool.imap_unordered(job, work, chunksize=1):
                for key, v in r.items():
                    c[key] = max(c[key], v) if key[0] in ("err", "big") else c[key] + v
        g = gamma(d)
        errs = ", ".join(f"X_{j} within {c['err', j]:.1e} up to {c['big', j]:.1e}" for j in range(TOP[d] + 1)
                         if c['big', j])
        print(f"# d = {d}: {len(work)} 𝔫, γ_d = ±{min(g, d - g)}; {errs}")
        t = Counter()
        for j in range(1, TOP[d] + 1):
            k0, k1 = (d, 0, j), (d, 1, j)
            if c[k0, "n"]:
                print(f"(143) d = {d}, j = {j}: {c[k0, 'ok']} of {c[k0, 'n']}; controls, γ = 1 {c[k0, 'γ = 1']}, "
                      f"2γ {c[k0, '2γ']}, no j! {c[k0, 'no j!']}")
            if c[k1, "n"] and j % 2 == 0:
                print(f"(144) d = {d}, j = {j}: {c[k1, 'ok']} of {c[k1, 'n']}; controls, no C(j, j/2) "
                      f"{c[k1, 'no C']}, γ for γ/2 {c[k1, 'γ']}")
            elif c[k1, "n"]:
                print(f"(144) d = {d}, j = {j}, odd: {c[k1, 'ok']} of {c[k1, 'n']}; control, one more "
                      f"{c[k1, 'one more']}")
            for name in ("n", "ok", "γ = 1", "2γ", "no j!"):
                t[0, name] += c[k0, name]
            for name in ("n", "ok", "no C", "γ"):
                t[1, j % 2, name] += c[k1, name]
            for name in ("one more",):
                t[1, 1, name] += c[k1, name]
        print(f"# (143) d = {d}: {t[0, 'ok']} of {t[0, 'n']}; controls, γ = 1 {t[0, 'γ = 1']}, 2γ {t[0, '2γ']}, "
              f"no j! {t[0, 'no j!']}")
        print(f"# (144) d = {d}: even j {t[1, 0, 'ok']} of {t[1, 0, 'n']}; controls, no C(j, j/2) {t[1, 0, 'no C']}, "
              f"γ for γ/2 {t[1, 0, 'γ']}; odd j {t[1, 1, 'ok']} of {t[1, 1, 'n']}, control, one more "
              f"{t[1, 1, 'one more']}")


if __name__ == "__main__":
    main()
