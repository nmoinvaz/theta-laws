"""Laws 240 and 241: Hopkins's sum over Q(√−2).

K = Q(√−2), O = Z[√−2]. Let N = p_1 ⋯ p_n ≡ 3 mod 4 be a product of distinct primes split in K (p ≡ 1, 3 mod 8),
𝔭_i = (p_i, √−2 − r_i), 𝔑 = ∏ 𝔭_i and φ((β)) = (β/𝔑) β, a Hecke character of conductor 𝔑 as (−1/N) = −1. Let b be
even with b ≡ 2r_i mod p_i and b² ≡ −8 mod 4N, so that ω_b = −b/2 + √−2 lies in 𝔑, and τ = (−b + √−8)/(2N). Over the
classes Q of discriminant −N, with [1, 1, 1] counted 1/3 at N = 3,

    (240) L(φ, 1) = π/√N · conj(Σ_Q θ_Q(τ)),   |θ_Q(τ)| = √2 N^(1/4) |η(√−2)|²   at every class.

So W(N) = |Σ_Q θ_Q(τ)|/(√2 N^(1/4) |η(√−2)|²) is a sum of h(−N) signs, odd at a prime. The ratios are real, as in
proofs/theta-ratios.md. At N = p, with e_k = Σ′ λ^(−k) over 2Λ, Λ the period lattice of y² = x³ + 4x² + 2x,
k = (p + 1)/2, and √−2 ≡ r mod 𝔭,

    (241) W(p)² ≡ (√−2/𝔭) e_k² / √−2   (mod 𝔭),

the form of (53), the first line of (235) at n = 1. Normalized by the principal class the sum is ≡ h(−p) mod 4,
as in (217).

(241) was fit at p below 4,000. Controls: the Heegner point over 𝔑̄ (b ≡ −2r_i); the opposite sign in (241).

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_sqrt2.py [--max1 20000] [--max2 60000]
       [--max3 200000] [--cmax 12000] [--jobs 8]
"""

import argparse
import cmath
import math
import multiprocessing
from collections import Counter

import numpy as np

from hopkins_dn import products

FIT = 4000
C4, C6 = 160, -1792                                                     # y² = x³ + 4x² + 2x
Z = 1j * math.sqrt(2)


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def eta2():
    """|η(√−2)|²"""
    q = cmath.exp(2j * math.pi * Z)
    return abs(q ** (1 / 24) * np.prod([1 - q ** k for k in range(1, 60)])) ** 2


def lval(ps, rs):
    """L(φ, 1) from two cuts of the functional equation"""
    N = math.prod(ps)
    sq = math.sqrt(8 * N)
    M = int(12 * sq) + 10
    ls = [np.array([leg(x, p) for x in range(p)]) for p in ps]
    an = np.zeros(M + 1, dtype=complex)
    for b in range(int(math.sqrt(M / 2)) + 2):
        amax = int(math.sqrt(max(M - 2 * b * b, 0)))
        a = np.arange(-amax, amax + 1)
        if b == 0:
            a = a[a > 0]
        m = a * a + 2 * b * b
        keep = (m > 0) & (m <= M)
        a, m = a[keep], m[keep]
        val = (a + b * Z).astype(complex)
        for p, r, lp in zip(ps, rs, ls):
            val = val * lp[(a + b * r) % p]
        np.add.at(an, m, val)
    nn = np.arange(1, M + 1)
    an = an[1:]

    def half(x):
        return (np.sum(an / nn * np.exp(-2 * np.pi * nn * x / sq)),
                np.sum(np.conj(an) / nn * np.exp(-2 * np.pi * nn / (x * sq))))
    a1, c1 = half(1.0)
    a2, c2 = half(1.25)
    w = (a1 - a2) / (c2 - c1)
    return a1 + w * c1


def ek(p):
    """e_k(Λ) mod p, k = (p + 1)/2, from the expansion ℘ = z^(−2) + Σ c_m z^(2m−2), G_2m = c_m/(2m − 1)"""
    g2, g3 = C4 * pow(12, -1, p) % p, C6 * pow(216, -1, p) % p
    n = (p + 1) // 4
    c = {2: g2 * pow(20, -1, p) % p, 3: g3 * pow(28, -1, p) % p}
    for m in range(4, n + 1):
        c[m] = 3 * sum(c[j] * c[m - j] for j in range(2, m - 1)) * pow((2 * m + 1) * (m - 3), -1, p) % p
    return c[n] * pow(2 * n - 1, -1, p) % p


def job(args):
    ps, rs, cmax = args
    try:
        from hopkins_dp import theta
        from hopkins_signs import forms
        N = math.prod(ps)
        L = lval(ps, rs)
        unit = math.sqrt(2) * N ** 0.25 * eta2()
        fs = forms(-N)
        wt = {f: (1 / 3 if N == 3 else 1) for f in fs}
        o = Counter(cases=1, classes=len(fs))
        sums = {}
        for sg in (1, -1):
            b = next(x for x in range(0, 2 * N, 2) if (x * x + 8) % (4 * N) == 0
                     and all((x - sg * 2 * r) % p == 0 for p, r in zip(ps, rs)))
            tau = (-b + 1j * math.sqrt(8)) / (2 * N)
            th = {f: theta(f, tau, N) for f in fs}
            sums[sg] = (th, sum(wt[f] * t for f, t in th.items()))
        th, S = sums[1]
        o["(240)"] += abs(math.pi / math.sqrt(N) * S.conjugate() - L) < 1e-7 * max(1, abs(L))
        o["control 𝔑̄"] += abs(math.pi / math.sqrt(N) * sums[-1][1].conjugate() - L) < 1e-7 * max(1, abs(L))
        o["moduli"] += sum(abs(abs(t) / unit - 1) < 1e-7 for t in th.values())
        t0 = th[fs[0]]
        o["real"] += all(abs((t / t0).imag) < 1e-7 for t in th.values())
        Wf = abs(sum(th.values())) / unit
        W = round(Wf)
        o["W an integer"] += abs(Wf - W) < 1e-6
        o["W ≡ 0"] += W == 0
        if len(ps) == 1:
            o["W odd"] += W % 2
            sgn = round((sum(th.values()) / t0).real)
            o["≡ h mod 4"] += (sgn - len(fs)) % 4 == 0
            p, r = ps[0], rs[0]
            if 3 < p <= cmax:
                e = ek(p) * pow(2, -1, p) % p                                  # e_k(2Λ)² ≡ e_k(Λ)²/4 mod p
                X = W * W % p
                o["congruences"] += 1
                o["zero rule"] += (X == 0) == (e == 0)
                if X:
                    rhs = leg(r, p) * e * e * pow(r, -1, p) % p
                    ok = X == rhs
                    o["(241)"] += ok
                    o["(241) n"] += 1
                    if p > FIT:
                        o["held out n"] += 1
                        o["held out"] += ok
                    o["control sign"] += X == -rhs % p
        return len(ps), o
    except Exception as ex:
        raise RuntimeError(f"{ps} {ex!r}") from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max1", type=int, default=20000)
    ap.add_argument("--max2", type=int, default=60000)
    ap.add_argument("--max3", type=int, default=200000)
    ap.add_argument("--cmax", type=int, default=12000)
    ap.add_argument("--jobs", type=int, default=8)
    a = ap.parse_args()
    top = max(a.max1, a.max2 // 3, a.max3 // 15)
    primes = [p for p in range(3, top) if all(p % k for k in range(2, math.isqrt(p) + 1)) and p % 8 in (1, 3)]
    roots = {p: next(r for r in range(p) if (r * r + 2) % p == 0) for p in primes}
    tasks = [((p,), [roots[p]], a.cmax) for p in primes if p % 4 == 3 and p < a.max1]
    for n, mx in ((2, a.max2), (3, a.max3)):
        tasks += [(ps, [roots[x] for x in ps], a.cmax) for ps in products(primes, n, mx) if math.prod(ps) % 4 == 3]
    tasks.sort(key=lambda t: -math.prod(t[0]))
    with multiprocessing.Pool(a.jobs) as pool:
        res = pool.map(job, tasks, chunksize=2)
    tot = {}
    for key, o in res:
        tot.setdefault(key, Counter()).update(o)
    print(f"# K = Q(√−2), N ≡ 3 mod 4 with one prime below {a.max1:,}, two below {a.max2:,}, three below {a.max3:,}; "
          f"(241) at p ≤ {a.cmax:,}")
    for n in sorted(tot):
        o = tot[n]
        print(f"{n} prime{'s' if n > 1 else ''}: {o['cases']} cases, {o['classes']:,} classes; (240) at {o['(240)']}, "
              f"over 𝔑̄ (control) at {o['control 𝔑̄']}; |θ_Q| = √2 N^(1/4) |η(√−2)|² at {o['moduli']:,} classes; "
              f"ratios real at {o['real']}; W an integer at {o['W an integer']}, W = 0 at {o['W ≡ 0']}")
        if n == 1:
            print(f"  W odd at {o['W odd']}; the normalized sum ≡ h(−p) mod 4 at {o['≡ h mod 4']}; (241): "
                  f"{o['congruences']} primes, p | W exactly where p | e_k at {o['zero rule']}, (241) at {o['(241)']} "
                  f"of {o['(241) n']}, {o['held out']} of {o['held out n']} above {FIT:,}, beyond the fit; "
                  f"the opposite sign (control) at {o['control sign']}")


if __name__ == "__main__":
    main()
