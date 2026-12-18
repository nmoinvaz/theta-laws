"""Check the steps of the proof of laws (166), (167) and (170) mod p at every n, in proofs/sqrt-2-congruences.md.

(a) The CM points: with w = (b + √−2)/n² at both parities of b, Z + Zw is a Z[√−2]-module (b² ≡ −2 mod n²) and
    contains λ^(−2), so it is λ^(−2) Z[√−2], having the same covolume, and E_k(w) = λ^(2k) E_k(√−2). Exactly, at
    every (n, b) with n < 400. Control: λ̄^(−2), which lies in Z + Zw only at n = 1.
(b) The thetas of (165): each is 2 Σ_(k ≥ 1) a(k) e(k² w/den) with den = 2 or 8 and a(k) = c χ(k) k^δ, χ(k) ∈ {0, ±1},
    so D^(h+1) f ≡ den^(−h) Df at δ = 0 and D^h f ≡ den^(−h) f at δ = 1 mod p, with den^(−h) ≡ 2^(−h).
(c) The consequence at inert p: m(J + p + 1) ≡ (J + 1) n m₁(p + 1) m(J) mod p at every J, the 26 (n, b) below 60,
    p = 5, …, 47, J + p + 1 ≤ 50. Control: the factor n dropped, where p ∤ m(J) and n ≢ 1 mod p.
(d) The consequence at split p ∤ n: m(j + p − 1) ≡ m₁(p) m(j) mod p for j ≥ 1, p = 3, 11, 17, 19, 41, 43. Control:
    −m₁(p), where p ∤ m(j). It also counts the split p | n, which the proof does not cover.
(e) The forms at p = 3, mod 9 as q-series in q^(1/8): A = θ₂⁴ + θ₃⁴ ≡ 1 mod 3, and for each of the three forms g of
    the SL₂(Z)-orbit of (θ₂⁴ + θ₃⁴)/4, (E₂ − g)/24 is 3-integral and (W₄ − A g)/24 ≡ (E₂ − g)/24 mod 3, with
    W₄ = 2A² − E₄. Control: E₄ for W₄.

usage: uv run --with numpy --with cypari2 --with mpmath python proofs/sqrt-2/twists166.py [--top 50] [--jobs 8]
"""

import argparse
import multiprocessing
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from sqrt2 import lam, lift, moduli, roots  # noqa: E402
from sqrt2_recursion import mseq  # noqa: E402
from sqrt2_weights import INERT, part2, shape  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from recursion168 import mul, series_mod  # noqa: E402

SPLIT = (3, 11, 17, 19, 41, 43)


def zmul(a, b):
    return (a[0] * b[0] - 2 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def part_a(top):
    ok = tot = ctl = 0
    for comp in (False, True):
        for n, _ in moduli(top, comp):
            for b0 in roots(n):
                x, y = lam(n, b0)
                for par, res in ((2, 1), (8, 0)):
                    b = lift(b0, n, par, res)
                    tot += 1
                    module = (b * b + 2) % (n * n) == 0
                    ok += module and inlattice(n, b, zmul((x, -y), (x, -y)))     # n² λ^(−2) = λ̄²
                    ctl += inlattice(n, b, zmul((x, y), (x, y)))
    return ok, tot, ctl


def inlattice(n, b, v):
    """v/n² ∈ Z + Zw, that is v = c (b + √−2) + d n² with c, d integers"""
    c = v[1]
    return (v[0] - c * b) % (n * n) == 0


def part_b(top):
    ok = tot = 0
    for comp in (False, True):
        for n, _ in moduli(top, comp):
            b0 = roots(n)[0]
            for j in (0, 1):
                _, den, a, kap, _ = shape(n, b0, j)
                chi = [a(k) / k ** j for k in range(1, 200)]
                c0 = abs(next(c for c in chi if c))           # a constant, 1/2 for T'/2
                tot += 1
                ok += den in (2, 8) and all(c / c0 in (0, 1, -1) for c in chi)
    return ok, tot


def part_e(M=800):
    """the p = 3 forms mod 9, in s = q^(1/8)"""
    p = 9
    th3, th4, _ = series_mod(p, M)
    T3 = mul(mul(th3, th3, p, M), mul(th3, th3, p, M), p, M)
    T4 = mul(mul(th4, th4, p, M), mul(th4, th4, p, M), p, M)
    T2 = [(a - b) % p for a, b in zip(T3, T4)]
    E2, E4 = [1] + [0] * (M - 1), [1] + [0] * (M - 1)
    for n in range(1, (M - 1) // 8 + 1):
        E2[8 * n] = -24 * sum(d for d in range(1, n + 1) if n % d == 0) % p
        E4[8 * n] = 240 * sum(d ** 3 for d in range(1, n + 1) if n % d == 0) % p
    A = [(a + b) % p for a, b in zip(T2, T3)]
    W4 = [(2 * a - b) % p for a, b in zip(mul(A, A, p, M), E4)]
    orbit = ([(a + b) % p for a, b in zip(T2, T3)], [(b - a) % p for a, b in zip(T2, T4)],
             [-(a + b) % p for a, b in zip(T3, T4)])      # 4g for the three forms g
    hasse = (A[0] - 1) % 3 == 0 and all(a % 3 == 0 for a in A[1:])
    ok = ctl = 0
    for G in orbit:
        AG = mul(A, G, p, M)
        integral = all((4 * e - g) % 3 == 0 for e, g in zip(E2, G))
        ok += integral and all((4 * w - ag - 4 * e + g) % 9 == 0 for w, ag, e, g in zip(W4, AG, E2, G))
        ctl += all((4 * w - ag - 4 * e + g) % 9 == 0 for w, ag, e, g in zip(E4, AG, E2, G))
    return hasse, ok, ctl, M


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--top", type=int, default=50)
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()

    ok, tot, ctl = part_a(400)
    print(f"(a) Z + Zw = λ^(−2) Z[√−2], both parities of b, n < 400: {ok} of {tot} (n, b); λ̄ for λ (control): {ctl}")
    ok, tot = part_b(400)
    print(f"(b) the thetas of (165) are Σ a(k) e(k² w/den), den ∈ {{2, 8}}, a(k) = c χ(k) k^δ: {ok} of {tot} "
          f"(n, parity)")

    small = [(n, fs) for comp in (False, True) for n, fs in moduli(60, comp)]
    tasks = [(n, fs, b0, args.top) for n, fs in small for b0 in roots(n)]
    with multiprocessing.Pool(args.jobs) as pool:
        res = pool.map(part2, tasks, chunksize=1)
    m1 = mseq(args.top + 2)
    ok = tot = ctl = ctltot = 0
    for (n, out), _ in zip(res, tasks):
        m = [mi for _, mi, _ in out]
        for p in INERT:
            for J in range(args.top - p):
                tot += 1
                ok += (m[J + p + 1] - (J + 1) * n * m1[p + 1] * m[J]) % p == 0
                if m[J] % p and n % p != 1:
                    ctltot += 1
                    ctl += (m[J + p + 1] - (J + 1) * m1[p + 1] * m[J]) % p == 0
    print(f"(c) m(J + p + 1) ≡ (J + 1) n m₁(p + 1) m(J), {len(tasks)} (n, b), p = {', '.join(map(str, INERT))}, "
          f"every J: {ok} of {tot}; n dropped, where p ∤ m(J) and n ≢ 1 (control): {ctl} of {ctltot}")
    ok = tot = ctl = ctltot = div = divtot = 0
    for (n, out), _ in zip(res, tasks):
        m = [mi for _, mi, _ in out]
        for p in SPLIT:
            for j in range(1, args.top - p + 2):
                hold = (m[j + p - 1] - m1[p] * m[j]) % p == 0
                if n % p:
                    tot += 1
                    ok += hold
                    if m[j] % p:
                        ctltot += 1
                        ctl += (m[j + p - 1] + m1[p] * m[j]) % p == 0
                else:
                    divtot += 1
                    div += hold
    print(f"(d) m(j + p − 1) ≡ m₁(p) m(j), p ∤ n, j ≥ 1, p = {', '.join(map(str, SPLIT))}: {ok} of {tot}; −m₁(p) "
          f"where p ∤ m(j) (control): {ctl} of {ctltot}; at p | n, outside the proof: {div} of {divtot}")
    hasse, ok, ctl, M = part_e()
    print(f"(e) p = 3, {M} coefficients in q^(1/8): A ≡ 1 mod 3 {hasse}; (E₂ − g)/24 3-integral and (W₄ − A g)/24 ≡ "
          f"(E₂ − g)/24 mod 3 at {ok} of 3 forms g; E₄ for W₄ (control): {ctl} of 3")


if __name__ == "__main__":
    main()
