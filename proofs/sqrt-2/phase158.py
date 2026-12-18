"""The steps of the proof of the phase of (158) at n ≡ 1 mod 8, at every n and every odd b.

Let λ = x + y√−2 (y even, x ≡ 1, 3 mod 8) divide b − √−2, ν = (b + √−2)/λ̄², τ = (b + √−2)/(2n²), m = (b² + 2)/n²
and χ = (·/n). With e = Im ν and f = −xy, the matrix M = (n²e, −eb − fm; 4n²f, n²e) maps τ to −τ̄. Then:

    (a) θ(Mz)/θ₀(Mz) = χ(2f) n^(−1/2) θ(z)/θ₀(n²z)        for all z, by Poisson summation, as in law (3)
    (b) n²e² + 4bef + 4mf² = 1, n²e + 2f(b + √−2) = λ̄², and χ(2f) = χ₈(x)
    (c) θ₀(τ) = (−1)^(y/2) λ θ₄(√−2), law (157) at b odd, and θ₀(n²τ) = θ₄(√−2)
    (d) θ(τ)/θ̄(τ) = (−1)^((n−1)/8) λ/√n

(a) at z = τ with (c) gives θ̄(τ)/θ(τ) = χ₈(x) (−1)^(y/2) λ̄/√n, and χ₈(x) (−1)^(y/2) = (−1)^((n−1)/8), which is (d).

Controls: 1 for χ(2f) in (a); λ² for λ̄² in (b); σ = 1 in (d).

usage: uv run -q --with numpy --with cypari2 --with mpmath python proofs/sqrt-2/phase158.py [--max 1000]
"""

import argparse
import math
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from common import jacobi  # noqa: E402
from phase import th  # noqa: E402
from sqrt2 import TH4, lam, moduli, roots  # noqa: E402

S2 = math.sqrt(2)


def close(a, b):
    return abs(a - b) < 1e-8 * max(1, abs(b))


def chi8(x):
    return 1 if x % 8 in (1, 7) else -1


def steps(top):
    ok = dict.fromkeys(["a", "a_ctl", "b", "b_ctl", "c", "d", "d_ctl", "zero"], 0)
    total = 0
    ns = set()
    for composite in (False, True):
        for n, _ in moduli(top, composite):
            if n % 8 != 1:
                continue
            ns.add(n)
            for b0 in roots(n):
                b = b0 if b0 % 2 else b0 + n * n
                x, y = lam(n, b0)
                l2 = (x * x - 2 * y * y, 2 * x * y)
                lb2 = (l2[0], -l2[1])
                nu = ((b * l2[0] - 2 * l2[1]) // (n * n), (b * l2[1] + l2[0]) // (n * n))
                e, f, m = nu[1], -x * y, (b * b + 2) // (n * n)
                A, B, C, D = n * n * e, -e * b - f * m, 4 * n * n * f, n * n * e
                total += 1
                alpha = (n * n * e + 2 * f * b, 2 * f)
                ok["b"] += (n * n * e * e + 4 * b * e * f + 4 * m * f * f == 1 and alpha == lb2
                            and jacobi(2 * f % n, n) == chi8(x) and m * n * n == b * b + 2)
                ok["b_ctl"] += alpha == l2
                # (a) at a generic z = p + iq, with exact real parts
                p, q = Fraction(100 * b + 37, 200 * n * n), Fraction(13, 20 * n * n)
                den = (C * p + D) ** 2 + (C * q) ** 2
                re, im = ((A * p + B) * (C * p + D) + A * C * q * q) / den, float(q * (A * D - B * C) / den)
                lhs = th(n, re, im) / th(1, re, im)
                rhs = th(n, p, float(q)) / th(1, n * n * p, float(n * n * q)) / math.sqrt(n)
                ok["a"] += close(lhs, jacobi(2 * f % n, n) * rhs)
                ok["a_ctl"] += close(lhs, rhs)
                # (c) and (d) at τ
                re_t, im_t = Fraction(b, 2 * n * n), S2 / (2 * n * n)
                L = complex(x, y * S2)
                t0 = th(1, re_t, im_t)
                ok["c"] += close(t0, (-1) ** (y // 2) * L * TH4) and close(th(1, n * n * re_t, n * n * im_t), TH4)
                t = th(n, re_t, im_t)
                if abs(t) < 1e-9:
                    ok["zero"] += 1
                    continue
                r = t / t.conjugate() * math.sqrt(n) / L
                ok["d"] += close(r, (-1) ** ((n - 1) // 8))
                ok["d_ctl"] += close(r, 1)
    return total, len(ns), ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1000)
    a = ap.parse_args()
    total, nn, ok = steps(a.max)
    print(f"The phase of (158) at n ≡ 1 mod 8: {nn} n below {a.max:,}, primes and composite, {total} (n, b) with b odd")
    print(f"  (a) Poisson identity at z = (b + 0.37 + 1.3i)/(2n²): {ok['a']} of {total}; "
          f"control, 1 for χ(2f): {ok['a_ctl']}")
    print(f"  (b) det, n²e + 2f(b + √−2) = λ̄², χ(2f) = χ₈(x): {ok['b']} of {total}; control, λ²: {ok['b_ctl']}")
    print(f"  (c) θ₀(τ) = (−1)^(y/2) λ θ₄(√−2) and θ₀(n²τ) = θ₄(√−2): {ok['c']} of {total}")
    print(f"  (d) θ/θ̄ = (−1)^((n−1)/8) λ/√n: {ok['d']} of {total - ok['zero']} with θ ≠ 0 ({ok['zero']} zeros); "
          f"control, σ = 1: {ok['d_ctl']}")
    assert ok["a"] == ok["b"] == ok["c"] == total and ok["d"] == total - ok["zero"]
    assert ok["a_ctl"] < total and ok["b_ctl"] < total and ok["d_ctl"] < total - ok["zero"]


if __name__ == "__main__":
    main()
