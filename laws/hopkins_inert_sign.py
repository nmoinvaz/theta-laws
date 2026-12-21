"""Laws 223 and 224: the sign of Hopkins's sum at the inert d, from π_𝔭 mod 8.

K = Q(√−d) at d = 11, 19, 43, 67, 163, where 2 is inert, ω = z_d = (1 + √−d)/2, E of conductor d², p split in K,
𝔭 a prime over p, s ≡ √−d mod 𝔭, and π_𝔭 = u + vω the generator of 𝔭 of trace a_p. Let Q₀ be the principal class
and c(Λ_Q₀) as in (215). Where p ≠ x² + dy², v is odd and θ_Q₀ ≠ 0.

At p ≡ 3 mod 4, in the setting of (53): t odd with t² ≡ −d mod 4p, s = −t, τ = (−t + √−d)/(2p), the classes of
discriminant −p, k = (p + 1)/2, m = (p − 3)/4 and e_k of (53). Then U^ε = c(Λ_Q₀) Σ_Q θ_Q(τ)/θ_Q₀(τ) = ±U(p) and

    (223) U^ε ≡ −(−1)^((h−1)/2) (2/v) (2/p)^[u even] s^(−k/2) e_k   (mod 𝔭),    h = h(−p)

At p ≡ 1 mod 4, in the setting of (219): b ≡ s mod p, τ = (−b + √−d)/(2dp), the classes of discriminant −dp,
k = (p + 1)/2 and P_a = aω/√−d over the squares a mod d. Then W^ε = c(Λ_Q₀) Σ_Q θ_Q(τ)/θ_Q₀(τ) = ±W(p) and

    (224) W^ε ≡ (−2/v) (2/p)^[u even] s^(−(p+3)/4) · 2 Σ_a ℘^((p−3)/2)(P_a)   (mod 𝔭)

with the Kronecker symbols (2/v) and (−2/v) of v mod 8, and [u even] = 1 or 0. With (220), W^ε ≡ Σ c(Λ_Q) mod 16
over the classes with χ(Q) = ε, which fixes the sign of W^ε where v₂(W) = 2.

Controls: (2/p)^[u even] dropped in both; (−1)^((h−1)/2) dropped in (223); (2/v) for (−2/v) in (224);
−W^ε in the line mod 16.
Each count is split at the bound below which the sign was fit: 3,000 for (223), 4,000 at d = 11, 19 and 2,500 at
d = 43, 67, 163 for (224).

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_inert_sign.py [--max3 40000] [--max1 12000]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import heegner5
from common import isprime
from heegner import CURVES, eis
from heegner3 import ap, eta2, gen, roots
from hopkins_dp import theta
from hopkins_signs import forms, theta_form

FIELDS = (11, 19, 43, 67, 163)
FIT3 = 3000
FIT1 = {11: 4000, 19: 4000, 43: 2500, 67: 2500, 163: 2500}


def k2(b):
    return 1 if b % 8 in (1, 7) else -1


def km2(b):
    return 1 if b % 8 in (1, 3) else -1


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def genus(f, d):
    a, b, c = f
    return leg(next(x for x in (a, c, a + b + c) if x % d), d)


def generator(d, p, s):
    """(u, v) with u + vω ≡ 0 mod 𝔭, ω ≡ (1 + s)/2, and trace 2u + v = a_p"""
    u, v = gen(d, p, (1 + s) * pow(2, -1, p) % p)
    if 2 * u + v != ap(d, p):
        u, v = -u, -v
    assert 2 * u + v == ap(d, p)
    return u, v


def signed_sum(fs, th, unit):
    c0 = abs(th[fs[0]]) / unit
    if c0 < 1e-6:
        return None
    R = sum(th.values()) / th[fs[0]]
    V = c0 * R
    assert abs(R.imag) < 1e-6 and abs(V.real - round(V.real)) < 1e-6
    return round(V.real)


def job3(args):
    d, p = args
    try:
        o = Counter()
        t = next(x for x in range(1, 4 * p, 2) if (x * x + d) % (4 * p) == 0)
        s = (-t) % p
        tau = (-t + 1j * math.sqrt(d)) / (2 * p)
        fs = forms(-p)
        assert fs[0][0] == 1
        th = {f: theta_form(f, tau, p) for f in fs}
        U = signed_sum(fs, th, p ** 0.25 * eta2(d))
        part = "fit" if p < FIT3 else "held out"
        u, v = generator(d, p, s)
        assert (U is None) == (v % 2 == 0)
        if U is None:
            o[f"{part} x²+dy²"] += 1
            return d, o
        h = len(fs)
        k = (p + 1) // 2
        _, c4, c6 = CURVES[d]
        ek = eis(p, k, c4, c6)
        hs = 1 if h % 4 == 1 else -1
        ta = k2(p) if u % 2 == 0 else 1
        base = pow(s, -(k // 2), p) * ek % p
        o[f"{part} primes"] += 1
        o[f"{part} zeros"] += U == 0
        o[f"{part} (223)"] += U % p == -hs * k2(v) * ta * base % p
        o[f"{part} control (2/p) dropped"] += U % p == -hs * k2(v) * base % p
        o[f"{part} control h dropped"] += U % p == -k2(v) * ta * base % p
        return d, o
    except Exception as ex:
        raise RuntimeError(f"{d} {p} {ex!r}") from None


def job1(args):
    d, p = args
    try:
        if d not in heegner5.TORS:
            heegner5.TORS[d] = heegner5.torsion(d)
        o = Counter()
        r = (-roots(d, p)[0]) % p
        s = (2 * r - 1) % p
        n = d * p
        fs = forms(-n)
        assert fs[0][0] == 1
        b = next(b for b in range(1, 4 * n, 2) if (b * b + d) % (4 * n) == 0 and (b - s) % p == 0)
        tau = (-b + 1j * math.sqrt(d)) / (2 * n)
        th = {f: theta(f, tau, n) for f in fs}
        W = signed_sum(fs, th, n ** 0.25 * eta2(d))
        part = "fit" if p < FIT1[d] else "held out"
        u, v = generator(d, p, s)
        assert (W is None) == (v % 2 == 0)
        if W is None:
            o[f"{part} x²+dy²"] += 1
            return d, o
        unit = n ** 0.25 * eta2(d)
        eps = 1 if len(fs) % 8 else -1
        cq = sum(round(abs(th[f]) / unit) for f in fs if genus(f, d) == eps)
        o[f"{part} mod 16"] += (W - cq) % 16 == 0
        o[f"{part} mod 16 control"] += (W + cq) % 16 == 0
        o[f"{part} v2 = 2"] += W % 8 == 4
        k = (p + 1) // 2
        X = heegner5.esum(d, p, s, k) * math.factorial(k - 1) % p
        base = pow(s, -(p + 3) // 4, p) * X % p
        ta = k2(p) if u % 2 == 0 else 1
        o[f"{part} primes"] += 1
        o[f"{part} zeros"] += W == 0
        o[f"{part} (224)"] += W % p == km2(v) * ta * base % p
        o[f"{part} control (2/p) dropped"] += W % p == km2(v) * base % p
        o[f"{part} control (2/v)"] += W % p == k2(v) * ta * base % p
        return d, o
    except Exception as ex:
        raise RuntimeError(f"{d} {p} {ex!r}") from None


def show(name, d, c):
    for part in ("fit", "held out"):
        n = c[f"{part} primes"]
        ctl = ", ".join(f"{key[len(part) + 9:]} at {v}" for key, v in sorted(c.items())
                        if key.startswith(f"{part} control"))
        print(f"{name} d = {d}, {part}: {c[f'{part} {name}']} of {n} primes, {c[f'{part} zeros']} of them zeros "
              f"(v even, p = x² + dy², θ_Q₀ = 0, at {c[f'{part} x²+dy²']} more); controls: {ctl}")
        if c[f"{part} mod 16"] or c[f"{part} mod 16 control"]:
            print(f"      W^ε ≡ Σ c(Λ_Q) over χ(Q) = ε mod 16 at {c[f'{part} mod 16']}, with −W^ε (control) at "
                  f"{c[f'{part} mod 16 control']}; v₂(W) = 2, where this fixes the sign, at {c[f'{part} v2 = 2']}")


def main():
    ap_ = argparse.ArgumentParser()
    ap_.add_argument("--max3", type=int, default=40000)
    ap_.add_argument("--max1", type=int, default=12000)
    ap_.add_argument("--jobs", type=int, default=8)
    args = ap_.parse_args()

    def split(p, d):
        return isprime(p) and p != d and pow(-d % p, (p - 1) // 2, p) == 1

    t3 = [(d, p) for d in FIELDS for p in range(11, args.max3) if p % 4 == 3 and split(p, d)]
    t1 = [(d, p) for d in FIELDS for p in range(5, args.max1 if d < 40 else 2 * args.max1 // 3)
          if p % 4 == 1 and split(p, d)]
    print(f"# inert d; p ≡ 3 mod 4 below {args.max3}; p ≡ 1 mod 4 below {args.max1} at d = 11, 19 and "
          f"{2 * args.max1 // 3} at d = 43, 67, 163")
    with multiprocessing.Pool(args.jobs) as pool:
        for name, fn, tasks in (("(223)", job3, t3), ("(224)", job1, t1)):
            tot = {d: Counter() for d in FIELDS}
            for d, o in pool.imap_unordered(fn, tasks):
                tot[d].update(o)
            for d in FIELDS:
                show(name, d, tot[d])


if __name__ == "__main__":
    main()
