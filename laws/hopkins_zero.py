"""Law 214: the terms of Hopkins's sum that vanish, at the six fields of (53).

Let K = Q(√−d) for d = 7, 11, 19, 43, 67 or 163, and p ≡ 3 mod 4 a prime split in K. Let t be odd with
t² ≡ −d mod 4p, τ = (−t + √−d)/(2p), and θ_Q(τ) = Σ e^(2πiτ Q(x,y)) for each class Q = [a, b, c] of discriminant −p,
the terms of Hopkins's sum. Then |Σ_Q θ_Q(τ)| = p^¼ |η(z_d)|² U(p), with U(p) of (53), and |θ_Q(τ)| is
p^¼ |η(z_d)|² at d = 7 and an even multiple of it at d ≠ 7. And at d ≠ 7

    (214) θ_Q(τ) = 0  ⇔  there are u, v ∈ O_K² with |u|² = 2c, |v|² = 2a and u₁v̄₁ + u₂v̄₂ = −b,

the real Lagrangian of (213). Such u, v exist exactly when the lattice Z² + τ M_Q Z² is O_K² as a hermitian lattice,
and then its theta characteristic is q ⊕ q with q(z) = N(z) mod 2 on O_K/2. Where 2 is inert, O_K/2 = F₄ and q is odd,
so θ_Q(τ) = 0. At d = 7, where 2 splits, q is even and every class has such u, v.

The script checks at every class at the primes below --max: the vanishing against the pairs, the values, and the sum
against U(p) from the approximate functional equation of heegner.py.

Control: the pairs with |u|² = c and |v|² = a, without the factor 2.

usage: uv run --with numpy python laws/hopkins_zero.py [--max 1500] [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter

from common import isprime
from heegner import eta2, lval
from hopkins_signs import forms, theta_form

FIELDS = (7, 11, 19, 43, 67, 163)


def ring(d):
    c0 = (d + 1) // 4

    def norm(z):
        return z[0] * z[0] + z[0] * z[1] + c0 * z[1] * z[1]

    def mul(z, w):
        return (z[0] * w[0] - c0 * z[1] * w[1], z[0] * w[1] + z[1] * w[0] + z[1] * w[1])

    def conj(z):
        return (z[0] + z[1], -z[1])

    return norm, mul, conj


def elements(d, nmax):
    norm, _, _ = ring(d)
    by = {}
    r = math.isqrt(4 * nmax // d + 4) + 2
    for y in range(-r, r + 1):
        for x in range(-math.isqrt(4 * nmax) - 2 - abs(y), math.isqrt(4 * nmax) + 3 + abs(y)):
            n = norm((x, y))
            if n <= nmax:
                by.setdefault(n, []).append((x, y))
    return by


def lagrangian(d, nu, nv, b, by):
    """is there (u, v) with |u|² = nu, |v|² = nv and u·v̄ = −b"""
    norm, mul, conj = ring(d)
    for n1 in range(nv + 1):
        for z1 in by.get(n1, []):
            for z2 in by.get(nv - n1, []):
                for m in range(nu + 1):
                    for w1 in by.get(m, []):
                        x = mul(w1, conj(z1))
                        t = (-b - x[0], -x[1])
                        if z2 == (0, 0):
                            if t == (0, 0) and by.get(nu - m):
                                return True
                            continue
                        q = mul(t, z2)
                        n = norm(z2)
                        if q[0] % n == 0 and q[1] % n == 0 and norm((q[0] // n, q[1] // n)) == nu - m:
                            return True
    return False


def job(args):
    d, p = args
    try:
        t = next(x for x in range(1, 4 * p, 2) if (x * x + d) % (4 * p) == 0)
        tau = (-t + 1j * math.sqrt(d)) / (2 * p)
        fs = forms(-p)
        by = elements(d, 2 * max(f[2] for f in fs))
        unit = p ** 0.25 * eta2(d)
        c = Counter()
        total = 0
        for f in fs:
            a, b, cc = f
            th = theta_form(f, tau, p)
            total += th
            v = abs(th) / unit
            zero = v < 1e-6
            lag = lagrangian(d, 2 * cc, 2 * a, b, by)
            c["classes"] += 1
            c["zero ⇔ pair"] += zero == lag if d != 7 else (not zero and lag)
            ctl = lagrangian(d, cc, a, b, by) if d != 7 else False
            c["control"] += zero == ctl
            c["control at zeros"] += zero and ctl
            c["values"] += (abs(v - 1) < 1e-8) if d == 7 else (abs(v - 2 * round(v / 2)) < 1e-8)
            c["zeros"] += zero
        r = next(x for x in range(p) if (x * x - x + (d + 1) // 4) % p == 0 and (2 * x - 1 + t) % p == 0)
        L, err = lval(d, p, r)
        U = p ** 0.25 * abs(L) / (math.pi * eta2(d))
        c["primes"] += 1
        c["sum = U"] += abs(abs(total) / unit - U) < 1e-6
        return d, c
    except Exception as ex:
        raise RuntimeError(repr(ex)) from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1500)
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()
    tasks = [(d, p) for d in FIELDS for p in range(5, args.max)
             if isprime(p) and p % 4 == 3 and p != d and pow(-d % p, (p - 1) // 2, p) == 1]
    tot = {d: Counter() for d in FIELDS}
    with multiprocessing.Pool(args.jobs) as pool:
        for d, c in pool.imap_unordered(job, tasks):
            tot[d].update(c)
    print(f"# primes p ≡ 3 mod 4 below {args.max:,} split in Q(√−d), every class of discriminant −p")
    for d in FIELDS:
        c = tot[d]
        n = c["classes"]
        if d == 7:
            print(f"(214) d = 7: {c['primes']} p, {n:,} classes; every term a unit and every class with u, v at "
                  f"{c['zero ⇔ pair']:,} and {c['values']:,}; |Σ θ_Q| = U(p) at {c['sum = U']} of {c['primes']} p")
        else:
            print(f"(214) d = {d}: {c['primes']} p, {n:,} classes, {c['zeros']:,} zero; θ_Q(τ) = 0 ⇔ u, v exist at "
                  f"{c['zero ⇔ pair']:,}; even values at {c['values']:,}; |Σ θ_Q| = U(p) at {c['sum = U']} of "
                  f"{c['primes']} p; without the factor 2 (control) at {c['control']:,}, "
                  f"at {c['control at zeros']:,} of the zeros")


if __name__ == "__main__":
    main()
