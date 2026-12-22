"""The phase of ϑ_φ at τ_n and τ_n + ½ at every even primitive character, and the fourth powers of (185), (24), (25).

With β = b or b + n², z = (β + i)/(2n²), m = (β² + 1)/n², (e, f) with n²e² + 4βef + 4mf² = 1, and
M = (n²e, −mf − βe; 4n²f, n²e):

    (a) ϑ_φ(Mτ)/θ₀(Mτ) = G(φ) φ(2f)/n · ϑ_φ̄(τ)/θ₀(n²τ)  for all τ, by Poisson summation   [at τ = z + δ]
    (b) Mz = −z̄, 2f(β + i) + n²e = ±π̄_n², and (f/p) = (2/p) at each p | n                   [exact]
    (c) θ₀(z) = ε_β π_n θ_c(i), with θ_c = θ₃, ε_β = 1 at β even and θ_c = θ₄, ε_β = (2/n) at β odd
    (d) ϑ_φ(z) = ε_β G(φ) φ(2f)/π̄_n · conj ϑ_φ(z)
    (e) G(χ_π)² = −χ_π(−1) √p π for χ_π = (·/π)₄; G((·/p)) = √p; G(φ₁φ₂) = φ₁(n₂)φ₂(n₁) G(φ₁)G(φ₂)
    (f) ϑ_φ(z)⁴ = ε_φ ∏ π_p^(4 − a_p) p^(−(4 − a_p)/2) |ϑ_φ(z)|⁴ at φ = ∏ (·/π_p)₄^(a_p) even, which is (185)
    (g) ϑ_φ ϑ_φ̄/π_n is real at every even φ, so U² = S·S_φ̄ in (185), (24), (25)

Controls: (a) with φ(f) or φ̄(2f); (b) with π_n² for π̄_n²; (c) without ε_β; (d) with π_n for π̄_n and without φ(2f);
(e) with π̄; (f) with (−1)^ω for ε_φ; (g) with π̄_n.

usage: uv run -q --with numpy --with mpmath python proofs/twist-phases/phase.py
"""

import collections
import itertools
import math
from fractions import Fraction

import numpy as np

from base import (TH3, TH4, char_values, close, form, gauss, gconj, gmul, index_table, isprime, legendre, point,
                  quartic_index, theta, theta_at)

PRIMES_ALL = [p for p in range(5, 110, 4) if isprime(p)]          # every character
PRIMES_Q = [p for p in range(5, 700, 4) if isprime(p)]            # quartic characters
PAIRS_ALL = [(5, 13), (5, 17), (13, 17), (5, 29)]
PAIRS_Q = [q for q in itertools.combinations([p for p in range(5, 120, 4) if isprime(p)], 2) if q[0] * q[1] < 2000]
TRIPLES_Q = [(5, 13, 17), (5, 13, 29)]


def gauss_prod(pis):
    z = (1, 0)
    for q in pis:
        z = gmul(z, q)
    return z


def matrix_checks(n, beta, pis, ps, c):
    """(b), exact"""
    e, f = form(n, beta)
    m = (beta * beta + 1) // (n * n)
    A, B, C, D = n * n * e, -m * f - beta * e, 4 * n * n * f, n * n * e
    c["b_n"] += 1
    det_ok = A * D - B * C == n * n
    zr, zi = Fraction(beta, 2 * n * n), Fraction(1, 2 * n * n)
    den = (C * zr + D) ** 2 + (C * zi) ** 2
    mr = ((A * zr + B) * (C * zr + D) + A * C * zi * zi) / den
    mi = zi * (A * D - B * C) / den
    map_ok = mr == -zr and mi == zi
    Pi = gauss_prod(pis)
    pb2 = gmul(gconj(Pi), gconj(Pi))
    lhs = (n * n * e + 2 * f * beta, 2 * f)
    unit_ok = lhs in (pb2, (-pb2[0], -pb2[1]))
    p2 = gmul(Pi, Pi)
    c["b_ctl"] += lhs in (p2, (-p2[0], -p2[1]))
    sym_ok = all(legendre(f, p) == legendre(2, p) for p in ps)
    c["b"] += det_ok and map_ok and unit_ok and sym_ok
    return e, f, (A, B, C, D)


def main():
    c = collections.Counter()
    orders = set()
    jobs = [((p,), "all") for p in PRIMES_ALL] + [(q, "all") for q in PAIRS_ALL]
    jobs += [((p,), "q") for p in PRIMES_Q if p not in PRIMES_ALL] + [(q, "q") for q in PAIRS_Q if q not in PAIRS_ALL]
    jobs += [(t, "q") for t in TRIPLES_Q]
    # (e): Gauss sums of the quartic symbol at primes
    for p in PRIMES_Q:
        n, b, pis = point([p])
        pi = complex(*pis[0])
        q4 = quartic_index(p, b % p)
        chi = char_values(p, [p], [(q4, 1, 4)])
        G = gauss(p, chi)
        s = chi[p - 1].real
        c["e_n"] += 1
        quad = gauss(p, chi ** 2)
        c["e"] += close(G * G, -s * math.sqrt(p) * pi) and close(quad, math.sqrt(p))
        c["e_c"] += close(G * G, -s * math.sqrt(p) * pi.conjugate())
    for ps, kind in jobs:
        n, b, pis = point(list(ps))
        Pi = complex(*gauss_prod(pis))
        idx = [index_table(p) for p in ps]
        q4 = [quartic_index(p, b % p) for p in ps]
        if kind == "all":
            combos = [[(idx[j], a, ps[j] - 1) for j, a in enumerate(t)] for t in
                      itertools.product(*[range(1, q - 1) for q in ps])]
        else:
            combos = [[(q4[j], a, 4) for j, a in enumerate(t)] for t in itertools.product((1, 2, 3), repeat=len(ps))]
        # the CRT factorization of (e) at composite n
        if len(ps) > 1:
            for parts in combos[:6]:
                chi = char_values(n, ps, parts)
                rhs = 1
                for j, p in enumerate(ps):
                    cp = char_values(p, [p], [parts[j]])
                    rhs *= cp[(n // p) % p] * gauss(p, cp)
                c["e_n"] += 1
                c["e"] += close(gauss(n, chi), rhs)
        for parity in (0, 1):
            beta = b + parity * n * n
            eps = 1 if parity == 0 else math.prod(legendre(2, p) for p in ps)
            thc = TH3 if parity == 0 else TH4
            e, f, (A, B, C, D) = matrix_checks(n, beta, pis, ps, c)
            z = complex(beta, 1) / (2 * n * n)
            one = np.ones(1, dtype=complex)
            c["c_n"] += 1
            c["c"] += close(theta_at(one, 1, z), eps * Pi * thc)
            if eps == -1:
                c["c_cn"] += 1
                c["c_c"] += close(theta_at(one, 1, z), Pi * thc)
            tr, ti = Fraction(beta * 1000 + 26, 2000 * n * n), Fraction(1042, 2000 * n * n)
            dr, di = C * tr + D, C * ti
            nr, ni = A * tr + B, A * ti
            q = dr * dr + di * di
            mr, mi = (nr * dr + ni * di) / q, (ni * dr - nr * di) / q
            tau = complex(float(tr % 1), float(ti))
            Mt = complex(float(mr % 1), float(mi))
            ntau = complex(float(n * n * tr % 1), float(n * n * ti))
            vals = {}
            for parts in combos:
                chi = char_values(n, ps, parts)
                if not close(chi[n - 1], 1):
                    continue
                G = gauss(n, chi)
                cb = chi.conjugate()
                if len(vals) < 40:
                    lhs = theta_at(chi, n, Mt) / theta_at(one, 1, Mt)
                    rhs = theta_at(cb, n, tau) / theta_at(one, 1, ntau)
                    c["a_n"] += 1
                    c["a"] += close(lhs, G * chi[2 * f % n] / n * rhs, 1e-7)
                    if not close(chi[f % n], chi[2 * f % n]):
                        c["a_c1n"] += 1
                        c["a_c1"] += close(lhs, G * chi[f % n] / n * rhs, 1e-7)
                    if not close(cb[2 * f % n], chi[2 * f % n]):
                        c["a_c2n"] += 1
                        c["a_c2"] += close(lhs, G * cb[2 * f % n] / n * rhs, 1e-7)
                t = theta(n, beta, chi)
                key = tuple(a for (_, a, _) in parts)
                vals[key] = (t, chi)
                if abs(t) < 1e-9 * n:
                    c["d_zero"] += 1
                    continue
                orders.add(math.lcm(*[Lp // math.gcd(a, Lp) for (_, a, Lp) in parts]))
                r = t / t.conjugate()
                c["d_n"] += 1
                c["d"] += close(r, eps * G * chi[2 * f % n] / Pi.conjugate(), 1e-7)
                c["d_c1"] += close(r, eps * G * chi[2 * f % n] / Pi, 1e-7)
                if not close(chi[2 * f % n], 1):
                    c["d_c2n"] += 1
                    c["d_c2"] += close(r, eps * G / Pi.conjugate(), 1e-7)
                if kind == "q":
                    ex = key
                    n1 = [p for p, a in zip(ps, ex) if a % 2]
                    n2 = math.prod(p for p, a in zip(ps, ex) if a % 2 == 0)
                    sg = (-1) ** len(n1) * math.prod(legendre(n2, p) for p in n1)
                    pr = complex(1, 0)
                    for (x, y), p, a in zip(pis, ps, ex):
                        pr *= complex(x, y) ** (4 - a) / p ** ((4 - a) / 2)
                    c["f_n"] += 1
                    c["f"] += close(t ** 4, sg * pr * abs(t) ** 4, 1e-7)
                    if sg != (-1) ** len(ps):
                        c["f_cn"] += 1
                        c["f_c"] += close(t ** 4, (-1) ** len(ps) * pr * abs(t) ** 4, 1e-7)
            if kind == "q":
                for key, (t, chi) in vals.items():
                    bar = tuple(4 - a for a in key)
                    if bar not in vals:
                        continue
                    u = t * vals[bar][0]
                    if abs(u) < 1e-9 * n * n:
                        continue
                    c["g_n"] += 1
                    c["g"] += abs((u / Pi).imag) < 1e-8 * abs(u / Pi)
                    c["g_c"] += abs((u / Pi.conjugate()).imag) < 1e-8 * abs(u / Pi)
    njobs = len(jobs)
    print(f"{njobs} n: every character at the {len(PRIMES_ALL)} primes below 110 and at {PAIRS_ALL}; the quartic "
          f"characters at the primes below 700, the {len(PAIRS_Q)} products of two primes below 2,000, and "
          f"{TRIPLES_Q}; both points")
    print(f"(a) Poisson identity at τ = z + (0.013 + 0.021i)/n²: {c['a']} of {c['a_n']}; φ(f) for φ(2f) (control) "
          f"{c['a_c1']} of the {c['a_c1n']} where they differ; φ̄(2f) (control) {c['a_c2']} of {c['a_c2n']}")
    print(f"(b) det M = n², Mz = −z̄, 2f(β + i) + n²e = ±π̄_n², (f/p) = (2/p) at each p: {c['b']} of {c['b_n']}; "
          f"= ±π_n² (control) {c['b_ctl']}")
    print(f"(c) θ₀(z) = ε_β π_n θ_c(i): {c['c']} of {c['c_n']}; without ε_β (control) {c['c_c']} of the {c['c_cn']} "
          f"with ε_β = −1")
    print(f"(d) ϑ_φ(z) = ε_β G(φ) φ(2f)/π̄_n · conj ϑ_φ(z) at every even φ with ϑ_φ ≠ 0: {c['d']} of {c['d_n']}, "
          f"of orders {sorted(orders)[:12]} … {sorted(orders)[-3:]} ({len(orders)} orders); π_n for π̄_n (control) "
          f"{c['d_c1']}; without φ(2f) (control) {c['d_c2']} of the {c['d_c2n']} "
          f"with φ(2f) ≠ 1; ϑ_φ = 0 at {c['d_zero']}")
    print(f"(e) G(χ_π)² = −χ_π(−1)√p π and G((·/p)) = √p at primes, the CRT factorization at composite n: {c['e']} "
          f"of {c['e_n']}; π̄ for π (control) {c['e_c']}")
    print(f"(f) ϑ_φ⁴ = ε_φ ∏ π_p^(4 − a_p) p^(−(4 − a_p)/2) |ϑ_φ|⁴, ε_φ = (−1)^ω(n₁) (n₂/n₁): {c['f']} of {c['f_n']}; "
          f"(−1)^ω for ε_φ (control) {c['f_c']} of the {c['f_cn']} where they differ")
    print(f"(g) ϑ_φ ϑ_φ̄/π_n real: {c['g']} of {c['g_n']}; /π̄_n (control) {c['g_c']}")


if __name__ == "__main__":
    main()
