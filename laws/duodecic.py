"""Law (194): at characters of order 4 and 12 at primes ≡ 1 mod 12, the U_φ of law (184) at ψ and ψ⁷ have a product
whose cube is an integer cube times a power of π̄, and U_ψ·U_ψ̄ lies in Z[√3].

Let n, π̄_p, b′, θ_r, ϑ_r and θ_0 be as in (184), with every prime of n ≡ 1 mod 6 and φ_p = (·/π_p)₆ as in sextic.py.
At p ≡ 1 mod 12 let χ_p be a character of order 12 with χ_p² = φ_p; at p ≡ 7 mod 12 read χ_p^a as φ_p^(a/2), a even.
Let ψ = ∏ χ_p^(a_p) with some a_p odd, ψ⁷ = ∏ χ_p^(7a_p), its conjugate over Q(√−3), ψ̄ = ∏ χ_p^(12 − a_p) and
ψ⁵ = ∏ χ_p^(5a_p). With U_ψ and c as in (184), c = 9 at even ψ and 4 at odd ψ:

    (194) (U_ψ·U_ψ⁷)³ = c³·B³·∏ π̄_p^(f_p),   f_p = (a_p + (7a_p mod 12))/4,  B an integer
          T_ψ = U_ψ·U_ψ̄/(c·∏ π̄_p) = x + y√3 with x, y integers, and x − y√3 at ψ⁵

so f_p is 2, 3 or 4 at a_p ≡ ±1, ±3 or ±5 times 1 or 7 mod 12, and a_p/2 at a_p even, the exponent of (184). The sign
of B is not fixed by p mod 72, λ_p or the quartic characters of −1, 2, 3 and 6.

Checks: every prime ≡ 1 mod 12 below 2000, every n < 30,000 with two primes ≡ 1 mod 6, one of them ≡ 1 mod 12, and
four n with three, at every ψ.

Controls, counted where they predict a different value: π_p for π̄_p; ψ̄ for ψ⁷ in the cube.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/duodecic.py
"""

import itertools
import math
import multiprocessing as mp_
import os
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import fermatcomposite as FC  # noqa: E402
import sexticcomposite as SC  # noqa: E402
from common import isprime  # noqa: E402
from hexagon import W, primary  # noqa: E402

Z12 = np.exp(2j * np.pi * np.arange(12) / 12)
PR = [p for p in range(7, 2000, 6) if isprime(p)]
TOP = 30000
TRIPLES = ([7, 13, 19], [13, 19, 37], [13, 37, 61], [13, 37, 73])


def table(p, n, w1):
    """j with χ_p(k) = ζ₁₂^j(k) at p ≡ 1 mod 12, and φ_p(k) = ζ₆^j(k) at p ≡ 7 mod 12, for k mod n"""
    r6 = (-w1 * w1) % p
    if p % 12 == 7:
        pw = {pow(r6, j, p): j for j in range(6)}
        return np.array([pw[pow(k, (p - 1) // 6, p)] if k % p else -1 for k in range(n)])
    g = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in range(2, p)
                                           if (p - 1) % q == 0 and isprime(q)))
    s = next(x for x in (pow(g, (p - 1) // 12 * j, p) for j in (1, 5, 7, 11)) if x * x % p == r6)
    pw = {pow(s, j, p): j for j in range(12)}
    return np.array([pw[pow(k, (p - 1) // 12, p)] if k % p else -1 for k in range(n)])


def integer(x):
    return abs(x - round(x)) < 1e-6 * max(1, abs(x))


def run(ps):
    n, b, w1 = FC.point(ps)
    b = next(x for x in range(b, b + 36 * n * n, 6 * n * n) if x % 36 == 9)
    th, va = SC.thetas(n, b)
    pib = []
    for p in ps:
        x, y = primary(p)
        pib.append(-(x + y * W.conjugate()))
    js = [table(p, n, w1) for p in ps]
    unit = np.all([j >= 0 for j in js], axis=0)
    choices = [range(1, 12) if p % 12 == 1 else (2, 4, 6, 8, 10) for p in ps]
    cache = {}

    def U(ex):
        if ex not in cache:
            jj = sum(e * np.where(j >= 0, j, 0) for e, j in zip(ex, js)) % 12
            ch = np.where(unit, Z12[jj], 0)
            odd = ch[n - 1].real < 0
            cache[ex] = (np.sum(ch * (va if odd else th)), 4 if odd else 9)
        return cache[ex]

    c = Counter()
    for ex in itertools.product(*choices):
        if not any(e % 2 for e in ex):
            continue
        ex7 = tuple(7 * e % 12 for e in ex)
        exb = tuple(12 - e for e in ex)
        ex5 = tuple(5 * e % 12 for e in ex)
        (u, cc), (u7, _), (ub, _) = U(ex), U(ex7), U(exb)
        f = [(e + 7 * e % 12) // 4 for e in ex]
        if ex7 >= ex:
            c["pairs"] += 1
            if abs(u) < 1e-9 or abs(u7) < 1e-9:
                c["pair zero"] += 1
            else:
                c["pair nz"] += 1
                R = (u * u7) ** 3 / math.prod(q ** k for q, k in zip(pib, f))
                B = np.cbrt(R.real) / cc
                ok = abs(R.imag) < 1e-7 * abs(R) and integer(B)
                c["cube"] += ok
                c["B > 0"] += ok and B > 0
                Rc = (u * u7) ** 3 / math.prod(q.conjugate() ** k for q, k in zip(pib, f))
                c["cube π"] += abs(Rc.imag) < 1e-7 * abs(Rc)
                if abs(ub) > 1e-9 and exb != ex7:
                    Rb = (u * ub) ** 3 / math.prod(q ** k for q, k in zip(pib, f))
                    c["cube bar n"] += 1
                    c["cube bar"] += abs(Rb.imag) < 1e-7 * abs(Rb) and integer(np.cbrt(Rb.real) / cc)
        if exb >= ex and ex5 >= ex:
            c["T pairs"] += 1
            vals = [U(ex), U(exb), U(ex5), U(tuple(12 - e for e in ex5))]
            if any(abs(v[0]) < 1e-9 for v in vals):
                c["T zero"] += 1
                continue
            c["T nz"] += 1
            T = vals[0][0] * vals[1][0] / (vals[0][1] * math.prod(pib))
            T5 = vals[2][0] * vals[3][0] / (vals[2][1] * math.prod(pib))
            x, y = (T + T5).real / 2, (T - T5).real / (2 * math.sqrt(3))
            c["T"] += max(abs(T.imag), abs(T5.imag)) < 1e-6 * max(1, abs(T)) and integer(x) and integer(y)
            Tc = vals[0][0] * vals[1][0] / (vals[0][1] * math.prod(q.conjugate() for q in pib))
            c["T π"] += abs(Tc.imag) < 1e-6 * max(1, abs(Tc))
    return n, c


def main():
    pairs = [list(q) for q in itertools.combinations(PR, 2) if math.prod(q) < TOP and any(p % 12 == 1 for p in q)]
    singles = [[p] for p in PR if p % 12 == 1]
    jobs = singles + pairs + [list(t) for t in TRIPLES]
    tot = Counter()
    ns = []
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for n, c in pool.imap_unordered(run, jobs):
            ns.append(n)
            tot.update(c)
    t = tot
    print(f"{len(ns)} n: {len(singles)} primes ≡ 1 mod 12 below 2000, {len(pairs)} n with two primes below {TOP:,} and "
          f"{len(TRIPLES)} with three, up to {max(ns):,}")
    print(f"\npairs ψ, ψ⁷: {t['pairs']}, {t['pair nz']} with both U ≠ 0")
    print(f"  (U_ψ·U_ψ⁷)³ = c³·B³·∏ π̄_p^(f_p), B an integer, at {t['cube']} of {t['pair nz']}; B > 0 at {t['B > 0']}")
    print(f"  controls: π_p for π̄_p real at {t['cube π']}; ψ̄ for ψ⁷ an integer cube at {t['cube bar']} of "
          f"{t['cube bar n']}")
    print(f"\nT_ψ at ψ and ψ⁵: {t['T pairs']} pairs, {t['T nz']} with every U ≠ 0")
    print(f"  T_ψ = x + y√3, x − y√3 at ψ⁵, x and y integers, at {t['T']} of {t['T nz']}; π_p for π̄_p real at "
          f"{t['T π']}")


if __name__ == "__main__":
    main()
