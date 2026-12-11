"""Law 16: Tunnell's counts at n·p, mod p, from the Taylor coefficients of the theta twisted by (·/n).

For n squarefree with all primes ≡ 1 mod 4 (or n = 1), p ≡ 1 mod 4 a prime not dividing n, m = (p − 1)/4 and r
either root of r² ≡ −1 mod p, with α(r) the reduction of α ∈ Z[i] at the prime (p, i − r):

    (16) A − 2B at n·p ≡ r^m · π_n(r)^(2m) · E⁺_m(n)(r)       (mod p)
         C − 2D at n·p ≡ 2^(−m) · π_n(r)^(2m) · E⁻_m(n)(r)    (mod p)

E^±_m(n) are the twisted Taylor coefficients of twisted.py; r^m, π_n(r)^(2m) and 2^(−m) are the quartic symbol of i,
the quadratic symbol of π_n and the inverse quartic symbol of 2. At n = 1 the law is (5) and (6). The script checks
it at the bases n below, for every p with m ≤ --top and both r, and counts the cases where p divides E^±_m(n)(r) and
the count is 0. Control: the law without π_n(r)^(2m). Then, for every n < --crt-max with two or more primes, it
recovers A − 2B and C − 2D at n by CRT from (16) at each q | n with base n/q.

usage: uv run --with numpy --with mpmath python laws/composite.py [--top 60] [--crt-max 3000]
"""

import argparse
import math

from common import isprime, sym_int
from square import tunnell
from twisted import sequences

BASES = (1, 5, 13, 17, 29, 37, 41, 65, 85)


def roots(p):
    """the two r with r² ≡ −1 mod p"""
    r = next(r for r in range(2, p) if r * r % p == p - 1)
    return r, p - r


def sym4(alpha, p, r):
    """k with α(r)^((p−1)/4) ≡ r^k, the quartic symbol of α = (re, im) at (p, i − r)"""
    v = pow((alpha[0] + r * alpha[1]) % p, (p - 1) // 4, p)
    return next(k for k in range(4) if pow(r, k, p) == v)


def law(seq, p, r, which, control=False):
    """the right side of (16) mod p at the root r"""
    m = (p - 1) // 4
    re, im = seq[which][m]
    e = (re + r * im) * pow(16, -m, p) % p
    k = sym4((0, 1), p, r) + (0 if control else 2 * sym4(seq["pi"], p, r))
    if which == "even":
        k += 2 * sym4((1, 1), p, r)
    return pow(r, k % 4, p) * e % p


def odd_primes(n):
    return [q for q in range(5, n + 1, 4) if n % q == 0 and isprime(q)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--top", type=int, default=60)
    ap.add_argument("--crt-max", type=int, default=3000)
    args = ap.parse_args()
    cache = {}

    def seq(n, top):
        if n not in cache or len(cache[n]["odd"]) <= top:
            cache[n] = sequences(n, top)
        return cache[n]

    for n in BASES:
        s = seq(n, args.top)
        print(f"n = {n}: b = {s['b']}, π_n = {s['pi'][0]}{s['pi'][1]:+d}i, rounding with {s['digits']} digits to "
              f"spare; 16^m·E⁺_m = {', '.join(f'{a}{b:+d}i' for a, b in s['odd'][:5])}, …")
    for which, idx, name in (("odd", 0, "A − 2B"), ("even", 1, "C − 2D")):
        c = dict(ok=0, n=0, z=0, zn=0, ctl=0)
        for n in BASES:
            s = seq(n, args.top)
            for p in (p for p in range(5, 4 * args.top + 2, 4) if isprime(p) and n % p):
                u = tunnell(n * p)[idx] % p
                for r in roots(p):
                    v = law(s, p, r, which)
                    if (s[which][(p - 1) // 4][0] + r * s[which][(p - 1) // 4][1]) % p == 0:
                        c["zn"] += 1
                        c["z"] += u == 0
                        continue
                    c["n"] += 1
                    c["ok"] += v == u
                    c["ctl"] += law(s, p, r, which, control=True) == u
        print(f"(16) {name} at n·p, n in {BASES}, p ≡ 1 mod 4 up to {4 * args.top + 1}, both roots r: "
              f"{c['ok']} of {c['n']}; p divides E(r) and the count is 0 at {c['z']} of {c['zn']}; "
              f"without π_n(r)^(2m) (control): {c['ctl']}")
    ok = ctl = tot = nz = 0
    for n in range(5, args.crt_max, 4):
        qs = odd_primes(n)
        if len(qs) < 2 or math.prod(qs) != n:                     # squarefree, every prime ≡ 1 mod 4
            continue
        for which, idx in (("odd", 0), ("even", 1)):
            got = []
            for control in (False, True):
                v, mod = 0, 1
                for q in qs:
                    rq = law(seq(n // q, (q - 1) // 4), q, roots(q)[0], which, control)
                    v, mod = v + mod * ((rq - v) * pow(mod, -1, q) % q), mod * q
                got.append(sym_int(v % mod, mod))
            u = tunnell(n)[idx]
            tot += 1
            ok += got[0] == u
            nz += u != 0
            ctl += u != 0 and got[1] == u
    print(f"(16) by CRT: A − 2B and C − 2D at the n < {args.crt_max:,} with two or more primes, all ≡ 1 mod 4, "
          f"from the twisted sequences of n/q at each q | n: {ok} of {tot} exact, {nz} of them nonzero; "
          f"without π_n(r)^(2m) (control): {ctl} of the {nz}")


if __name__ == "__main__":
    main()
