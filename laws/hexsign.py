"""Law 26: the 2-adic tower of M_p in law (9), and its sign when M_p/√c₂ is odd.

For p ≡ 1 mod 12 prime write p = h² + 3v² with h ≡ 1 mod 3, and i ≡ ((p − 1)/2)! mod p. M_p is the real number of
law (9), θ(τ) = 2√3·θ₄(√−3)·(2/𝔓)₁₂·M_p·Q_q, and M_p/√c₂ is an integer with square Ш:

    (26) M_p/√c₂ is odd ⇔ (2h/p) = −1
         M_p/√c₂ ≡ ±1 mod 4 when it is odd, with the sign of h^((p−1)/4) ∈ {±1, ±i} mod p
         M_p/√c₂ ≡ 2 mod 4 ⇔ ((h + v)/p)₄·(2/|h − v|) = −1, when (2h/p) = 1

((h + v)/p)₄ = (h + v)^((p−1)/4) mod p is ±1, as (h − v)² ≡ −2v(h + v) mod p and (−2v/p) = 1. (2/|h − v|) is a
Jacobi symbol, and either sign of v gives the same product. The first and third lines certify L(E^(p), 1) ≠ 0.

The script computes θ(τ) and Q_q as in law (9), reads M_p/√c₂ with c₂ = 3 at p ≡ 1 mod 8 and 1 otherwise, and checks
that it is an integer, then the three lines.

Controls: c₂ swapped, M_p/√c₂ then not an integer; (h/p) for (2h/p); −i for i and −h for h in the second line;
the third line without (2/|h − v|).

usage: uv run --with numpy --with mpmath python laws/hexsign.py [--max 150000]
"""

import argparse
import cmath
import math

import numpy as np

from common import isprime, jacobi
from hexagon import S3, T4, half_product, omega_mod, prime_over, theta


def prodmod(lo, hi, p):
    """lo·(lo+1)···hi mod p, by pairwise products"""
    a = np.arange(lo, hi + 1, dtype=np.int64) % p
    while len(a) > 1:
        if len(a) % 2:
            a = np.append(a, 1)
        a = a[0::2] * a[1::2] % p
    return int(a[0]) if len(a) else 1


def bval(p):
    """an odd b with b² ≡ −3 mod 4p², by Hensel from √−3 = 2ω + 1 mod p"""
    g = 2
    while pow(g, (p - 1) // 3, p) == 1:
        g += 1
    s = (2 * pow(g, (p - 1) // 3, p) + 1) % p
    s = (s - (s * s + 3) * pow(2 * s, -1, p * p)) % (p * p)
    return s if s % 2 else s + p * p


def mvalue(p, beta):
    """M_p from law (9), with the distance of M_p/√c₂ from an integer for c₂ and for the swapped c₂"""
    b = bval(p)
    q = prime_over(p, b)
    w = omega_mod(q, p)
    k2 = [pow(-beta * w % p, j, p) for j in range(12)].index(pow(2, (p - 1) // 12, p))
    m = theta(p, b) / (2 * S3 * T4 * half_product(p, q) * cmath.exp(1j * math.pi * k2 / 6))
    c2 = 3 if p % 8 == 1 else 1
    v, vc = m.real / math.sqrt(c2), m.real / math.sqrt(4 - c2)
    return round(v), abs(v - round(v)) + abs(m.imag), abs(vc - round(vc)) < 1e-4 and round(vc) != 0


def hv(p):
    """p = h² + 3v² with h ≡ 1 mod 3, v > 0"""
    for v in range(1, math.isqrt(p // 3) + 1):
        h2 = p - 3 * v * v
        if math.isqrt(h2) ** 2 == h2:
            h = math.isqrt(h2)
            return (h if h % 3 == 1 else -h), v


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=150000)
    args = ap.parse_args()
    c = dict.fromkeys("n int intc zero a ac odd b bi bh lvl t tc cert nz".split(), 0)
    for p in (p for p in range(13, args.max, 12) if isprime(p)):
        i = prodmod(1, (p - 1) // 2, p)
        M, err, swapped = mvalue(p, i)
        h, v = hv(p)
        c["n"] += 1
        c["int"] += err < 1e-4
        c["intc"] += swapped
        c["zero"] += M == 0
        odd = M % 2 == 1
        s2h = pow(2 * h % p, (p - 1) // 2, p) == 1
        c["a"] += odd == (not s2h)
        c["ac"] += odd == (pow(h % p, (p - 1) // 2, p) != 1)
        if odd:
            c["odd"] += 1

            def sign(z, r):
                return [1, r, p - 1, p - r].index(pow(z % p, (p - 1) // 4, p)) < 2

            c["b"] += (M % 4 == 1) == sign(h, i)
            c["bi"] += (M % 4 == 1) == sign(h, p - i)
            c["bh"] += (M % 4 == 1) == sign(-h, i)
        cert = True
        if s2h:
            c["lvl"] += 1
            q4 = 1 if pow((h + v) % p, (p - 1) // 4, p) == 1 else -1
            two = M != 0 and M % 4 == 2
            c["t"] += two == (q4 * jacobi(2, abs(h - v)) == -1)
            c["tc"] += two == (q4 == -1)
            cert = q4 * jacobi(2, abs(h - v)) == -1
        c["cert"] += cert
        c["nz"] += cert and M != 0
    print(f"# primes p ≡ 1 mod 12 below {args.max:,}: {c['n']}; M_p/√c₂ an integer at {c['int']}, with c₂ swapped "
          f"(control) at {c['intc']}; M_p = 0 at {c['zero']}")
    print(f"(26) M_p/√c₂ odd ⇔ (2h/p) = −1 at {c['a']} of {c['n']}; with (h/p) (control) at {c['ac']}")
    print(f"(26) M_p/√c₂ ≡ ±1 mod 4 with the sign of h^((p−1)/4) ∈ {{±1, ±i}} at {c['b']} of the {c['odd']} odd; "
          f"with −i for i (control) at {c['bi']}; with −h for h (control) at {c['bh']}")
    print(f"(26) M_p/√c₂ ≡ 2 mod 4 ⇔ ((h + v)/p)₄·(2/|h − v|) = −1 at {c['t']} of the {c['lvl']} with (2h/p) = 1; "
          f"without (2/|h − v|) (control) at {c['tc']}")
    print(f"(26) its first or third line certifies L(E^(p), 1) ≠ 0 at {c['cert']} of {c['n']}; M_p ≠ 0 at {c['nz']} "
          f"of them")


if __name__ == "__main__":
    main()
