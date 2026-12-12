"""The symbols ν_p of (30) as power residue symbols in Q(ζ₁₂).

Let p ≡ 1 mod 6 be prime, q = (h + v√−3) a prime over p with h ≡ 1 mod 3, and 𝔓 a prime of Q(ζ₁₂) over q. Put
x − iy = h + v − 2iv, so x + yω = h + v√−3 with y = 2v. Then

    ν_p = i^((p−1)/6)·(√3·(x − iy)/𝔓)₂     at p ≡ 1 mod 12, where 𝔓 has degree 1 and i ≡ i_p mod 𝔓
    ν_p = (−1)^((v+1)/2)·((x − iy)/𝔓)₄     at p ≡ 7 mod 12, where 𝔓 = q has degree 2 and residue field F_p[i]

At p ≡ 1 mod 12 the line holds for either root i mod p, with ν_p read with that root for i_p. At p ≡ 7 mod 12 the
quadratic symbol of x − iy is the same at every q, so the quartic one carries ν_p.

The script checks both lines at every prime p < --max, at both q over p.

Controls: at p ≡ 1 mod 12 without √3; at p ≡ 7 mod 12 without (−1)^((v+1)/2), and with the quadratic symbol in
place of the quartic one times i.

usage: uv run --with numpy --with mpmath python laws/hexnu.py [--max 1000000]
"""

import argparse
from collections import Counter

from common import isprime
from hexagon import prime_over
from hexcomposite import nu
from hexsign import bval
from hexsign_count import leg
from hexsign_twist import hv_of


def mul(u, w, p):
    """(a + bi)(c + di) in F_p[i]"""
    return (u[0] * w[0] - u[1] * w[1]) % p, (u[0] * w[1] + u[1] * w[0]) % p


def power(u, e, p):
    r = (1, 0)
    while e:
        if e & 1:
            r = mul(r, u, p)
        u = mul(u, u, p)
        e >>= 1
    return r


def unit(u, p):
    """a power of i in F_p[i] as a complex number"""
    return {(1, 0): 1, (0, 1): 1j, (p - 1, 0): -1, (0, p - 1): -1j}[u]


def nu_root(p, h, v, i):
    """ν_p at p ≡ 1 mod 12 with the root i of −1 mod p in place of i_p"""
    return leg(2, p) * leg(h + v - 2 * i * v, p) * (1 if h % 4 == 1 else -1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1000000)
    args = ap.parse_args()
    c = Counter()
    for p in range(7, args.max, 6):
        if not isprime(p):
            continue
        for b in (bval(p), 4 * p * p - bval(p)):
            h, v = hv_of(prime_over(p, b))
            s3 = -h * pow(v, -1, p) % p                                 # √−3 mod q
            if p % 12 == 1:
                g = 2
                while pow(g, (p - 1) // 2, p) == 1:
                    g += 1
                for i in (pow(g, (p - 1) // 4, p), p - pow(g, (p - 1) // 4, p)):
                    r3 = -i * s3 % p                                    # √3 = −i·√−3
                    sym = leg(h + v - 2 * i * v, p)
                    want = nu_root(p, h, v, i)
                    sign = (-1) ** ((p - 1) // 12)                      # i^((p−1)/6)
                    c["1"] += 1
                    c["1 law"] += want == sign * leg(r3, p) * sym
                    c["1 c3"] += want == sign * sym
            else:
                u = ((h + v) % p, -2 * v % p)
                c["7"] += 1
                q4 = unit(power(u, (p * p - 1) // 4, p), p)
                s = -1 if v % 4 == 1 else 1                             # (−1)^((v+1)/2)
                want = nu(p, h, v)
                c["7 law"] += abs(want - s * q4) < 1e-9
                c["7 cs"] += abs(want - q4) < 1e-9
                c["7 c2"] += abs(want - s * 1j * unit(power(u, (p * p - 1) // 2, p), p)) < 1e-9
    print(f"# primes p < {args.max:,}, both q over p")
    print(f"ν_p = i^((p−1)/6)·(√3·(x − iy)/𝔓)₂ at p ≡ 1 mod 12: {c['1 law']:,} of {c['1']:,} (p, q, i); without √3 "
          f"(control) at {c['1 c3']:,}")
    print(f"ν_p = (−1)^((v+1)/2)·((x − iy)/𝔓)₄ at p ≡ 7 mod 12: {c['7 law']:,} of {c['7']:,} (p, q); without "
          f"(−1)^((v+1)/2) (control) at {c['7 cs']:,}; with i·(−1)^((v+1)/2)·((x − iy)/𝔓)₂ (control) at "
          f"{c['7 c2']:,}")


if __name__ == "__main__":
    main()
