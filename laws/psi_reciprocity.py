"""Law 232: quadratic reciprocity for the Frobenius generators of Gross's curves.

K = Q(√−d), d = 7, 11, 19, 43, 67, 163, E = A(d), whose Grössencharakter is ψ((α)) = (2a/d) α for α = (a + c√−d)/2.
For split primes p ≠ q above 3 let ψ(𝔭) and ψ(𝔮) be the generators with (2a/d) = 1, of trace a_p and a_q. Then

    (232) (ψ(𝔭)/𝔮) (ψ(𝔮)/𝔭) = (−1)^((p−1)(q−1)/4) (√−d/𝔭)^((q−1)/2) (√−d/𝔮)^((p−1)/2).

By Hilbert reciprocity both sides are bimultiplicative functions of the classes of ψ(𝔭) and ψ(𝔮) in
V = (O_K ⊗ Z_2)^×/squares, of order 8 where 2 is inert and 16 at d = 7 (proofs/psi-reciprocity.md). So (232) holds at
every pair once it holds at one pair of distinct primes for each pair of classes. The script finds the class of each
ψ(𝔭) from ψ(𝔭) mod 8, checks that every class has two primes, and checks (232) at every ordered pair below --max.

usage: uv run --with numpy python laws/psi_reciprocity.py [--max 1000]
"""

import argparse
import itertools
from collections import Counter

from common import isprime
from heegner3 import ap, gen, roots

FIELDS = (7, 11, 19, 43, 67, 163)


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def mul8(x, y, c0):
    """(u + vz)(u′ + v′z) mod 8, z² = z − c₀"""
    return ((x[0] * y[0] - c0 * x[1] * y[1]) % 8, (x[0] * y[1] + x[1] * y[0] + x[1] * y[1]) % 8)


def klass(d, u, v):
    """the class of u + vz in (O_K ⊗ Z_2)^×/squares"""
    if d == 7:
        return ((u + 3 * v) % 8, (u + 6 * v) % 8)                     # z ≡ 3 and 6 mod 8 in the two embeddings
    c0 = (d + 1) // 4
    b = mul8(mul8((u, v), (u, v), c0), (u, v), c0)                   # kills the cube roots of unity
    return min(b, mul8(b, (5, 0), c0))                               # mod the squares 1 and 5


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max", type=int, default=1000)
    args = parser.parse_args()
    print(f"# split primes 3 < p < {args.max:,}; ψ(𝔭) = u + vz with (2a/d) = 1, a = 2u + v")
    for d in FIELDS:
        data = {}
        o = Counter()
        for p in range(5, args.max):
            if p == d or not isprime(p) or pow(-d % p, (p - 1) // 2, p) != 1:
                continue
            r = (-roots(d, p)[0]) % p
            u, v = gen(d, p, r)
            if leg(2 * (2 * u + v), d) != 1:
                u, v = -u, -v
            o["trace a_p"] += 2 * u + v == ap(d, p)
            data[p] = (r, u, v)
        classes = Counter(klass(d, u, v) for r, u, v in data.values())
        size = 16 if d == 7 else 8
        for p, q in itertools.permutations(data, 2):
            rp, up, vp = data[p]
            rq, uq, vq = data[q]
            lhs = leg(up + vp * rq, q) * leg(uq + vq * rp, p)
            sp, sq = leg(2 * rp - 1, p), leg(2 * rq - 1, q)
            rhs = (-1) ** ((p - 1) * (q - 1) // 4) * sp ** ((q - 1) // 2) * sq ** ((p - 1) // 2)
            o["pairs"] += 1
            o["(232)"] += lhs == rhs
            o["control"] += lhs == (-1) ** ((p - 1) * (q - 1) // 4)
        print(f"(232) d = {d}: {len(data)} primes, ψ(𝔭) of trace a_p at {o['trace a_p']}; {len(classes)} of {size} "
              f"classes of V, each at {min(classes.values())} primes or more; (232) at {o['(232)']} of {o['pairs']} "
              f"ordered pairs; without the √−d factors (control) at {o['control']}")


if __name__ == "__main__":
    main()
