"""Law 232: quadratic reciprocity for the Frobenius generators of Gross's curves.

K = Q(√−d), d = 7, 11, 19, 43, 67, 163, E = A(d), whose Grössencharakter is ψ((α)) = (2a/d) α for α = (a + c√−d)/2.
For split primes p ≠ q above 3 let ψ(𝔭) and ψ(𝔮) be the generators with (2a/d) = 1, of trace a_p and a_q. Then

    (232) (ψ(𝔭)/𝔮) (ψ(𝔮)/𝔭) = (−1)^((p−1)(q−1)/4) (√−d/𝔭)^((q−1)/2) (√−d/𝔮)^((p−1)/2).

By Hilbert reciprocity both sides are bimultiplicative functions of the classes of ψ(𝔭) and ψ(𝔮) in
V = (O_K ⊗ Z_2)^×/squares, of order 8 where 2 is inert and 16 at d = 7 (proofs/psi-reciprocity.md). So (232) holds at
every pair once it holds at one pair of distinct primes for each pair of classes. The script finds the class of each
ψ(𝔭) from ψ(𝔭) mod 8, checks that every class has two primes, and checks (232) at every ordered pair below --max.

Lemma: where N𝔫 ≡ 3 mod 4, the generator π*_𝔫 of (230), normalized at 2, is (√−d/𝔫) ψ(𝔫). Hilbert reciprocity gives
(π*/√−d) = (√−d/𝔫) S(π*) with S(x) = ∏_(v | 2) (√−d, x)_v, which depends on x mod 8 only. The script finds a prime
p ≡ 3 mod 4 in every class mod 8 of normalized elements of norm ≡ 3 mod 4, and checks the lemma there.

usage: uv run --with numpy python laws/psi_reciprocity.py [--max 1000]
"""

import argparse
import itertools
from collections import Counter

from common import isprime
from heegner3 import ap, gen, roots
from hopkins_composite import star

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

        c0 = (d + 1) // 4
        want = set()
        for u, v in itertools.product(range(8), repeat=2):
            nn = u * u + u * v + c0 * v * v
            if nn % 4 == 3:
                x = star(d, u, v)
                if (x[0] % 8, x[1] % 8) == (u, v):
                    want.add((u, v))
        seen, held, cnt = set(), 0, 0
        for p, (r, u, v) in data.items():
            x = star(d, u, v)
            if p % 4 == 1:
                o["p ≡ 1"] += 1
                o["p ≡ 1 agree"] += leg(x[0] + x[1] * ((d + 1) // 2), d) == leg(2 * r - 1, p)
                continue
            seen.add((x[0] % 8, x[1] % 8))
            cnt += 1
            held += leg(x[0] + x[1] * ((d + 1) // 2), d) == leg(2 * r - 1, p)
        print(f"     lemma: {len(seen & want)} of the {len(want)} normalized classes mod 8 of norm ≡ 3 mod 4 met, "
              f"{len(seen - want)} others; (π*/√−d) = (√−d/𝔭) at {held} of {cnt} primes p ≡ 3 mod 4, and at "
              f"{o['p ≡ 1 agree']} of the {o['p ≡ 1']} primes p ≡ 1 mod 4")


if __name__ == "__main__":
    main()
