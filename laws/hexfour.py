"""Laws 30 and 31 at products of four primes whose counts do not vanish.

Below 70,000 the only product of four primes ≡ 1 mod 3 with n ≡ 1 mod 4 has J(n) = 2K(n), so (30) is checked there
only at a zero. This script takes the smallest products of four primes ≡ 1 mod 3 with J(n) ≠ 2K(n) at n ≡ 1 mod 4,
and with I(2n) ≠ J(2n) at n ≡ 3 mod 4, and checks (30) or (31) at each of their 16 roots b, with the tallies of
hexcomposite.py and hexodd.py.

usage: uv run --with numpy --with mpmath python laws/hexfour.py [--max 400000] [--each 3]
"""

import argparse
import itertools
import math

import hexcomposite
import hexodd
from common import isprime
from hexsign_count import count


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=400000)
    ap.add_argument("--each", type=int, default=3)
    args = ap.parse_args()
    ps = [p for p in range(7, args.max // (7 * 13 * 19) + 1, 6) if isprime(p)]
    c30, c31 = [], []
    for t in itertools.combinations(ps, 4):
        n = math.prod(t)
        if n < args.max and n % 4 == 1 and count(n, 4, 9) != 2 * count(n, 9, 16):
            c30.append((n, t))
        if n < args.max and n % 4 == 3 and count(2 * n, 1, 36) != count(2 * n, 4, 9):
            c31.append((n, t))
    print(f"# products n < {args.max:,} of four primes ≡ 1 mod 3 with nonzero counts: {len(c30)} at n ≡ 1 mod 4, "
          f"{len(c31)} at n ≡ 3 mod 4; the smallest {args.each} of each")
    for n, t in sorted(c30)[:args.each]:
        c = hexcomposite.check(list(t))
        print(f"(30) n = {n:,} = {'·'.join(map(str, t))}: first line at {c['l1']} of {c['rows']} b, second at "
              f"{c['l2']}; controls {c['c1s']}, {c['c1i']}, {c['c2f']}, {c['c2i']}, {c['c2h']}")
    for n, t in sorted(c31)[:args.each]:
        c = hexodd.check(list(t))
        print(f"(31) n = {n:,} = {'·'.join(map(str, t))}: at {c['law']} of {c['rows']} b; controls {c['cv']}, "
              f"{c['cown']}, {c['cf']}")


if __name__ == "__main__":
    main()
