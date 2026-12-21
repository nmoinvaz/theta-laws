"""Law 216: U(p) of (53) mod 4 and mod 8 where 2 is inert.

Let d = 11, 19, 43, 67 or 163 and U(p) = p^¼ |L(φ, 1)| / (π |η(z_d)|²) as in (53). Then

    (216) U(p) ≡ 0 mod 4 at d = 43 and 163, and at d = 11, 19 and 67 exactly when p = x² + dy².

Hopkins's sum is θ_{Q₀} + 2 Σ over the pairs Q, Q⁻¹, as θ_{[a,−b,c]} = θ_{[a,b,c]}. Its terms are real multiples
±c of one number, with c even by (215), so U(p) ≡ c(Λ_{Q₀}) mod 4. Λ_{Q₀} has a vector of norm 2, so it is O_K² or
the one lattice of minimum 2, whose c is 2, 2, 4, 6 and 20; and it is O_K² exactly when p = x² + dy². At d = 11 and
19, where every nonzero c is 2, also U(p) ≡ ±(2h(−p) − r(p)/2) mod 8 with r(p) the count of (215).

The script checks both at the primes below --max from the L-values of heegner.py, independent of the theta series.

Controls: x² + 3xy + 9(d + 1)/4 y², the norm form of the order of conductor 3, in place of x² + dy²; and
U(p) ≡ ±2h(−p) mod 8, without the count.

usage: uv run --with numpy python laws/hopkins_mod4.py [--max 20000] [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter

from common import isprime
from heegner import eta2, lval
from hopkins_gross import ternary
from hopkins_signs import forms

FIELDS = (11, 19, 43, 67, 163)


def represented(p, a, b, c):
    """p = a x² + b xy + c y² for some integers x, y, with a = 1"""
    for y in range(math.isqrt(4 * p // (4 * c - b * b)) + 2):
        disc = (b * y) ** 2 - 4 * (c * y * y - p)
        if disc >= 0 and math.isqrt(disc) ** 2 == disc and (math.isqrt(disc) - b * y) % 2 == 0:
            return True
    return False


def job(args):
    d, p = args
    try:
        t = next(x for x in range(1, 4 * p, 2) if (x * x + d) % (4 * p) == 0)
        r = next(x for x in range(p) if (x * x - x + (d + 1) // 4) % p == 0 and (2 * x - 1 + t) % p == 0)
        L, err = lval(d, p, r)
        u = p ** 0.25 * abs(L) / (math.pi * eta2(d))
        U = round(u)
        assert abs(u - U) < 1e-4, (d, p, u)
        h = len(forms(-p)) if d in (11, 19) else 0
        return d, U, represented(p, 1, 0, d), represented(p, 1, 3, 9 * (d + 1) // 4), h, ternary(d, p)
    except Exception as ex:
        raise RuntimeError(repr(ex)) from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()
    tasks = [(d, p) for d in FIELDS for p in range(5, args.max)
             if isprime(p) and p % 4 == 3 and p != d and pow(-d % p, (p - 1) // 2, p) == 1]
    tot = {d: Counter() for d in FIELDS}
    with multiprocessing.Pool(args.jobs) as pool:
        for d, U, rep, rep3, h, r in pool.imap_unordered(job, tasks, chunksize=8):
            c = tot[d]
            four = U % 4 == 0
            c["primes"] += 1
            c["x² + dy²"] += rep
            c["4 | U"] += four
            c["(216)"] += four == (rep or d in (43, 163))
            c["control"] += four == (rep3 or d in (43, 163))
            if d in (11, 19):
                m = (2 * h - r // 2) % 8
                c["mod 8"] += U % 8 in (m, -m % 8)
                c["mod 8 control"] += U % 8 in (2 * h % 8, -2 * h % 8)
    print(f"# primes p ≡ 3 mod 4 below {args.max:,} split in Q(√−d), U(p) from L(φ, 1)")
    for d in FIELDS:
        c = tot[d]
        line = (f"(216) d = {d}: {c['primes']:,} p, {c['x² + dy²']:,} of the form x² + dy², 4 | U at {c['4 | U']:,}; "
                f"(216) at {c['(216)']:,}, conductor 3 (control) at {c['control']:,}")
        if d in (11, 19):
            line += f"; mod 8 at {c['mod 8']:,}, without the count (control) at {c['mod 8 control']:,}"
        print(line)


if __name__ == "__main__":
    main()
