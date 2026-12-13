"""Law 54: the power of 2 in U(p) of (53), from the 2-division cubic of E.

With d, E, p, 𝔭, φ and U(p) = p^¼ |L(φ, 1)| / (π |η(z_d)|²) as in (53), let f(u) = u³ − 27 c₄ u − 54 c₆, the
2-division cubic of E. Mod p it has no root or three, and t_𝔭 = 1 + #roots ∈ {1, 4} is the Tamagawa number at 𝔭 of
the twist E_γ of (53). Then

    (54) at d = 11, 19, 67:   U(p) ≡ 2 (mod 4) if f has no root mod p,   4 | U(p) if it has three
         at d = 43, 163:      4 | U(p)
         at d = 7:            U(p) is odd

So L(φ, 1) ≠ 0 wherever f has no root mod p at d = 11, 19, 67, and every zero of (53) there lies where it has three.
By the BSD line of (53), U(p)² = 4 t_𝔭 Ш/|E_γ(K)_tors|², Ш is odd where t_𝔭 = 1 at d = 11, 19, 67 and even
where t_𝔭 = 1 at d = 43, 163. f has three roots mod p exactly where 𝔭 splits in K(E[2]), the ray class field of K
mod 2, that is, where its generator is ≡ ±1 mod 2.

The script computes U(p) as heegner.py does, at one prime over each p below --max.

Control: the cubic of another field's curve, d → the next of 11, 19, 67, in place of f.

usage: uv run --with numpy python laws/heegner2.py [--max 20000] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

from heegner import CURVES, eta2, lval, primes

NEXT = {11: 19, 19: 67, 67: 11}


def roots(d, p):
    """the number of roots mod p of the 2-division cubic u³ − 27 c₄ u − 54 c₆ of the curve of field d"""
    _, c4, c6 = CURVES[d]
    a, b = -27 * c4 % p, -54 * c6 % p
    return sum(1 for u in range(p) if (u * u * u + a * u + b) % p == 0)


def tally(job):
    d, p = job
    r = next(x for x in range(p) if (x * x - x + (d + 1) // 4) % p == 0)
    U = round(p ** 0.25 * abs(lval(d, p, r)[0]) / (math.pi * eta2(d)))
    nr = roots(d, p)
    c = Counter()
    c["n"] += 1
    c["roots", nr] += 1
    lev = "zero" if U == 0 else ("odd" if U % 2 else ("2 mod 4" if U % 4 == 2 else "0 mod 4"))
    c[nr, lev] += 1
    if d in NEXT:
        c["ctrl"] += (lev == "2 mod 4") == (roots(NEXT[d], p) == 0)
    return d, c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    jobs = sorted(((d, p) for d in CURVES for p in primes(d, args.max)), key=lambda j: -j[1])
    with multiprocessing.Pool(args.jobs) as pool:
        parts = pool.map(tally, jobs, chunksize=4)
    print(f"# primes p ≡ 3 mod 4 split in Q(√−d) below {args.max:,}; U(p) as in (53), f the 2-division cubic of E")
    for d in CURVES:
        c = sum((x for dd, x in parts if dd == d), Counter())
        n = c["n"]
        none, three = c["roots", 0], c["roots", 3]
        other = n - none - three
        cls = lambda nr: ", ".join(f"{lev} at {c[nr, lev]}" for lev in ("odd", "2 mod 4", "0 mod 4", "zero")  # noqa: E731
                                   if c[nr, lev])
        line = f"(54) d = {d}: {n} p; f has no root at {none} ({cls(0)}), three at {three} ({cls(3)})"
        if other:
            line += f", one at {other} ({cls(1)})"
        if d in NEXT:
            line += (f"; U ≡ 2 mod 4 exactly where the cubic of d = {NEXT[d]} has no root (control) at {c['ctrl']} "
                     f"of {n}")
        print(line)


if __name__ == "__main__":
    main()
