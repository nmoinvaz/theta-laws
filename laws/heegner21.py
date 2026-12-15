"""Laws 91 and 92: the power of 2 after (70) and (71) in W(p), one-sided, by a spin.

With d, p ≡ 1 mod 4, π_𝔭 and W(p) as in (58), f with three roots mod p, and L, σ, 𝔓, ϖ and the spin as in (65), let
G_d be the quartic of (70) and g that of (64). There are signs ν''_d and μ''_d of ϖ mod 4 such that

    (91) d = 11, 19, 67, π_𝔭³ ≡ 1 mod 4, G_d with four roots:           32 | W(p) wherever (σϖ/𝔓) = ν''_d(ϖ)
    (92) d = 43, 163, π_𝔭³ ≡ −1 mod 4, g and G_d with four roots:      64 | W(p) wherever (σϖ/𝔓) = μ''_d(ϖ)

There, 16 | W by (70) and 32 | W by (71). The signs are fitted below --fit, over all eight generators of 𝔓, by the
primes with W ≡ 16 mod 32 in (91) and W ≡ 32 mod 64 in (92), which force ν''_d or μ''_d = −(σϖ/𝔓); all primes from
--fit to --max are predicted.

The script computes W(p) as heegner15.py does, and the generators of 𝔓 and their spins by heegner20.py.

Controls: the spin alone; and where the spin differs from ν''_d or μ''_d, the share with 32 | W or 64 | W.

usage: uv run --with numpy --with sympy --with cypari2 python laws/heegner21.py [--max 300000] [--fit 100000] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import cypari2

import heegner15
import heegner20
from heegner import CURVES, eta2, isprime
from heegner11 import nroots, quartic
from heegner12 import legendre
from heegner16 import lval

FIELDS = (11, 19, 67, 43, 163)


def job(job):
    d, p, r = job
    W = round((d * p) ** 0.25 * abs(lval(d, [p], [r], 1)) / (math.pi * eta2(d)))
    return d, p, W, heegner20.gens(d, p, r)


def v2(n):
    return 99 if n == 0 else (n & -n).bit_length() - 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=300000)
    ap.add_argument("--fit", type=int, default=100000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    pari = cypari2.Pari()
    jobs = []
    for d in FIELDS:
        c = (d + 1) // 4
        _, c4, c6 = CURVES[d]
        G = heegner15.quartics(pari, d)[0]
        g = quartic(pari, d)[0]
        for p in range(5, args.max, 4):
            if p == d or not isprime(p) or legendre(-d, p) != 1:
                continue
            if len(pari.polrootsmod(pari(f"x^3 - 27*{c4}*x - 54*{c6}"), p)) != 3 or nroots(G, p) != 4:
                continue
            r = min(int(pari.lift(x)) for x in pari.polrootsmod(pari(f"x^2 - x + {c}"), p))
            A, B = (int(x) for x in pari(f"qfbsolve(Qfb(1, 1, {c}), {p})"))
            if (A + B * r) % p:
                A, B = A + B, -B
            s = legendre(A + B * (d + 1) // 2, d)
            cube = heegner20.cube(d, (s * A, s * B))
            if d in (11, 19, 67) and cube == 1 or d in (43, 163) and cube == -1 and nroots(g, p) == 4:
                jobs.append((d, p, r))
    jobs.sort(key=lambda j: -j[1])
    with multiprocessing.Pool(args.jobs, initializer=heegner20.init) as pool:
        rows = pool.map(job, jobs, chunksize=4)
    print(f"# p < {args.max:,}, p ≡ 1 mod 4 split in K, f with three roots, G_d with four; signs fitted below "
          f"{args.fit:,}")
    for d in FIELDS:
        low = 4 if d in (11, 19, 67) else 5                              # the v₂ just above (70) or (71)
        rs = [x for x in rows if x[0] == d]
        tab, clash = {}, 0
        for _, p, W, gs in rs:
            if p < args.fit and W and v2(W) == low:
                for _, k4, s in gs:
                    clash += tab.setdefault(k4, -s) != -s
        c = Counter()
        for _, p, W, gs in rs:
            if p < args.fit:
                continue
            c["n"] += 1
            c["floor"] += W % 2 ** low == 0
            _, k4, s = gs[0]
            if k4 not in tab:
                c["unseen"] += 1
            elif s == tab[k4]:
                c["match"] += 1
                c["match, more"] += W % 2 ** (low + 1) == 0
            else:
                c["differ"] += 1
                c["differ, more"] += W % 2 ** (low + 1) == 0
            c["alone"] += s == 1
            c["alone, more"] += s == 1 and W % 2 ** (low + 1) == 0
        name, sign = ("(91)", "ν''") if d in (11, 19, 67) else ("(92)", "μ''")
        print(f"{name} d = {d}: {len(rs)} p, {sign}_{d} on {len(tab)} classes mod 4, {clash} generators against in the "
              f"fit; from {args.fit:,}, {c['n']} p, {2 ** low} | W at {c['floor']}; the spin equals {sign}_{d} at "
              f"{c['match']}, {2 ** (low + 1)} | W at {c['match, more']} of them; where it differs at "
              f"{c['differ, more']} of {c['differ']}; unseen {c['unseen']}; control, the spin alone "
              f"{c['alone, more']} of {c['alone']}")


if __name__ == "__main__":
    main()
