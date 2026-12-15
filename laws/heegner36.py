"""Laws 126–127: the quartic twists of y² = x³ − x over K = Q(i), their floor by the (1 + i)-Selmer group and their
phase.

Notation as in qtwist.py: D = i^m (1 + i)^n Π π_j^(e_j) with m, n ∈ {0, 1, 2, 3}, e_j ∈ {1, 2, 3} and π_j distinct
primary primes, split or inert, E_D: y² = x³ + Dx, ψ_D its character, V_D = N(D)^(1/8) L(ψ_D, 1)/Ω and W the root
number of ψ_D. Let σ = dim Sel_(1+i)(E_D/K), t_j = 2 where e_j = 2 and D/π_j² is a square mod π_j and t_j = 1 else,
c₂ the Tamagawa number at 1 + i, k the valuation at 1 + i of the change to a minimal model, a = 1 + [−D ∈ K*²], and

    f = Σ t_j + log₂ c₂ + k − 2a.

Then |V_D|² = 2^v o² with o an odd rational, and

    (126)  v ≥ f + 2⌊σ/2⌋,  v − f is even,  and  v = f  ⟺  σ = 1
    (127)  W² = (−1)^(f+1) D/|D|,  so  (L(ψ_D, 1)/Ω)⁴ D̄ = (−1)^(f+1) |V_D|⁴

The script computes V_D and W at every D over one prime, both conjugates of each split p < --max and the inert
q < --qmax, and over random pairs and triples of primes with N(π₁π₂) ≤ --norm2 and N(π₁π₂π₃) ≤ --norm3, both
conjugates of a split p allowed, at all 16 units and every choice of exponents. It checks the character against
point counts at a sample, and that |V_D|² is 2^v times an odd square.

Controls: (126) without the torsion term 2a, without log₂ c₂ + k, and with one power of 4 per dimension,
2(σ − 1) for 2⌊σ/2⌋; equality with σ from the conditions at the π_j alone. (127) with (−1)^f, and with D̄ for D.

usage: uv run --with numpy --with cypari2 python laws/heegner36.py [--max 20000] [--qmax 300] [--pairs 600]
       [--norm2 400000] [--triples 150] [--norm3 4000000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
import random
from collections import Counter
from fractions import Fraction

import qtwist as Q
from common import isprime

UNITS = [(m, n) for m in range(4) for n in range(4)]


def make(p, cj):
    return Q.Split(p, cj) if p % 4 == 1 else Q.Inert(p)


def v2(x):
    v = 0
    while x % 2 == 0:
        x //= 2
        v += 1
    return v, x


def init(img, loc):
    Q.IMG.update(img)
    Q.LOC2.update(loc)


def job(arg):
    plist, check = arg
    primes = [make(p, cj) for p, cj in plist]
    G = Q.grid_for(primes)
    c = Counter()
    for es in itertools.product((1, 2, 3), repeat=len(primes)):
        for m, n in UNITS:
            D = Q.Dval(primes, list(es), m, n)
            V, W, err, cond = Q.value(G, primes, list(es), m, n)
            if check:
                bad, cnt = Q.traces(primes, list(es), m, n)
                c["trace bad"] += bad
                c["traces"] += cnt
            sig, tam = Q.selmer(primes, list(es), D)
            sig0, _ = Q.selmer(primes, list(es), D, skip2=True)
            lc2, k = Q.local2(D)
            a = 1 + Q.is_square((-D[0], -D[1]))
            f = sum(tam) + lc2 + k - 2 * a
            c["n"] += 1
            c["err"] = max(c["err"], err)
            x = abs(V) ** 2
            zero = x < 1e-8
            if not zero:
                q = Fraction(x).limit_denominator(1000)
                c["qerr"] = max(c["qerr"], abs(float(q) - x) / x)
                (vn, on), (vd, od) = v2(q.numerator), v2(q.denominator)
                v = vn - vd
                c["odd square"] += Q.is_square((on, 0)) and Q.is_square((od, 0))
            r = len(primes)
            lo = 2 * (sig // 2)
            ok = zero and sig > 1 or not zero and v >= f + lo and (v - f) % 2 == 0 and (v == f) == (sig == 1)
            c[r, "ok"] += ok
            c[r, "n"] += 1
            c[r, "s1"] += sig == 1
            c[r, "hi"] += sig > 1
            c[r, "att"] += sig > 1 and not zero and v == f + lo
            c[r, "z"] += zero
            c[r, "no a"] += zero or v >= f + 2 * a + lo
            c[r, "no 2-adic"] += zero or v >= f - lc2 - k + lo and (v == f - lc2 - k) == (sig == 1)
            c[r, "per dim"] += zero or v >= f + 2 * (sig - 1)
            c[r, "no 2"] += not zero and (v == f) == (sig0 == 1) or zero and sig0 > 1
            unit = complex(*D) / abs(complex(*D))
            c[r, "W"] += abs(W * W - (-1) ** (f + 1) * unit) < 1e-6
            c[r, "W (-1)^f"] += abs(W * W - (-1) ** f * unit) < 1e-6
            c[r, "W conj"] += abs(W * W - (-1) ** (f + 1) * unit.conjugate()) < 1e-6
            if not zero:
                L4 = (V / abs(complex(*D)) ** 0.25) ** 4 * complex(*D).conjugate()
                c[r, "L4"] += abs(L4 - (-1) ** (f + 1) * x * x) < 1e-6 * x * x
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--qmax", type=int, default=300)
    ap.add_argument("--pairs", type=int, default=600)
    ap.add_argument("--norm2", type=int, default=400000)
    ap.add_argument("--triples", type=int, default=150)
    ap.add_argument("--norm3", type=int, default=4000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    work = [([(p, cj)], 100 < p < 400) for p in range(5, args.max, 4) if isprime(p) for cj in (False, True)]
    work += [([(q, False)], q < 60) for q in range(3, args.qmax, 4) if isprime(q)]
    ideals = sorted([(p, p, cj) for p in range(5, args.norm3 // 25, 4) if isprime(p) for cj in (False, True)]
                    + [(q * q, q, False) for q in range(3, math.isqrt(args.norm3 // 25) + 1, 4) if isprime(q)])
    rng = random.Random(126)
    for r, count, top in ((2, args.pairs, args.norm2), (3, args.triples, args.norm3)):
        sets = []

        def grow(start, chosen, N):
            if len(chosen) == r:
                sets.append(chosen)
                return
            for k in range(start, len(ideals)):
                if N * ideals[k][0] ** (r - len(chosen)) > top:
                    break
                grow(k + 1, chosen + [ideals[k][1:]], N * ideals[k][0])
        grow(0, [], 1)
        work += [(s_, k < 10) for k, s_ in enumerate(rng.sample(sets, min(count, len(sets))))]
    work.sort(key=lambda w: -len(w[0]))
    total = Counter()
    with multiprocessing.Pool(args.jobs) as pool:
        img = dict(pool.map(Q.image2_key, Q.KEYS2, chunksize=8))
        loc = dict(pool.map(Q.local2_key, Q.KEYS2, chunksize=32))
    print(f"# the local image at 1 + i is a group of order 4 at all {len(img)} classes of D mod fourth powers")
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(img, loc)) as pool:
        for c in pool.imap_unordered(job, work, chunksize=4):
            for k, v in c.items():
                if k in ("err", "qerr"):
                    total[k] = max(total[k], v)
                else:
                    total[k] += v
    print(f"# {total['n']} values: the functional equation within {total['err']:.1e}, |V|² within "
          f"{total['qerr']:.1e} of a rational, 2^v times an odd square at {total['odd square']} of the "
          f"{total['n'] - sum(total[r, 'z'] for r in (1, 2, 3))} nonzero; character against point counts at "
          f"{total['traces'] - total['trace bad']} of {total['traces']} traces")
    for r in (1, 2, 3):
        print(f"(126) {r} prime{'s' if r > 1 else ''}: {total[r, 'ok']} of {total[r, 'n']}, σ = 1 at "
              f"{total[r, 's1']}, σ > 1 at {total[r, 'hi']}, attained there {total[r, 'att']}, zeros {total[r, 'z']}; "
              f"controls, 2a dropped {total[r, 'no a']}, log₂ c₂ + k dropped {total[r, 'no 2-adic']}, 2(σ − 1) "
              f"{total[r, 'per dim']}, σ without 2 {total[r, 'no 2']}")
        print(f"(127) {r} prime{'s' if r > 1 else ''}: W² {total[r, 'W']} of {total[r, 'n']}, the fourth power "
              f"{total[r, 'L4']} of {total[r, 'n'] - total[r, 'z']}; controls, (−1)^f {total[r, 'W (-1)^f']}, D̄ "
              f"{total[r, 'W conj']}")


if __name__ == "__main__":
    main()
