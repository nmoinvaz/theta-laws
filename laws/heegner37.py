"""Laws 128–130: the sextic twists of y² = x³ + 1 over K = Q(√−3), their floors at 3 and 2 and their phase.

Notation as in stwist.py: D = ω^k 2^a √−3^b Π π_j^(e_j) with k, a, b ∈ {0, …, 5}, e_j ∈ {1, …, 5} and π_j distinct
primary primes, split or inert, E_D: y² = x³ + D, ψ_D its character, V_D = N(D)^(1/12) L(ψ_D, 1)/Ω and W the root
number of ψ_D. Let c_v be the Tamagawa numbers of E_D/K, T = |E_D(K)_tors|, and u the scaling to a minimal model at
2 and √−3. With v_ℓ the ℓ-adic valuation of |V_D|²,

    f₃ = Σ v₃(c_v) − 2 v₃(T) + v₃(N u) − 1,    f₂ = Σ v₂(c_v) − 2 v₂(T) + v₂(N u),

    (128)  v₃ ≥ f₃  and  v₃ ≡ f₃ mod 2
    (129)  v₂ ≥ f₂  and  v₂ ≡ f₂ mod 2
    (130)  W³ = (−1)^(f₃) D/|D|,  so  (L(ψ_D, 1)/Ω)⁶ D̄ = (−1)^(f₃) |V_D|⁶

The script computes V_D and W at every D over one prime, both conjugates of each split p < --max and the inert
q < --qmax, and over random pairs and triples of primes with N(π₁π₂) ≤ --norm2 and N(π₁π₂π₃) ≤ --norm3, at every
choice of exponents and --kab2 and --kab3 random (k, a, b) for each. It checks the character against point counts at
a sample, and that |V_D|² T² is 2^(v₂) 3^(v₃) times a square integer prime to 6.

Controls: (128) and (129) with 2 v_ℓ(N u) for v_ℓ(N u) and without the torsion; (128) without the Tamagawa numbers,
and (129) with 2 Σ v₂(c_v), as Σ v₂(c_v) is always even; (130) with (−1)^(f₃ + 1), with (−1)^(f₂), and with D̄ for D.

usage: uv run --with numpy --with cypari2 python laws/heegner37.py [--max 600] [--qmax 100] [--pairs 300]
       [--norm2 20000] [--kab2 6] [--triples 100] [--norm3 300000] [--kab3 2] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
import random
from collections import Counter
from fractions import Fraction

import stwist as S
from common import isprime

PARI = None
KAB = [(k, a, b) for k in range(6) for a in range(6) for b in range(6)]


def init(reps):
    global PARI
    S.REPS = reps
    import cypari2
    pari = cypari2.Pari()
    K = pari("nfinit(y^2 - y + 1)")
    PARI = (pari, K, pari.idealprimedec(K, 2)[0], pari.idealprimedec(K, 3)[0])


def vp(x, p):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def local(D, primes):
    """(Σ v₂(c_v), Σ v₃(c_v), v₂(N u), v₃(N u), T)"""
    pari, K, P2, P3 = PARI
    E = pari.ellinit([0, 0, 0, 0, pari(f"{D[0]} + ({D[1]})*y")], K)
    t2 = t3 = 0
    prs = [(P2, 0), (P3, 1)]
    for P in primes:
        pi = pari(f"{P.pi[0]} + ({P.pi[1]})*y")
        prs.append(([q for q in pari.idealprimedec(K, P.p) if pari.nfeltval(K, pi, q) > 0][0], None))
    uv = [0, 0]
    for pr, which in prs:
        f, kod, urst, c = pari.elllocalred(E, pr)
        t2 += vp(int(c), 2)
        t3 += vp(int(c), 3)
        if which is not None:
            uv[which] = int(pari.nfeltval(K, urst[0], pr)) * (2 if which == 0 else 1)   # N(2) = 4, N(√−3) = 3
    return t2, t3, uv[0], uv[1], int(pari.elltors(E)[0])


def job(arg):
    plist, kab, check = arg
    primes = [S.Inert(p) if cj is None else S.Split(p, cj) for p, cj in plist]
    F = S.Fit(primes)
    c = Counter()
    r = len(primes)
    for es in itertools.product(range(1, 6), repeat=r):
        rng = random.Random(f"{plist} {es}")
        for k, a, b in (KAB if kab is None else rng.sample(KAB, kab)):
            D, V, W, err, nn, T = S.value(F, primes, list(es), k, a, b)
            if check:
                bad, cnt = S.traces(D, primes, list(es), T)
                c["trace bad"] += bad
                c["traces"] += cnt
            c2, c3, u2, u3, tors = local(D, primes)
            f3 = c3 - 2 * vp(tors, 3) + u3 - 1
            f2 = c2 - 2 * vp(tors, 2) + u2
            c["n"] += 1
            c["err"] = max(c["err"], err)
            x = abs(V) ** 2
            zero = x < 1e-8
            unit = S.cx(D) / abs(S.cx(D))
            c[r, "n"] += 1
            c[r, "z"] += zero
            c[r, "W"] += abs(W ** 3 - (-1) ** f3 * unit) < 1e-6
            c[r, "W f3+1"] += abs(W ** 3 + (-1) ** f3 * unit) < 1e-6
            c[r, "W f2"] += abs(W ** 3 - (-1) ** f2 * unit) < 1e-6
            c[r, "W conj"] += abs(W ** 3 - (-1) ** f3 * unit.conjugate()) < 1e-6
            if zero:
                continue
            q = Fraction(x).limit_denominator(10 ** 6)
            c["qerr"] = max(c["qerr"], abs(float(q) - x) / x)
            v2 = vp(q.numerator, 2) - vp(q.denominator, 2)
            v3 = vp(q.numerator, 3) - vp(q.denominator, 3)
            s = q * tors * tors / Fraction(2) ** v2 / Fraction(3) ** v3
            c["square"] += s.denominator == 1 and math.isqrt(s.numerator) ** 2 == s.numerator
            c[r, "nz"] += 1
            c[r, "3"] += v3 >= f3 and (v3 - f3) % 2 == 0
            c[r, "3 eq"] += v3 == f3
            c[r, "3 2u"] += v3 >= f3 + u3 and (v3 - f3 - u3) % 2 == 0
            c[r, "3 no c"] += v3 >= f3 - c3 and (v3 - f3 + c3) % 2 == 0
            c[r, "3 no T"] += v3 >= f3 + 2 * vp(tors, 3)
            c[r, "2"] += v2 >= f2 and (v2 - f2) % 2 == 0
            c[r, "2 eq"] += v2 == f2
            c[r, "2 2u"] += v2 >= f2 + u2 and (v2 - f2 - u2) % 2 == 0
            c[r, "2 2c"] += v2 >= f2 + c2 and (v2 - f2 - c2) % 2 == 0
            c[r, "2 no T"] += v2 >= f2 + 2 * vp(tors, 2)
            L6 = (V / abs(S.cx(D)) ** (1 / 6)) ** 6 * S.cx(D).conjugate()                 # (L/Ω)⁶ D̄
            c[r, "L6"] += abs(L6 - (-1) ** f3 * x ** 3) < 1e-6 * x ** 3
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=600)
    ap.add_argument("--qmax", type=int, default=100)
    ap.add_argument("--pairs", type=int, default=300)
    ap.add_argument("--norm2", type=int, default=20000)
    ap.add_argument("--kab2", type=int, default=6)
    ap.add_argument("--triples", type=int, default=100)
    ap.add_argument("--norm3", type=int, default=300000)
    ap.add_argument("--kab3", type=int, default=2)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    reps = S.reps()
    work = [([(p, cj)], None, p < 60) for p in range(7, args.max, 6) if isprime(p) for cj in (False, True)]
    work += [([(q, None)], None, q < 30) for q in range(5, args.qmax, 6) if isprime(q)]
    ideals = sorted([(p, p, cj) for p in range(7, args.norm3 // 49, 6) if isprime(p) for cj in (False, True)]
                    + [(q * q, q, None) for q in range(5, math.isqrt(args.norm3 // 49) + 1, 6) if isprime(q)])
    rng = random.Random(128)
    for r, count, top, kab in ((2, args.pairs, args.norm2, args.kab2), (3, args.triples, args.norm3, args.kab3)):
        sets = []

        def grow(start, chosen, N):
            if len(chosen) == r:
                sets.append(chosen)
                return
            for j in range(start, len(ideals)):
                if N * ideals[j][0] ** (r - len(chosen)) > top:
                    break
                grow(j + 1, chosen + [ideals[j][1:]], N * ideals[j][0])
        grow(0, [], 1)
        work += [(s_, kab, j < 3) for j, s_ in enumerate(rng.sample(sets, min(count, len(sets))))]
    work.sort(key=lambda w: -len(w[0]))
    total = Counter()
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(reps,)) as pool:
        for c in pool.imap_unordered(job, work, chunksize=2):
            for k, v in c.items():
                if k in ("err", "qerr"):
                    total[k] = max(total[k], v)
                else:
                    total[k] += v
    nz = sum(total[r, "nz"] for r in (1, 2, 3))
    print(f"# {total['n']} values: the functional equation within {total['err']:.1e}, |V|² within {total['qerr']:.1e} "
          f"of a rational, |V|² T² is 2^(v₂) 3^(v₃) times a square integer prime to 6 at {total['square']} of the {nz} "
          f"nonzero; character against point counts at {total['traces'] - total['trace bad']} of {total['traces']} "
          f"traces")
    for r in (1, 2, 3):
        name = f"{r} prime{'s' if r > 1 else ''}"
        print(f"(128) {name}: {total[r, '3']} of {total[r, 'nz']} nonzero, at the floor {total[r, '3 eq']}; "
              f"controls, 2 v₃(N u) {total[r, '3 2u']}, Tamagawa dropped {total[r, '3 no c']}, torsion dropped "
              f"{total[r, '3 no T']}")
        print(f"(129) {name}: {total[r, '2']} of {total[r, 'nz']} nonzero, at the floor {total[r, '2 eq']}; "
              f"controls, 2 v₂(N u) {total[r, '2 2u']}, 2 Σ v₂(c_v) {total[r, '2 2c']}, torsion dropped "
              f"{total[r, '2 no T']}")
        print(f"(130) {name}: W³ {total[r, 'W']} of {total[r, 'n']}, zeros {total[r, 'z']}, the sixth power "
              f"{total[r, 'L6']} of {total[r, 'nz']}; controls, (−1)^(f₃ + 1) {total[r, 'W f3+1']}, (−1)^(f₂) "
              f"{total[r, 'W f2']}, D̄ {total[r, 'W conj']}")


if __name__ == "__main__":
    main()
