"""Law 229: the ambiguous classes in Hopkins's sum at a conductor of several primes.

K = Q(√−d), d = 7, 11, 19, 43, 67, 163, z = (1 + √−d)/2. Let p_1, …, p_n be distinct primes split in K, n ≥ 2, with
N = p_1 ⋯ p_n ≡ 3 mod 4, 𝔭_i = (p_i, z − r_i), 𝔑 = 𝔭_1 ⋯ 𝔭_n and φ((β)) = (β/𝔑) β. Let t be odd with t ≡ 2r_i − 1 mod
p_i, τ = (−t + √−d)/(2N), and θ_Q(τ) over the classes of discriminant −N, as in (226). For N = mn with m ≡ 3 mod 4,
let A_m = [m, m, (m + n)/4], 𝔪 and 𝔫 the parts of 𝔑 over m and n, and π_𝔪 a generator of 𝔪. Then

    (229) θ_{A_m}(τ) = κ_m (π̄_𝔪/𝔫) c(Λ_{A_m})/c(Λ_{Q₀}) · θ_{Q₀}(τ),    κ_m = −1 if 2 is inert and π_𝔪 ≡ 1 mod 2, else 1

where θ_{Q₀}(τ) ≠ 0. The symbol does not depend on the generator, as (−1/𝔫) = (−1/n) = 1. Where 2 is inert,
c(Λ_{A_m}) = 0 exactly where π̄_𝔪 π_𝔫 ≡ 1 mod 2, and it is c₂ otherwise. At n = 2 this is (227).

Only the 2^(n−1) ambiguous classes are computed. Controls: (π_𝔪/𝔫) for (π̄_𝔪/𝔫); κ_m = 1; π_𝔪 π_𝔫 for π̄_𝔪 π_𝔫 in
the zero rule. The rule was fit at three primes below 400,000; the counts split there.

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_genus.py [--max 3000000] [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter

from common import isprime
from heegner3 import eta2
from hopkins_dp import theta

FIELDS = (7, 11, 19, 43, 67, 163)
FIT = 400000
C = {7: 1, 11: 2, 19: 2, 43: 4, 67: 6, 163: 20}


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def mul(x, y, c0):
    """(u + vz)(u′ + v′z), z² = z − c₀"""
    return (x[0] * y[0] - c0 * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])


def conj(x):
    return (x[0] + x[1], -x[1])


def one_mod_2(x):
    return x[1] % 2 == 0


def job(args):
    d, ps = args
    try:
        import cypari2
        pari = cypari2.Pari()
        pari.allocatemem(200 * 10**6, silent=True)
        c0 = (d + 1) // 4
        n = len(ps)
        N = math.prod(ps)
        rs, gens = [], []
        for p in ps:
            u, v = (int(x) for x in pari.qfbsolve(pari.Qfb(1, 1, c0), p))
            r = next(x for x in range(p) if (x * x - x + c0) % p == 0)
            if (u + v * r) % p:
                u, v = conj((u, v))
            assert (u + v * r) % p == 0 and u * u + u * v + c0 * v * v == p
            rs.append(r)
            gens.append((u, v))
        t = int(pari.lift(pari.chinese([pari.Mod(2 * r - 1, p) for p, r in zip(ps, rs)] + [pari.Mod(1, 2)])))
        assert (t * t + d) % (4 * N) == 0
        tau = (-t + 1j * math.sqrt(d)) / (2 * N)
        unit = N ** 0.25 * eta2(d)
        th0 = theta((1, 1, (1 + N) // 4), tau, N)
        cq0 = abs(th0) / unit
        o = Counter(cases=1)
        piN = (1, 0)
        for g in gens:
            piN = mul(piN, g, c0)
        o["c in {0, c}"] += min(abs(cq0 - x) for x in (0, C[d])) < 1e-6
        if d != 7:
            o["zero Q0"] += (cq0 < 1e-6) == one_mod_2(piN)
        part = f"{n} {'fit' if n == 3 and N < FIT else 'held out'}"
        for mask in range(1, 2 ** (n - 1)):
            M = [i for i in range(n) if mask >> i & 1]
            if math.prod(ps[i] for i in M) % 4 != 3:
                M = [i for i in range(n) if not mask >> i & 1]
            Nn = [i for i in range(n) if i not in M]
            m = math.prod(ps[i] for i in M)
            f = pari.qfbred(pari.Qfb(m, m, (m + N // m) // 4))
            tha = theta((int(f[0]), int(f[1]), int(f[2])), tau, N)
            ca = abs(tha) / unit
            pm, pn = (1, 0), (1, 0)
            for i in M:
                pm = mul(pm, gens[i], c0)
            for i in Nn:
                pn = mul(pn, gens[i], c0)
            o["classes"] += 1
            o["c in {0, c}"] += min(abs(ca - x) for x in (0, C[d])) < 1e-6
            if d != 7:
                o["zero"] += (ca < 1e-6) == one_mod_2(mul(conj(pm), pn, c0))
                o["zero control"] += (ca < 1e-6) == one_mod_2(mul(pm, pn, c0))
            if cq0 < 1e-6 or ca < 1e-6:
                continue
            bar = res = 1
            for i in M:
                ub, vb = conj(gens[i])
                u, v = gens[i]
                for j in Nn:
                    bar *= leg(ub + vb * rs[j], ps[j])
                    res *= leg(u + v * rs[j], ps[j])
            kap = -1 if d != 7 and one_mod_2(pm) else 1
            ratio = tha / th0
            o[f"{part} n"] += 1
            o[f"{part} (229)"] += abs(ratio - kap * bar) < 1e-6
            o["control π"] += abs(ratio - kap * res) < 1e-6
            if d != 7:
                o["control κ"] += abs(ratio - bar) < 1e-6
        return d, n, o
    except Exception as ex:
        raise RuntimeError(f"{d} {ps} {ex!r}") from None


def products(primes, n, top, start=0, acc=1):
    if n == 0:
        yield ()
        return
    for i in range(start, len(primes)):
        if acc * primes[i] ** n >= top:
            break
        for rest in products(primes, n - 1, top, i + 1, acc * primes[i]):
            yield (primes[i],) + rest


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000000)
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()
    tasks = []
    for d in FIELDS:
        sp = [p for p in range(5, args.max // 35 + 1) if p != d and isprime(p) and pow(-d % p, (p - 1) // 2, p) == 1]
        for n in range(3, 9):
            tasks += [(d, ps) for ps in products(sp, n, args.max) if math.prod(ps) % 4 == 3]
    tot = {d: Counter() for d in FIELDS}
    ns = sorted({len(ps) for _, ps in tasks})
    with multiprocessing.Pool(args.jobs) as pool:
        for d, n, o in pool.imap_unordered(job, tasks, chunksize=16):
            tot[d].update(o)
            tot[d][f"{n} cases"] += 1
    print(f"# N below {args.max:,}, a product of n ≥ 3 primes split in Q(√−d), N ≡ 3 mod 4; the ambiguous classes")
    for d in FIELDS:
        c = tot[d]
        per = "; ".join(f"n = {n}: {c[f'{n} cases']} cases, (229) at "
                        + (f"{c['3 fit (229)']} of {c['3 fit n']} below {FIT:,} and {c['3 held out (229)']} of "
                           f"{c['3 held out n']} above" if n == 3 else
                           f"{c[f'{n} held out (229)']} of {c[f'{n} held out n']}") for n in ns if c[f"{n} cases"])
        line = (f"(229) d = {d}: {c['cases']} cases, {c['classes']} ambiguous classes; c in {{0, {C[d]}}} at "
                f"{c['c in {0, c}']} of {c['cases'] + c['classes']}; {per}; (π_𝔪/𝔫) (control) at {c['control π']}")
        if d != 7:
            line += (f", κ = 1 (control) at {c['control κ']}; c(Q0) = 0 iff π_𝔑 ≡ 1 mod 2 at {c['zero Q0']}, "
                     f"c(A_m) = 0 iff π̄_𝔪π_𝔫 ≡ 1 mod 2 at {c['zero']}, with π_𝔪π_𝔫 (control) at {c['zero control']}")
        print(line)


if __name__ == "__main__":
    main()
