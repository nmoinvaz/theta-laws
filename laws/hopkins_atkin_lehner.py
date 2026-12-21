"""Law 236: the Atkin–Lehner involutions on Hopkins's theta values, with their constants.

K = Q(√−d), d = 7, 11, 19, 43, 67, 163, ψ the Grössencharakter of A(d), κ = 1 at d = 7 and −1 where 2 is inert. Let N
be a product of distinct primes split in K, 𝔑 = ∏ 𝔭 with 𝔭 = (p, z − r_p), and n = N at N ≡ 3 mod 4, as in (226), or
n = dN at N ≡ 1 mod 4, as in (233), with τ_𝔑 the Heegner point there. For m | N let 𝔪 be the part of 𝔑 above m, 𝔫 = 𝔑/𝔪,
𝔑_m = 𝔪̄ 𝔫, A_m = [m, m, (m + n/m)/4], χ_m the genus character (Q(x, y)/m), and m* = (−1)^((m−1)/2) m. Then

    (236) θ_Q(τ_{𝔑_m}) = ε_m ψ(𝔪)/√m* · χ_m(Q) θ_{Q A_m}(τ_𝔑),    ε_m = (ψ(𝔪)/𝔫) (−κ (√−d/𝔪))^[m ≡ 3 mod 4]

for every class Q, with ψ(𝔪) = ∏ ψ(𝔭) as in (232) and √ the principal root. At n = dN the class A_d gives the pairing
of (233), θ_Q(τ_𝔑) = κ (√−d/𝔑) χ_d(Q) θ_{Q A_d}(τ_𝔑).

The rule was fit at two primes with N below 4,000. Controls: ψ(𝔪̄) for ψ(𝔪) in the symbol; ε_m without the factor at
m ≡ 3 mod 4; ψ(𝔪̄) for ψ(𝔪) in the constant.

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_atkin_lehner.py [--max2 20000]
       [--max3 60000] [--max4 300000] [--jobs 8]
"""

import argparse
import cmath
import itertools
import math
import multiprocessing
from collections import Counter

from hopkins_dn import FIELDS, conj, leg, mul, products, psi, split_primes

FIT = 4000


def chi(f, ell):
    """the genus character (m/ℓ) at a value m of f prime to ℓ"""
    a, b, c = f
    return next(leg(m, ell) for m in (a, c, a + b + c) if m % ell)


def job(args):
    d, ps, rs, gs = args
    try:
        import cypari2
        from heegner3 import eta2
        from hopkins_dp import theta
        from hopkins_signs import forms
        pari = cypari2.Pari()
        pari.allocatemem(400 * 10**6, silent=True)
        N = math.prod(ps)
        dn = N % 4 == 1
        n = d * N if dn else N
        unit = n ** 0.25 * eta2(d)
        c0 = (d + 1) // 4
        kap = 1 if d == 7 else -1
        zc = complex(0.5, math.sqrt(d) / 2)

        def tau(flip):
            mods = [pari.Mod((1 - 2 * r if p in flip else 2 * r - 1) % p, p) for p, r in zip(ps, rs)]
            if dn:
                mods.append(pari.Mod(0, d))
            b = next(x for x in (int(pari.lift(pari.chinese(mods + [pari.Mod(e, 4)]))) for e in (1, 3))
                     if (x * x + d) % (4 * n) == 0)
            return (-b + 1j * math.sqrt(d)) / (2 * n)

        def times(fs, th, m):
            A = pari.Qfb(m, m, (m + n // m) // 4)
            out = {}
            for f in fs:
                g = pari.qfbred(pari.qfbcomp(pari.Qfb(*f), A))
                key = (int(g[0]), int(g[1]), int(g[2]))
                out[f] = key if key in th else (key[0], -key[1], key[2])
            return out

        fs = forms(-n)
        th1 = {f: theta(f, tau(()), n) for f in fs}
        o = Counter(cases=1)
        held = len(ps) > 2 or N >= FIT
        for size in range(1, len(ps) + 1):
            for m in itertools.combinations(ps, size):
                mm = math.prod(m)
                rest = [x for x in ps if x not in m]
                th2 = {f: theta(f, tau(m), n) for f in fs}
                QA = times(fs, th1, mm)
                gm = (1, 0)
                for x in m:
                    gm = mul(gm, psi(d, gs[ps.index(x)]), c0)
                sym = math.prod(leg(gm[0] + gm[1] * rs[ps.index(x)], x) for x in rest)
                symb = math.prod(leg(conj(gm)[0] + conj(gm)[1] * rs[ps.index(x)], x) for x in rest)
                extra = -kap * math.prod(leg(2 * rs[ps.index(x)] - 1, x) for x in m) if mm % 4 == 3 else 1
                root = cmath.sqrt(mm if mm % 4 == 1 else -mm)
                g, gb = gm[0] + gm[1] * zc, conj(gm)[0] + conj(gm)[1] * zc
                tests = {"(236)": sym * extra * g / root, "control ψ(𝔪̄) in the symbol": symb * extra * g / root,
                         "control without the factor at m ≡ 3": sym * g / root,
                         "control ψ(𝔪̄) in the constant": sym * extra * gb / root}
                o["m"] += 1
                o["classes"] += len(fs)
                for name, C in tests.items():
                    ok = all(abs(th2[f] - C * math.prod(chi(f, x) for x in m) * th1[QA[f]]) < 1e-7 * unit for f in fs)
                    o[name] += ok
                    if name == "(236)" and held:
                        o["held out n"] += 1
                        o["held out"] += ok
        if dn:
            QA = times(fs, th1, d)
            C = kap * math.prod(leg(2 * r - 1, p) for p, r in zip(ps, rs))
            o["A_d"] += all(abs(th1[f] - C * chi(f, d) * th1[QA[f]]) < 1e-7 * unit for f in fs)
        return (d, dn), o
    except Exception as ex:
        raise RuntimeError(f"{d} {ps} {ex!r}") from None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max2", type=int, default=20000)
    parser.add_argument("--max3", type=int, default=60000)
    parser.add_argument("--max4", type=int, default=300000)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    import cypari2
    pari = cypari2.Pari()
    tasks = []
    for d in FIELDS:
        P = split_primes(pari, d, args.max2 // 3 + 1)
        primes = sorted(P)
        for k, top in ((2, args.max2), (3, args.max3), (4, args.max4)):
            for ps in products(primes, k, top):
                tasks.append((d, ps, [P[x][0] for x in ps], [P[x][1] for x in ps]))
    tot = {}
    with multiprocessing.Pool(args.jobs) as pool:
        for key, o in pool.imap_unordered(job, tasks, chunksize=2):
            tot.setdefault(key, Counter()).update(o)
    print(f"# N with two primes below {args.max2:,}, three below {args.max3:,} and four below {args.max4:,}; "
          "every m | N, every class")
    for d, dn in sorted(tot):
        o = tot[d, dn]
        line = (f"d = {d}, N ≡ {1 if dn else 3} mod 4: {o['cases']} cases, {o['m']} divisors m, {o['classes']:,} "
                f"classes; (236) at {o['(236)']} of {o['m']}, {o['held out']} of {o['held out n']} held out")
        if dn:
            line += f"; A_d as in (233) at {o['A_d']} of {o['cases']}"
        print(line)
        print("  controls: " + "; ".join(f"{k[8:]} at {o[k]}" for k in sorted(o) if k.startswith("control")))


if __name__ == "__main__":
    main()
