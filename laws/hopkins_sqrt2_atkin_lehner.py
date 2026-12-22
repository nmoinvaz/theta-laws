"""Law 242: the Atkin–Lehner involutions on Hopkins's sum over Q(√−2).

K = Q(√−2), and N, 𝔑 = ∏ 𝔭 with 𝔭 = (p, √−2 − r_p), b and τ_𝔑 as in (240). Let ψ be the Grössencharakter of
y² = x³ + 4x² + 2x, with ψ(𝔭) = a_p/2 + b√−2 ∈ 𝔭. For m | N let 𝔪 be the part of 𝔑 above m, 𝔫 = 𝔑/𝔪, 𝔑_m = 𝔪̄ 𝔫,
A_m = [m, m, (m + N/m)/4], χ_m the genus character (Q(x, y)/m), and m* = (−1)^((m−1)/2) m. Then

    (242) θ_Q(τ_{𝔑_m}) = ε_m ψ(𝔪)/√m* · χ_m(Q) θ_{Q A_m}(τ_𝔑),    ε_m = (ψ(𝔪)/𝔫) (√−2/𝔪)^[m ≡ 3 mod 4]

for every class Q, with √ the principal root: (236) at d = 8, with −κ = 1.

The rule was fit at one prime below 3,000, two below 12,000 and three below 40,000. Controls: ψ(𝔪̄) for ψ(𝔪) in the
constant and in the symbol; ε_m without the factor at m ≡ 3 mod 4; the character of y² = x³ − 4x² + 2x, χ_−4 ψ.

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_sqrt2_atkin_lehner.py [--max1 20000]
       [--max2 60000] [--max3 200000] [--jobs 8]
"""

import argparse
import cmath
import itertools
import math
import multiprocessing
from collections import Counter

from hopkins_dn import products
from hopkins_sqrt2 import eta2, leg

FIT = {1: 3000, 2: 12000, 3: 40000}


def chi(f, ell):
    """the genus character (m/ℓ) at a value m of f prime to ℓ"""
    a, b, c = f
    return next(leg(m, ell) for m in (a, c, a + b + c) if m % ell)


def mul(x, y):
    return x[0] * y[0] - 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def job(args):
    ps, rs, gs = args
    try:
        import cypari2
        from hopkins_dp import theta
        from hopkins_signs import forms
        pari = cypari2.Pari()
        N = math.prod(ps)
        unit = math.sqrt(2) * N ** 0.25 * eta2()

        def tau(flip):
            b = next(x for x in range(0, 2 * N, 2) if (x * x + 8) % (4 * N) == 0
                     and all((x - (-2 if p in flip else 2) * r) % p == 0 for p, r in zip(ps, rs)))
            return (-b + 1j * math.sqrt(8)) / (2 * N)

        fs = forms(-N)
        th1 = {f: theta(f, tau(()), N) for f in fs}
        o = Counter(cases=1)
        held = N >= FIT[len(ps)]
        for size in range(1, len(ps) + 1):
            for m in itertools.combinations(ps, size):
                mm = math.prod(m)
                A = pari.Qfb(mm, mm, (mm + N // mm) // 4)
                QA = {}
                for f in fs:
                    g = pari.qfbred(pari.qfbcomp(pari.Qfb(*f), A))
                    key = (int(g[0]), int(g[1]), int(g[2]))
                    QA[f] = key if key in th1 else (key[0], -key[1], key[2])
                th2 = {f: theta(f, tau(m), N) for f in fs}
                rest = [x for x in ps if x not in m]
                gm = (1, 0)
                for x in m:
                    gm = mul(gm, gs[ps.index(x)])
                gb = (gm[0], -gm[1])
                tw = math.prod(-1 if x % 4 == 3 else 1 for x in m)

                def sym(g):
                    return math.prod(leg(g[0] + g[1] * rs[ps.index(x)], x) for x in rest)

                three = mm % 4 == 3
                extra = math.prod(leg(rs[ps.index(x)], x) for x in m) if three else 1
                root = cmath.sqrt(mm if mm % 4 == 1 else -mm)

                def val(g):
                    return complex(g[0], g[1] * math.sqrt(2))

                tests = {"(242)": sym(gm) * extra * val(gm) / root,
                         "control ψ(𝔪̄) in the constant": sym(gm) * extra * val(gb) / root,
                         "control ψ(𝔪̄) in the symbol": sym(gb) * extra * val(gm) / root,
                         "control without the factor at m ≡ 3": sym(gm) * val(gm) / root,
                         "control χ_−4 ψ": sym((tw * gm[0], tw * gm[1])) * extra * tw * val(gm) / root}
                o["m"] += 1
                o["classes"] += len(fs)
                for name, C in tests.items():
                    ok = all(abs(th2[f] - C * math.prod(chi(f, x) for x in m) * th1[QA[f]]) < 1e-7 * unit for f in fs)
                    o[name] += ok
                    if name == "(242)" and held:
                        o["held out n"] += 1
                        o["held out"] += ok
        return len(ps), o
    except Exception as ex:
        raise RuntimeError(f"{ps} {ex!r}") from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max1", type=int, default=20000)
    ap.add_argument("--max2", type=int, default=60000)
    ap.add_argument("--max3", type=int, default=200000)
    ap.add_argument("--jobs", type=int, default=8)
    a = ap.parse_args()
    import cypari2
    pari = cypari2.Pari()
    E = pari.ellinit([0, 4, 0, 2, 0])
    top = max(a.max1, a.max2 // 3, a.max3 // 15)
    primes = [p for p in range(3, top) if all(p % k for k in range(2, math.isqrt(p) + 1)) and p % 8 in (1, 3)]
    roots, gens = {}, {}
    for p in primes:
        r = next(r for r in range(p) if (r * r + 2) % p == 0)
        x = int(pari.ellap(E, p)) // 2
        y = math.isqrt((p - x * x) // 2)
        y = y if (x + y * r) % p == 0 else -y
        assert x * x + 2 * y * y == p and (x + y * r) % p == 0
        roots[p], gens[p] = r, (x, y)
    tasks = [((p,), [roots[p]], [gens[p]]) for p in primes if p % 4 == 3 and p < a.max1]
    for n, mx in ((2, a.max2), (3, a.max3)):
        tasks += [(ps, [roots[x] for x in ps], [gens[x] for x in ps]) for ps in products(primes, n, mx)
                  if math.prod(ps) % 4 == 3]
    tasks.sort(key=lambda t: -math.prod(t[0]))
    with multiprocessing.Pool(a.jobs) as pool:
        res = pool.map(job, tasks, chunksize=2)
    tot = {}
    for key, o in res:
        tot.setdefault(key, Counter()).update(o)
    print(f"# K = Q(√−2), N ≡ 3 mod 4 with one prime below {a.max1:,}, two below {a.max2:,}, three below {a.max3:,}; "
          f"every m | N, every class")
    for n in sorted(tot):
        o = tot[n]
        print(f"{n} prime{'s' if n > 1 else ''}: {o['cases']} cases, {o['m']} divisors m, {o['classes']:,} classes; "
              f"(242) at {o['(242)']} of {o['m']}, {o['held out']} of {o['held out n']} held out (N ≥ {FIT[n]:,})")
        print("  controls: " + "; ".join(f"{k[8:]} at {o[k]}" for k in o if k.startswith("control")))


if __name__ == "__main__":
    main()
