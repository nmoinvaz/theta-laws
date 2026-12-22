"""Law 238: the Atkin–Lehner involutions of (236) at the conductors of (237).

In the setting of (237), K = Q(√−7), z = (1 + √−7)/2, 𝔭₂ = (z), n = 2^k 7^e N and φ = χ₂ (·/√−7)^e (·/𝔑) β. Let
m = 2^(kj) m′ with j ∈ {0, 1} and m′ | N, 𝔪 = 𝔭₂^(kj) 𝔪′ with 𝔪′ the part of 𝔑 above m′, and 𝔫 the rest of the
conductor 𝔭₂^k (√−7)^e 𝔑. Let χ_𝔪 = χ₂^j (·/𝔪′) and χ_𝔫 the other factors of φ, m* = disc(χ₂)^j ∏ p* over p | m′,
ψ(𝔪) = z^(kj) ∏ ψ(𝔭), A_m the class of the ideal of norm m over m in the order of discriminant −n, and
χ_m(Q) = χ₂(Q)^j ∏ (Q/p) at values of Q prime to the modulus. τ_𝔪 is the Heegner point of (237) over 𝔪̄ 𝔫. Then

    (238) θ_Q(τ_𝔪) = ε_m ψ(𝔪)/√m* · χ_m(Q) · θ_{Q A_m}(τ),   ε_m = χ_𝔫(ψ(𝔪)) · (−χ_𝔪(√−7))^[χ_𝔪(−1) = −1],

with √m* the principal root and χ₂(a + bz) = χ₂(a + b r₂). This is (236) with χ₂ for the symbol at 𝔭₂^k, κ = 1. At
e = 1 the class A₇ = [7, 0, n/28] pairs the terms at one point: θ_Q(τ) = C χ₇(Q) θ_{QA₇}(τ), and the script fits C.

The sign at m = 2^k was fit at N below 20,000; odd and mixed m were predicted from (236), not fit. Controls: ψ(𝔪̄) in
the constant; ε_m without the factor at odd χ_𝔪; at j = 1, χ_m without χ₂.

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_at_2_atkin_lehner.py [--max1 10000]
       [--max2 30000] [--max3 100000] [--jobs 8]
"""

import argparse
import cmath
import itertools
import math
import multiprocessing
from collections import Counter

from hopkins_at_2 import CHARS, D, FAMILIES, root2
from hopkins_dn import conj, leg, mul, products, psi, split_primes

FIT = 20000
MSTAR = {"χ_−4": -4, "χ_8": 8, "χ_−8": -8}


def val(f, mod):
    """a value of the form f prime to mod"""
    a, b, c = f
    return next(m for m in (a, c, a + b + c, a - b + c, 4 * a + 2 * b + c) if m % mod)


def job(args):
    name, e, ps, rs, gs = args
    try:
        import cypari2
        from heegner3 import eta2
        from hopkins_dp import theta
        from hopkins_signs import forms
        pari = cypari2.Pari()
        pari.allocatemem(400 * 10**6, silent=True)
        k, chi2 = CHARS[name]
        N = math.prod(ps)
        n = 2 ** k * N * D ** e
        r2 = root2(k + 3)
        s2 = 2 * root2(k + 1) - 1
        zc = complex(0.5, math.sqrt(D) / 2)
        unit = n ** 0.25 * eta2(D)

        def tau(two, flip):
            mods = [pari.Mod(-s2 if two else s2, 2 ** (k + 1))]
            mods += [pari.Mod(1 - 2 * r if p in flip else 2 * r - 1, p) for p, r in zip(ps, rs)]
            if e:
                mods.append(pari.Mod(0, D))
            b = int(pari.lift(pari.chinese(mods)))
            assert (b * b + D) % (4 * n) == 0
            return (-b + 1j * math.sqrt(D)) / (2 * n)

        def c2(g):
            return chi2((g[0] + g[1] * r2) % 2 ** (k + 3))

        fs = forms(-n)
        th1 = {f: theta(f, tau(False, ()), n) for f in fs}

        def times(A):
            out = {}
            for f in fs:
                g = pari.qfbred(pari.qfbcomp(pari.Qfb(*f), A))
                key = (int(g[0]), int(g[1]), int(g[2]))
                out[f] = key if key in th1 else (key[0], -key[1], key[2])
            return out

        o = Counter(cases=1, classes=len(fs))
        for two in (False, True):
            for size in range(len(ps) + 1):
                for m in itertools.combinations(ps, size):
                    if not two and not m:
                        continue
                    rest = [x for x in ps if x not in m]
                    A = pari.Qfb(2, 0, n // 8) if two and k == 3 else pari.Qfb(1, 0, n // 4)
                    for x in m:
                        A = pari.qfbcomp(A, pari.Qfb(x, 0, n // (4 * x)))
                    QA = times(A)
                    th2 = {f: theta(f, tau(two, m), n) for f in fs}
                    gm = (1, 0)
                    for x in m:
                        gm = mul(gm, psi(D, gs[ps.index(x)]), 2)
                    for _ in range(k if two else 0):
                        gm = mul(gm, (0, 1), 2)
                    mstar = (MSTAR[name] if two else 1) * math.prod(x if x % 4 == 1 else -x for x in m)
                    symn = math.prod(leg(gm[0] + gm[1] * rs[ps.index(x)], x) for x in rest) * (1 if two else c2(gm))
                    chim = (chi2(s2 % 8) if two else 1) * math.prod(leg(2 * rs[ps.index(x)] - 1, x) for x in m)
                    eps = symn * (-chim if mstar < 0 else 1)
                    g, gb = gm[0] + gm[1] * zc, conj(gm)[0] + conj(gm)[1] * zc
                    root = cmath.sqrt(mstar)

                    def twist(f, with2=True):
                        return (chi2(val(f, 2) % 8) if two and with2 else 1) * math.prod(leg(val(f, x), x) for x in m)

                    tests = {"(238)": (eps * g / root, True), "ψ(𝔪̄) in the constant": (eps * gb / root, True),
                             "without the factor at odd χ_𝔪": (symn * g / root, True)}
                    if two:
                        tests["without χ₂ in χ_m"] = (eps * g / root, False)
                    kind = "m = 2^k" if two and not m else ("odd m" if not two else "mixed m")
                    o[kind] += 1
                    for t, (C, w2) in tests.items():
                        ok = all(abs(th2[f] - C * twist(f, w2) * th1[QA[f]]) < 1e-7 * unit for f in fs)
                        o[t] += ok
                        if t == "(238)":
                            o[kind + " holds"] += ok
                            if kind != "m = 2^k" or N >= FIT:
                                o["held out n"] += 1
                                o["held out"] += ok
        if e:
            QA = times(pari.Qfb(7, 0, n // 28))
            r = [th1[f] / (leg(val(f, 7), 7) * th1[QA[f]]) for f in fs]
            if all(abs(x - r[0]) < 1e-7 for x in r):
                C = r[0]
                pred = chi2(s2 % 8) * math.prod(leg(2 * x - 1, p) for p, x in zip(ps, rs))
                o["A₇"] += 1
                o["A₇ C = χ₂(√−7)(√−7/𝔑)"] += abs(C - pred) < 1e-7
                o["A₇ C = (√−7/𝔑)"] += abs(C - pred * chi2(s2 % 8)) < 1e-7
        return (name, e), o
    except Exception as ex:
        raise RuntimeError(f"{name} {e} {ps} {ex!r}") from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max1", type=int, default=10000)
    ap.add_argument("--max2", type=int, default=30000)
    ap.add_argument("--max3", type=int, default=100000)
    ap.add_argument("--jobs", type=int, default=8)
    a = ap.parse_args()
    import cypari2
    pari = cypari2.Pari()
    P = split_primes(pari, D, a.max3)
    primes = [p for p in sorted(P) if p != 2]
    tasks = []
    for name, e, nmod in FAMILIES:
        if nmod == 1:
            tasks.append((name, e, (), [], []))
        for size, top in ((1, a.max1), (2, a.max2), (3, a.max3)):
            for ps in products(primes, size, top):
                if math.prod(ps) % 4 == nmod:
                    tasks.append((name, e, ps, [P[x][0] for x in ps], [P[x][1] for x in ps]))
    tasks.sort(key=lambda t: -math.prod(t[2]))
    with multiprocessing.Pool(a.jobs) as pool:
        res = pool.map(job, tasks, chunksize=1)
    tot = {}
    for key, o in res:
        tot.setdefault(key, Counter()).update(o)
    print(f"# d = 7, N = 1 and N with one prime below {a.max1:,}, two below {a.max2:,}, three below {a.max3:,}; "
          "every m | 2^k N, every class")
    for name, e, nmod in FAMILIES:
        o = tot[(name, e)]
        fam = name + (" (β/√−7)" if e else "")
        nm = o["m = 2^k"] + o["odd m"] + o["mixed m"]
        print(f"{fam}, N ≡ {nmod} mod 4: {o['cases']} cases, {nm} divisors m, {o['classes']:,} classes; (238) at "
              f"{o['(238)']} of {nm} (m = 2^k at {o['m = 2^k holds']} of {o['m = 2^k']}, odd m at "
              f"{o['odd m holds']} of {o['odd m']}, mixed m at {o['mixed m holds']} of {o['mixed m']}), "
              f"{o['held out']} of {o['held out n']} held out")
        ctl = ("ψ(𝔪̄) in the constant", "without the factor at odd χ_𝔪", "without χ₂ in χ_m")
        print("  controls: " + "; ".join(f"{t} at {o[t]}" for t in ctl))
        if e:
            print(f"  A₇ pairs the terms at {o['A₇']} of {o['cases']}, with C = χ₂(√−7)(√−7/𝔑) at "
                  f"{o['A₇ C = χ₂(√−7)(√−7/𝔑)']} and C = (√−7/𝔑) at {o['A₇ C = (√−7/𝔑)']}")


if __name__ == "__main__":
    main()
