"""Laws 233 and 234: the classes of discriminant −dN at a conductor of several primes, N ≡ 1 mod 4.

In the setting of (219): d = 7, 11, 19, 43, 67, 163, K = Q(√−d), z = (1 + √−d)/2. Let p_1, …, p_n be distinct primes
split in K with N = p_1 ⋯ p_n ≡ 1 mod 4, 𝔭_i = (p_i, z − r_i), 𝔑 = 𝔭_1 ⋯ 𝔭_n, s_i = 2r_i − 1 ≡ √−d mod 𝔭_i and
φ = ψ·(·/𝔑), with ψ the Grössencharakter of A(d). Let b be odd with b ≡ s_i mod p_i, d | b and b² ≡ −d mod 4dN,
τ = (−b + √−d)/(2dN), and θ_Q(τ) over the classes Q of discriminant −dN. With A = [d, d, (d + N)/4], χ = (·/d) the
genus character, κ = 1 at d = 7 and −1 where 2 is inert, and (√−d/𝔑) = ∏ (s_i/p_i),

    (233) L(φ, 1) = π/√(dN) · conj(Σ_Q θ_Q(τ)),   |θ_Q(τ)| = c(Λ_Q) (dN)^¼ |η(z_d)|²,
          θ_(QA)(τ) = κ (√−d/𝔑) χ(Q) θ_Q(τ).

At n = 1 this is (219) and (220), whose ε = κ(√−d/𝔭). For m | N let A_m = [m, m, (m + dN/m)/4], 𝔪 and 𝔫 the parts of
𝔑 over m and N/m, and ψ(𝔪̄) = ∏ ψ(𝔭̄_i) over p_i | m. Where θ_(Q₀)(τ) ≠ 0,

    (234) θ_(A_m)(τ) = κ_m (ψ(𝔪̄)/𝔫) (κ (√−d/𝔪))^[m ≡ 1 mod 4] · c(Λ_(A_m))/c(Λ_(Q₀)) · θ_(Q₀)(τ),

with κ_m = −1 if 2 is inert and ψ(𝔪) ≡ 1 mod 2, else 1. Where 2 is inert, c(Λ_(A_m)) = 0 exactly where
π̄_𝔪 π_𝔫 ≡ 1 mod 2, and it is c₂ otherwise. At m = N, A_m = A and (234) is the ε of (233).

The rules were fit at two primes below 60,000; three and four primes are held out. Controls: for (233), the pairing
with κ alone; for (234), without the factor (κ(√−d/𝔪))^[m ≡ 1 mod 4], and the zero rule with π_𝔪 π_𝔫.

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_dn.py [--max2 200000] [--max3 1000000]
       [--max4 6000000] [--full 40000] [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

from common import isprime
from heegner10 import field

FIELDS = (7, 11, 19, 43, 67, 163)
FIT = 60000
C2 = {7: 1, 11: 2, 19: 2, 43: 4, 67: 6, 163: 20}


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def mul(x, y, c0):
    """(u + vz)(u′ + v′z), z² = z − c₀"""
    return (x[0] * y[0] - c0 * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])


def conj(x):
    return (x[0] + x[1], -x[1])


def psi(d, g):
    """the generator ψ(𝔭) of (g), the one with (2a/d) = 1 for a = 2u + v"""
    u, v = g
    return g if leg(2 * (2 * u + v), d) == 1 else (-u, -v)


def one_mod_2(x):
    return x[1] % 2 == 0


def lval(d, ps, rs):
    """L(φ, 1) for φ((β)) = (β/√−d)(β/𝔑) β, from two cuts of the functional equation"""
    z, b1, c, D = field(d)
    sq = math.sqrt(D * d * math.prod(ps))
    M = int(12 * sq) + 10
    ls = [np.array([leg(x, p) for x in range(p)]) for p in ps]
    sym = np.array([leg(t, d) for t in range(d)])
    half_d = (d + 1) // 2                                               # z ≡ 1/2 mod √−d
    an = np.zeros(M + 1, dtype=complex)
    for b in range(int(math.sqrt(4 * M / D)) + 3):
        disc = b1 * b1 * b * b - 4 * (c * b * b - M)
        if disc < 0:
            break
        a = np.arange(math.floor((-b1 * b - math.sqrt(disc)) / 2), math.ceil((-b1 * b + math.sqrt(disc)) / 2) + 1)
        if b == 0:
            a = a[a > 0]
        m = a * a + b1 * a * b + c * b * b
        keep = (m > 0) & (m <= M)
        a, m = a[keep], m[keep]
        val = sym[(a + b * half_d) % d] * (a + b * z)
        for p, r, lp in zip(ps, rs, ls):
            val = val * lp[(a + b * r) % p]
        np.add.at(an, m, val)
    nn = np.arange(1, M + 1)
    an = an[1:]

    def half(x):
        return (np.sum(an / nn * np.exp(-2 * np.pi * nn * x / sq)),
                np.sum(np.conj(an) / nn * np.exp(-2 * np.pi * nn / (x * sq))))
    a1, c1 = half(1.0)
    a2, c2 = half(1.25)
    w = (a1 - a2) / (c2 - c1)
    return a1 + w * c1


def job(args):
    d, ps, rs, gs, full = args
    try:
        import cypari2
        from heegner3 import eta2
        from hopkins_dp import theta
        from hopkins_signs import forms
        pari = cypari2.Pari()
        pari.allocatemem(400 * 10**6, silent=True)
        c0 = (d + 1) // 4
        k = len(ps)
        N = math.prod(ps)
        n = d * N
        mods = [pari.Mod((2 * r - 1) % p, p) for p, r in zip(ps, rs)] + [pari.Mod(0, d)]
        b = next(x for x in (int(pari.lift(pari.chinese(mods + [pari.Mod(e, 4)]))) for e in (1, 3))
                 if (x * x + d) % (4 * n) == 0)
        tau = (-b + 1j * math.sqrt(d)) / (2 * n)
        unit = n ** 0.25 * eta2(d)
        kap = 1 if d == 7 else -1
        sd = math.prod(leg(2 * r - 1, p) for p, r in zip(ps, rs))
        part = f"{k} {'fit' if k == 2 and N < FIT else 'held out'}"
        o = Counter(cases=1)
        th0 = theta((1, 1, (1 + n) // 4), tau, n)
        c0v = abs(th0) / unit
        gpsi = [psi(d, g) for g in gs]
        piN = (1, 0)
        for g in gs:
            piN = mul(piN, g, c0)
        o["zero Q0"] += (c0v < 1e-6) == (d != 7 and one_mod_2(piN))
        o["c in {0, c2}"] += min(abs(c0v - x) for x in (0, C2[d])) < 1e-6
        for mask in range(1, 2 ** k):
            M = [i for i in range(k) if mask >> i & 1]
            Nn = [i for i in range(k) if i not in M]
            m = math.prod(ps[i] for i in M)
            f = pari.qfbred(pari.Qfb(m, m, (m + n // m) // 4))
            tha = theta((int(f[0]), int(f[1]), int(f[2])), tau, n)
            ca = abs(tha) / unit
            pm, pmb, pn = (1, 0), (1, 0), (1, 0)
            for i in M:
                pm = mul(pm, gs[i], c0)
                pmb = mul(pmb, conj(gpsi[i]), c0)
            for i in Nn:
                pn = mul(pn, gs[i], c0)
            o["classes"] += 1
            o["c in {0, c2}"] += min(abs(ca - x) for x in (0, C2[d])) < 1e-6
            if d != 7:
                o["zero"] += (ca < 1e-6) == one_mod_2(mul(conj(pm), pn, c0))
                o["zero control"] += (ca < 1e-6) == one_mod_2(mul(pm, pn, c0))
            if c0v < 1e-6 or ca < 1e-6:
                continue
            sym = math.prod(leg(pmb[0] + pmb[1] * rs[j], ps[j]) for j in Nn)
            sdm = math.prod(leg(2 * rs[i] - 1, ps[i]) for i in M)
            kapm = -1 if d != 7 and one_mod_2(pm) else 1
            ratio = tha / th0
            o[f"{part} n"] += 1
            o[f"{part} (234)"] += abs(ratio - kapm * sym * (kap * sdm if m % 4 == 1 else 1) * ca / c0v) < 1e-6
            o["(234) control"] += abs(ratio - kapm * sym * ca / c0v) < 1e-6
            if m == N:
                h = int(pari.qfbclassno(-n))
                o["ε of (220) n"] += 1
                o["ε of (220)"] += abs(ratio - (1 if (h % 8 == 0) == (d == 7) else -1) * ca / c0v) < 1e-6
        if full:
            fs = forms(-n)
            th = {x: theta(x, tau, n) for x in fs}
            S = sum(th.values())
            L = lval(d, ps, rs)
            o["full"] += 1
            o["L"] += abs(L - math.pi * S.conjugate() / math.sqrt(n)) < 1e-6 * max(1.0, abs(L))
            nz = [x for x in fs if abs(th[x]) / unit > 1e-6]
            A = pari.Qfb(d, d, (d + N) // 4)
            for x in fs:
                cx = abs(th[x]) / unit
                o["all classes"] += 1
                o["all c in {0, c2, …}"] += abs(cx - round(cx)) < 1e-6
                if not nz or cx < 1e-6:
                    continue
                q = th[x] / th[nz[0]]
                o["real"] += abs(q.imag) < 1e-6
                g = pari.qfbred(pari.qfbcomp(pari.Qfb(*x), A))
                key = (int(g[0]), int(g[1]), int(g[2]))
                key = key if key in th else (key[0], -key[1], key[2])
                chi = next(leg(y, d) for y in (x[0], x[2], x[0] + x[1] + x[2]) if y % d)
                o["pairs"] += 1
                o["(233) pairing"] += abs(th[key] / th[x] - kap * sd * chi) < 1e-6
                o["(233) control"] += abs(th[key] / th[x] - kap * chi) < 1e-6
        return d, k, o
    except Exception as ex:
        raise RuntimeError(f"{d} {ps} {ex!r}") from None


def split_primes(pari, d, top):
    c0 = (d + 1) // 4
    out = {}
    for p in range(3, top):
        if p == d or not isprime(p) or pow(-d % p, (p - 1) // 2, p) != 1:
            continue
        r = min(int(x) for x in pari.polrootsmod(pari(f"x^2 - x + {c0}"), p))
        u, v = (int(x) for x in pari.qfbsolve(pari.Qfb(1, 1, c0), p))
        if (u + v * r) % p:
            u, v = conj((u, v))
        assert (u + v * r) % p == 0 and u * u + u * v + c0 * v * v == p
        out[p] = (r, (u, v))
    return out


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
    parser = argparse.ArgumentParser()
    parser.add_argument("--max2", type=int, default=200000)
    parser.add_argument("--max3", type=int, default=1000000)
    parser.add_argument("--max4", type=int, default=6000000)
    parser.add_argument("--full", type=int, default=40000)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    import cypari2
    pari = cypari2.Pari()
    tasks = []
    for d in FIELDS:
        P = split_primes(pari, d, args.max2 // 5 + 1)
        pl = sorted(P)
        for k, top in ((2, args.max2), (3, args.max3), (4, args.max4)):
            for ps in products(pl, k, top):
                N = math.prod(ps)
                if N % 4 == 1:
                    tasks.append((d, ps, [P[p][0] for p in ps], [P[p][1] for p in ps], N < args.full))
    tot = {}
    with multiprocessing.Pool(args.jobs) as pool:
        for d, k, o in pool.imap_unordered(job, tasks, chunksize=2):
            tot.setdefault((d, k), Counter()).update(o)
    print(f"# N = p_1 ⋯ p_n ≡ 1 mod 4: n = 2 below {args.max2:,}, 3 below {args.max3:,}, 4 below {args.max4:,}; "
          f"all classes below {args.full:,}; fit at n = 2 below {FIT:,}")
    for (d, k), o in sorted(tot.items()):
        print(f"d = {d}, n = {k}: {o['cases']} cases, {o['classes']} ambiguous classes besides Q₀")
        if o["full"]:
            print(f"  (233) at {o['full']} cases with every class: L at {o['L']}; {o['all classes']} classes, c an "
                  f"integer at {o['all c in {0, c2, …}']}, real ratios at {o['real']}; pairing at "
                  f"{o['(233) pairing']} of {o['pairs']}, with κ alone (control) at {o['(233) control']}")
        print(f"  c in {{0, c₂}} at {o['c in {0, c2}']} of {o['classes'] + o['cases']}; zero rule for Q₀ at "
              f"{o['zero Q0']} of {o['cases']}" + (f"; for A_m at {o['zero']}, with π_𝔪 π_𝔫 (control) at "
                                                   f"{o['zero control']}" if d != 7 else ""))
        for part in (f"{k} fit", f"{k} held out"):
            if o[f"{part} n"]:
                print(f"  (234) {part.split()[1:] and ' '.join(part.split()[1:])}: {o[f'{part} (234)']} of "
                      f"{o[f'{part} n']}")
        print(f"  (234) without the √−d factor (control): {o['(234) control']}; at A, the ε of (220) through "
              f"h(−dN) (control) at {o['ε of (220)']} of {o['ε of (220) n']}")


if __name__ == "__main__":
    main()
