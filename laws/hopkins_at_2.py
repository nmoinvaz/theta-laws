"""Law 237: Hopkins's sum at the conductors that 2 divides, at d = 7.

K = Q(√−7), z = (1 + √−7)/2, 𝔭₂ = (2, z), and r₂ the root of x² − x + 2 that is even in Z₂, so (O/𝔭₂^k)^× = (Z/2^k)^×
through a + bz ↦ a + b r₂. Let χ₂ be a quadratic character of conductor 𝔭₂^k: χ_−4 at k = 2, χ_8 or χ_−8 at k = 3. Let
e ∈ {0, 1}, N a product of distinct odd primes split in K with 𝔑 = ∏ (p, z − r_p), and

    φ((β)) = χ₂(β) (β/√−7)^e (β/𝔑) β,   defined when χ₂(−1) (−1/N) = (−1)^(e+1).

With n = 2^k 7^e N and τ = (−b + √−7)/(2n), where b² ≡ −7 mod 4n, b ≡ 2r₂ − 1 mod 2^(k+1), b ≡ 2r_p − 1 mod p,
and 7 | b at e = 1,

    (237) L(φ, 1) = π/√n · conj(Σ_Q θ_Q(τ)),      |θ_Q(τ)| = n^(1/4) |η(z)|²  at every class Q of discriminant −n,

with the class [1, 0, 1] of discriminant −4 counted with weight 1/2. So W = |Σ_Q θ_Q(τ)|/(n^(1/4) |η(z)|²) is a sum of
h(−n) signs, and 2^ω divides it, ω the number of odd primes dividing n. At e = 0 and one prime, 4 | W exactly where
χ_8(ψ(𝔭)) = 1, ψ(𝔭) the generator of (232), at a + bz ↦ a + b r₂ mod 8. Controls: the Heegner point over 𝔭̄₂,
b ≡ −(2r₂ − 1) mod 2^(k+1); (√−7/𝔭) for χ_8(ψ(𝔭)). The rule for 4 | W was fit at the primes below 6,000.

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_at_2.py [--max1 20000] [--max2 50000]
       [--max3 150000] [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

from heegner10 import field
from hopkins_dn import leg, products, psi, split_primes

D = 7
FIT = 6000
CHARS = {"χ_−4": (2, lambda x: 0 if x % 2 == 0 else (1 if x % 4 == 1 else -1)),
         "χ_8": (3, lambda x: 0 if x % 2 == 0 else (1 if x % 8 in (1, 7) else -1)),
         "χ_−8": (3, lambda x: 0 if x % 2 == 0 else (1 if x % 8 in (1, 3) else -1))}
FAMILIES = [("χ_−4", 0, 1), ("χ_−4", 1, 3), ("χ_8", 0, 3), ("χ_−8", 0, 1), ("χ_8", 1, 1), ("χ_−8", 1, 3)]


def root2(k):
    return next(r for r in range(0, 2 ** k, 2) if (r * r - r + 2) % 2 ** k == 0)


def lval(ps, rs, chi, k, e):
    """L(φ, 1) from two cuts of the functional equation"""
    z, b1, c, disc_k = field(D)
    sq = math.sqrt(disc_k * 2 ** k * math.prod(ps) * D ** e)
    M = int(12 * sq) + 10
    r2 = root2(k)
    ls = [np.array([leg(x, p) for x in range(p)]) for p in ps]
    sym = np.array([leg(t, D) for t in range(D)])
    ch = np.array([chi(x) for x in range(2 ** k)])
    an = np.zeros(M + 1, dtype=complex)
    for b in range(int(math.sqrt(4 * M / disc_k)) + 3):
        disc = b1 * b1 * b * b - 4 * (c * b * b - M)
        if disc < 0:
            break
        a = np.arange(math.floor((-b1 * b - math.sqrt(disc)) / 2), math.ceil((-b1 * b + math.sqrt(disc)) / 2) + 1)
        if b == 0:
            a = a[a > 0]
        m = a * a + b1 * a * b + c * b * b
        keep = (m > 0) & (m <= M)
        a, m = a[keep], m[keep]
        val = (a + b * z) * ch[(a + b * r2) % 2 ** k]
        if e:
            val = val * sym[(a + b * (D + 1) // 2) % D]                   # z ≡ 1/2 mod √−7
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
    name, e, ps, rs, gs = args
    try:
        from heegner3 import eta2
        from hopkins_dp import theta
        from hopkins_signs import forms
        k, chi = CHARS[name]
        N = math.prod(ps)
        n = 2 ** k * N * D ** e
        L = lval(list(ps), rs, chi, k, e)
        unit = n ** 0.25 * eta2(D)
        fs = forms(-n)
        s2 = 2 * root2(k + 1) - 1
        o = Counter(cases=1, classes=len(fs))
        for over, s in (("𝔭₂", s2), ("𝔭̄₂", -s2)):
            b = next(x for x in range(1, 2 * n, 2) if (x * x + D) % (4 * n) == 0 and (x - s) % 2 ** (k + 1) == 0
                     and all((x - (2 * r - 1)) % p == 0 for p, r in zip(ps, rs)) and (e == 0 or x % D == 0))
            tau = (-b + 1j * math.sqrt(D)) / (2 * n)
            th = {f: theta(f, tau, n) for f in fs}
            S = sum(t / 2 if n == 4 else t for t in th.values())
            o[f"L at {over}"] += abs(math.pi / math.sqrt(n) * S.conjugate() - L) < 1e-7 * max(1, abs(L))
            if over != "𝔭₂":
                continue
            W = abs(sum(th.values())) / unit
            o["W an integer"] += abs(W - round(W)) < 1e-6
            o[f"W ≡ {round(W) % 4} mod 4"] += 1
            Wi = round(W)
            o["2^ω | W"] += Wi % 2 ** (len(ps) + e) == 0
            if len(ps) == 1 and e == 0:
                g = psi(D, gs[0])
                c8 = CHARS["χ_8"][1]((g[0] + g[1] * root2(6)) % 64)
                o["one prime"] += 1
                ok = (Wi % 4 == 0) == (c8 == 1)
                o["4 | W iff χ_8(ψ(𝔭)) = 1"] += ok
                if ps[0] > FIT:
                    o["held out n"] += 1
                    o["held out"] += ok
                o["control (s/𝔭)"] += (Wi % 4 == 0) == (leg(2 * rs[0] - 1, ps[0]) == 1)
            o["moduli"] += sum(abs(abs(t) / unit - 1) < 1e-6 for t in th.values())
            o["real"] += all(abs((t / th[fs[0]]).imag) < 1e-6 for t in th.values())
        return (name, e), o
    except Exception as ex:
        raise RuntimeError(f"{name} {e} {ps} {ex!r}") from None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max1", type=int, default=20000)
    parser.add_argument("--max2", type=int, default=50000)
    parser.add_argument("--max3", type=int, default=150000)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    import cypari2
    pari = cypari2.Pari()
    P = split_primes(pari, D, args.max1 + 1)
    primes = [p for p in sorted(P) if p != 2]
    tasks = []
    for name, e, nmod in FAMILIES:
        tasks.append((name, e, (), [], []) if nmod == 1 else None)
        for k, top in ((1, args.max1), (2, args.max2), (3, args.max3)):
            for ps in products(primes, k, top):
                if math.prod(ps) % 4 == nmod:
                    tasks.append((name, e, ps, [P[x][0] for x in ps], [P[x][1] for x in ps]))
    tasks = [t for t in tasks if t]
    tot = {}
    with multiprocessing.Pool(args.jobs) as pool:
        for key, o in pool.imap_unordered(job, tasks, chunksize=4):
            tot.setdefault(key, Counter()).update(o)
    print(f"# d = 7, N = 1 and N with one prime below {args.max1:,}, two below {args.max2:,}, "
          f"three below {args.max3:,}")
    for name, e, nmod in FAMILIES:
        o = tot[name, e]
        mods = ", ".join(f"{o[f'W ≡ {r} mod 4']} with W ≡ {r}" for r in (0, 2) if o[f"W ≡ {r} mod 4"])
        print(f"{name}{' (β/√−7)' if e else ''}, N ≡ {nmod} mod 4: {o['cases']} cases, {o['classes']:,} classes; "
              f"L at 𝔭₂ at {o['L at 𝔭₂']}, W an integer at {o['W an integer']} ({mods}); |θ_Q| = n^(1/4) |η|² at "
              f"{o['moduli']:,} classes, ratios real at {o['real']}; at 𝔭̄₂ (control) at {o['L at 𝔭̄₂']}; "
              f"2^ω(n/2^k) | W at {o['2^ω | W']}")
        if o["one prime"]:
            print(f"  one prime: 4 | W iff χ_8(ψ(𝔭)) = 1 at {o['4 | W iff χ_8(ψ(𝔭)) = 1']} of {o['one prime']}, "
                  f"{o['held out']} of {o['held out n']} above {FIT:,}, beyond the fit; with (√−7/𝔭) (control) at "
                  f"{o['control (s/𝔭)']}")


if __name__ == "__main__":
    main()
