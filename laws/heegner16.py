"""Laws 72–74: (54), (58) and (64) for twists by products of split primes.

With d, E, K, ω and φ as in (53), let 𝔫 = 𝔭₁⋯𝔭_k be a product of primes of K over distinct rational primes p_i that
split in K, with p_i ≠ d. Let λ_i generate 𝔭_i with (λ_i/√−d) = 1, and π_𝔫 = λ₁⋯λ_k. If an odd number of the p_i are
≡ 3 mod 4, φ = (·/𝔫) β is a Hecke character of conductor 𝔫; if an even number, φ = (·/√−d)(·/𝔫) β has conductor
√−d 𝔫. Let

    U(𝔫) = N(𝔫)^¼ |L(φ, 1)| / (π |η(z_d)|²)  (odd),        W(𝔫) = (d N(𝔫))^¼ |L(φ, 1)| / (π |η(z_d)|²)  (even),

so U(𝔭) and W(𝔭) are those of (53) and (58). Both are integers. Let n be the number of p_i at which the cubic f of
(54) has three roots, and g the quartic of (64). Then

    (72) at d = 11, 19, 67:   v₂(U(𝔫)) ≥ 1 + n,   with U(𝔫) ≡ 2 mod 4 where n = 0
    (73) at d = 11, 19, 67:   v₂(W(𝔫)) ≥ 2 + n,   with W(𝔫) ≡ 4 mod 8 exactly where n = 0 and π_𝔫³ ≡ −1 mod 4
    (74) at d = 43, 163:      U(𝔫) ≡ 4 mod 8 and, where π_𝔫³ ≡ 1 mod 4, W(𝔫) ≡ 8 mod 16, if g has no root mod one p_i
                              and one root mod each of the others; 8 | U(𝔫) and 16 | W(𝔫) if g has no root mod two
                              p_i or more, or four roots mod any; 16 | W(𝔫) if π_𝔫³ ≡ −1 mod 4

So L(φ, 1) ≠ 0 at every such 𝔫 where f has no root mod any p_i, at the odd ones, and where also π_𝔫³ ≡ −1 mod 4, at
the even ones. At one prime (72) and (73) are (54) and (58), and (74) is (64).

The script computes L(φ, 1) by the approximate functional equation of heegner.py, at both 𝔭₁𝔭₂ and 𝔭₁𝔭̄₂ over each
p₁p₂ < --max and at 𝔭₁𝔭₂𝔭₃ over each p₁p₂p₃ < --max3, with 𝔭_i = (p_i, ω − r_i) and r_i the smaller root.

Controls: the cubic of the next of 11, 19, 67 in place of f; the opposite sign of π_𝔫³; the quartic of the other
field, 43 ↔ 163, in place of g.

usage: uv run --with numpy --with sympy --with cypari2 python laws/heegner16.py [--max 100000] [--max3 300000]
       [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter

import cypari2
import numpy as np

from heegner import CURVES, eta2, isprime
from heegner11 import nroots, quartic

FIELDS = (11, 19, 67, 43, 163)
NEXT = {11: 19, 19: 67, 67: 11, 43: 163, 163: 43}
TABS = {}


def legtab(p):
    """(t/p) for t = 0, …, p − 1"""
    t = -np.ones(p)
    t[np.arange(1, p, dtype=np.int64) ** 2 % p] = 1
    t[0] = 0
    return t


def lval(d, ps, rs, e):
    """L(φ, 1) for φ((β)) = Π (β/𝔭_i) · (β/√−d)^e · β, 𝔭_i = (p_i, ω − r_i)"""
    c, sd = (d + 1) // 4, math.sqrt(d)
    sq = math.sqrt(d * math.prod(ps)) * (sd if e else 1)
    sym = np.array([0] + [1 if pow(t, (d - 1) // 2, d) == 1 else -1 for t in range(1, d)], dtype=float)
    M = int(12 * sq) + 10
    an = np.zeros(M + 1, dtype=complex)
    for b in range(int(math.sqrt(4 * M / d)) + 2):
        disc = 4 * M - d * b * b
        if disc < 0:
            break
        a = np.arange(math.floor((-b - math.sqrt(disc)) / 2), math.ceil((-b + math.sqrt(disc)) / 2) + 1)
        if b == 0:
            a = a[a > 0]                                                 # one β per ±β
        n = a * a + a * b + c * b * b
        keep = (n > 0) & (n <= M)
        a, n = a[keep], n[keep]
        chi = np.ones(len(a))
        for p, r in zip(ps, rs):
            if p not in TABS:
                TABS[p] = legtab(p)
            chi = chi * TABS[p][(a + b * r) % p]
        if e:
            chi = chi * sym[(a + b * (d + 1) // 2) % d]                  # ω ≡ 1/2 mod √−d
        np.add.at(an, n, chi * (a + b / 2 + 1j * b * sd / 2))
    n = np.arange(1, M + 1)
    an = an[1:]

    def half(x):
        return (np.sum(an / n * np.exp(-2 * np.pi * n * x / sq)),
                np.sum(np.conj(an) / n * np.exp(-2 * np.pi * n / (x * sq))))
    a1, b1 = half(1.0)
    a2, b2 = half(1.25)
    w = (a1 - a2) / (b2 - b1)                                           # the root number, from two cuts
    return a1 + w * b1


def job(job):
    d, ps, rs = job
    e = 1 - sum(p % 4 == 3 for p in ps) % 2
    return d, ps, rs, round((d ** e * math.prod(ps)) ** 0.25 * abs(lval(d, ps, rs, e)) / (math.pi * eta2(d)))


def v2(n):
    return 99 if n == 0 else (n & -n).bit_length() - 1


def mul4(d, x, y):
    """(x₀ + x₁ω)(y₀ + y₁ω) mod 4, with ω² = ω − (d + 1)/4"""
    c = (d + 1) // 4
    return (x[0] * y[0] - c * x[1] * y[1]) % 4, (x[0] * y[1] + x[1] * y[0] + x[1] * y[1]) % 4


def prime_data(pari, d, top):
    """per split prime p < top: r, λ mod 4 for 𝔭 = (p, ω − r) and for 𝔭̄, the roots of f and of g, theirs at NEXT[d]"""
    c = (d + 1) // 4
    out = {}
    for p in range(5, top):
        if p == d or not isprime(p) or pow(-d % p, (p - 1) // 2, p) != 1:
            continue
        r = min(int(pari.lift(x)) for x in pari.polrootsmod(pari(f"x^2 - x + {c}"), p))
        A, B = (int(x) for x in pari(f"qfbsolve(Qfb(1, 1, {c}), {p})"))
        if (A + B * r) % p:
            A, B = A + B, -B                                             # the conjugate generates (p, ω − r)
        s = 1 if pow((A + B * (d + 1) // 2) % d, (d - 1) // 2, d) == 1 else -1
        A, B = s * A, s * B                                              # (λ/√−d) = 1
        lam = (A % 4, B % 4)
        lamb = ((A + B) % 4, -B % 4)                                     # the conjugate, of 𝔭̄ = (p, ω − (1 − r))
        roots = {}
        for dd in (d, NEXT[d]):
            _, c4, c6 = CURVES[dd]
            roots[dd] = len(pari.polrootsmod(pari(f"x^3 - 27*{c4}*x - 54*{c6}"), p))
        out[p] = {"r": r, "lam": lam, "lamb": lamb, "f": roots[d], "fn": roots[NEXT[d]]}
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=100000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    pari = cypari2.Pari()
    data, G = {}, {}
    for d in FIELDS:
        G[d] = quartic(pari, d)[0]
    for d in FIELDS:
        data[d] = prime_data(pari, d, max(args.max // 5, args.max3 // 35))
        for p, x in data[d].items():
            x["g"] = nroots(G[d], p) if d in (43, 163) else None
            x["gn"] = nroots(G[NEXT[d]], p) if d in (43, 163) else None
    jobs = []
    for d in FIELDS:
        ps = sorted(data[d])
        for p, q in itertools.combinations(ps, 2):
            if p * q < args.max:
                for rq in (data[d][q]["r"], 1 - data[d][q]["r"]):
                    jobs.append((d, (p, q), (data[d][p]["r"], rq)))
        for t in itertools.combinations(ps, 3):
            if math.prod(t) < args.max3:
                jobs.append((d, t, tuple(data[d][p]["r"] for p in t)))
    jobs.sort(key=lambda j: -math.prod(j[1]))
    with multiprocessing.Pool(args.jobs) as pool:
        rows = pool.map(job, jobs, chunksize=16)
    print(f"# 𝔫 over two split primes, p₁p₂ < {args.max:,}, both conjugates of the second, and over three, "
          f"p₁p₂p₃ < {args.max3:,}")
    for d in FIELDS:
        c = Counter()
        for dd, ps, rs, X in rows:
            if dd != d:
                continue
            P = [data[d][p] for p in ps]
            e = 1 - sum(p % 4 == 3 for p in ps) % 2
            pi = (1, 0)
            for x, r in zip(P, rs):
                pi = mul4(d, pi, x["lam"] if r == x["r"] else x["lamb"])
            minus = mul4(d, mul4(d, pi, pi), pi) == (3, 0)               # π_𝔫³ ≡ −1 mod 4, at even 𝔫
            v, k = v2(X), len(ps)
            if d in (11, 19, 67):
                n = sum(x["f"] == 3 for x in P)
                nn = sum(x["fn"] == 3 for x in P)
                c["odd" if not e else "even", k] += 1
                if not e:
                    c["72 bound"] += v >= 1 + n
                    c["72 none"] += n == 0
                    c["72 none, 2 mod 4"] += n == 0 and v == 1
                    c["72 ctrl"] += (v == 1) == (nn == 0)
                    c["72 zero"] += X == 0
                else:
                    c["73 bound"] += v >= 2 + n
                    c["73 none"] += n == 0
                    c["73 law"] += (v == 2) == (n == 0 and minus)
                    c["73 low"] += v == 2
                    c["73 ctrl sign"] += (v == 2) == (n == 0 and not minus)
                    c["73 ctrl cubic"] += (v == 2) == (nn == 0 and minus)
            else:
                for tag, gs in (("", [x["g"] for x in P]), (" ctrl", [x["gn"] for x in P])):
                    low = gs.count(0) == 1 and gs.count(1) == k - 1
                    high = gs.count(0) >= 2 or 4 in gs
                    key = "U" if not e else "W"
                    c[key + tag, "n"] += 1
                    if not e:
                        c[key + tag, "low"] += low
                        c[key + tag, "low ok"] += low and v == 2
                        c[key + tag, "high"] += high
                        c[key + tag, "high ok"] += high and v >= 3
                    else:
                        c[key + tag, "low"] += low and not minus
                        c[key + tag, "low ok"] += low and not minus and v == 3
                        c[key + tag, "high"] += high or minus
                        c[key + tag, "high ok"] += (high or minus) and v >= 4
                    c[key + tag, "bound"] += v >= 2 + e
        if d in (11, 19, 67):
            no, ne = c["odd", 2] + c["odd", 3], c["even", 2] + c["even", 3]
            print(f"(72) d = {d}: {no} 𝔫 with an odd number of p_i ≡ 3 mod 4 ({c['odd', 2]} over two primes, "
                  f"{c['odd', 3]} over three); v₂(U) ≥ 1 + n at {c['72 bound']}; f with no root mod any p_i at "
                  f"{c['72 none']}, U ≡ 2 mod 4 at {c['72 none, 2 mod 4']}; zeros {c['72 zero']}; control, the cubic "
                  f"of d = {NEXT[d]}: U ≡ 2 mod 4 exactly where it has no root mod any p_i at {c['72 ctrl']}")
            print(f"(73) d = {d}: {ne} 𝔫 with an even number ({c['even', 2]} over two primes, {c['even', 3]} over "
                  f"three); v₂(W) ≥ 2 + n at {c['73 bound']}; W ≡ 4 mod 8 at {c['73 low']}, and exactly where n = 0 "
                  f"and π_𝔫³ ≡ −1 mod 4 at {c['73 law']}; controls, π_𝔫³ ≡ 1 for −1: {c['73 ctrl sign']}, the cubic "
                  f"of d = {NEXT[d]}: {c['73 ctrl cubic']}")
        else:
            for key, name, lo, hi in (("U", "U", "4 mod 8", "8 |"), ("W", "W", "8 mod 16", "16 |")):
                line = (f"(74) d = {d}, {name}: {c[key, 'n']} 𝔫, v₂ ≥ {2 if key == 'U' else 3} at {c[key, 'bound']}; "
                        f"{name} ≡ {lo} at {c[key, 'low ok']} of the {c[key, 'low']} where g has no root mod one p_i "
                        f"and one mod the others{', and π_𝔫³ ≡ 1 mod 4' if key == 'W' else ''}; "
                        f"{hi} {name} at {c[key, 'high ok']} of the {c[key, 'high']} where it has no root mod two or "
                        f"more, or four mod one{', or π_𝔫³ ≡ −1 mod 4' if key == 'W' else ''}")
                ck = key + " ctrl"
                line += (f"; control, the quartic of d = {NEXT[d]}: {c[ck, 'low ok']} of {c[ck, 'low']} and "
                         f"{c[ck, 'high ok']} of {c[ck, 'high']}")
                print(line)


if __name__ == "__main__":
    main()
