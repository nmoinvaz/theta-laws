"""Laws 75 and 76: (65) and (66) for twists by products of split primes, through a twisted spin.

With 𝔫 = 𝔭₁⋯𝔭_k, λ_i, U(𝔫) and n as in (72), let an odd number of the p_i be ≡ 3 mod 4, and let f have three roots
mod exactly one of them, p_i, so that n = 1. With L, σ and the spin as in (65), let 𝔓 be the prime of L over 𝔭_i and ϖ
a generator, and

    X = Π_(j ≠ i) (λ_i/𝔭_j)   if p_i ≡ 3 mod 4,        X = Π_(j ≠ i) (λ_j/𝔭_i)   if p_i ≡ 1 mod 4.

There are signs ν_d and ν⁺_d of ϖ mod 4, ν_d that of (65), such that for every generator ϖ

    (75) at d = 11, 19, 67:   U(𝔫) ≡ 4 (mod 8)  ⟺  (σϖ/𝔓) X = ν_d(ϖ) if p_i ≡ 3 mod 4,  = ν⁺_d(ϖ) if p_i ≡ 1 mod 4

At d = 43, 163, let g of (64) have four roots mod p_i and one mod each other p_j. There are signs μ_d and μ⁺_d of
ϖ mod 4, μ_d that of (66), such that

    (76) at d = 43, 163:      16 | U(𝔫)  wherever  (σϖ/𝔓) X = μ_d(ϖ) if p_i ≡ 3 mod 4,  = μ⁺_d(ϖ) if p_i ≡ 1 mod 4

At one prime, X = 1 and (75) and (76) are (65) and (66). ν_d and μ_d are fitted at single primes below --fit as in
heegner12.py and heegner13.py, and ν⁺_d and μ⁺_d at the products of two primes below --fit2, over all eight generators
of 𝔓: for μ, by the 𝔫 with U ≡ 8 mod 16, which force μ = −(σϖ/𝔓) X. All 𝔫 above --fit2, and all over three primes,
are predicted.

The script computes U(𝔫) as heegner16.py does, at both 𝔭₁𝔭₂ and 𝔭₁𝔭̄₂ over each p₁ ≡ 3, p₂ ≡ 1 mod 4 with
p₁p₂ < --max, and at 𝔭₁𝔭₂𝔭₃ over each p₁p₂p₃ < --max3 with an odd number ≡ 3 mod 4, and L, σ and the generators by
PARI as heegner12.py does.

Controls: the other orientation of X, (λ_j/𝔭_i) for (λ_i/𝔭_j); the spin alone, X = 1.

usage: uv run --with numpy --with sympy --with cypari2 python laws/heegner17.py [--max 150000] [--max3 300000]
       [--fit 30000] [--fit2 50000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter

import cypari2

import heegner12
import heegner13
from heegner import CURVES, primes
from heegner11 import nroots, quartic
from heegner12 import field, legendre
from heegner16 import job as ujob

FIELDS = (11, 19, 67, 43, 163)
SPIN = {}


def init():
    global PARI, L
    heegner12.init()
    heegner13.init()
    PARI = cypari2.Pari()
    L = {d: field(PARI, d) for d in FIELDS}


def spins(d, p, r):
    """the 8 (class of ϖ mod 4, spin) at the prime 𝔓 of L over (p, ω − r), as heegner12.py finds them"""
    if (d, p, r) not in SPIN:
        F = L[d]
        bnf, h = F["bnf"], F["h"]
        P = next(P for P in PARI.idealprimedec(bnf, p) if int(PARI.nfeltval(bnf, F["z"] - r, P)) > 0)
        c = next(int(PARI.lift(t)) for t in PARI.polrootsmod(h, p)
                 if int(PARI.nfeltval(bnf, PARI("y") - int(PARI.lift(t)), P)) > 0)   # 𝔓 = (p, y − c)

        def res(x):
            return int(PARI.lift(PARI.Mod(PARI.subst(x, "y", c), p)))

        def cls(x):
            lg = PARI.ideallog(bnf, x, F["bid"])
            return tuple(int(lg[i]) % 2 for i in F["even"])

        w = PARI.lift(PARI.nfbasistoalg(bnf, PARI.bnfisprincipal(bnf, P, 1)[1]))
        gens = []
        for mask in range(1 << len(F["units"])):
            x = w
            for i, u in enumerate(F["units"]):
                if mask >> i & 1:
                    x = PARI.lift(PARI.Mod(x * u, h))
            gens.append((cls(x), legendre(res(PARI.lift(PARI.Mod(PARI.subst(x, "y", F["sig"]), h))), p)))
        SPIN[d, p, r] = gens
    return SPIN[d, p, r]


def job(job):
    if job[0] == "one":
        _, d, p = job
        return ("one",) + ((heegner12.job if d in (11, 19, 67) else heegner13.job)((d, p)) or (d, p, None, None, None))
    _, d, ps, rs, lams, three = job
    _, _, _, U = ujob((d, ps, rs))
    k = len(ps)
    cross = [[legendre(lams[i][0] + lams[i][1] * rs[j], ps[j]) if i != j else 1 for j in range(k)] for i in range(k)]
    return "n", d, ps, U, three, spins(d, ps[three], rs[three] % ps[three]), cross


def v2(n):
    return 99 if n == 0 else (n & -n).bit_length() - 1


def prime_table(pari, d, top, G):
    """per split prime p < top: r, λ = A + Bω generating (p, ω − r) with (λ/√−d) = 1, the roots of f and of g"""
    c = (d + 1) // 4
    _, c4, c6 = CURVES[d]
    out = {}
    for p in range(5, top):
        if p == d or not heegner12.legendre(-d, p) == 1 or not all(p % q for q in range(2, math.isqrt(p) + 1)):
            continue
        r = min(int(pari.lift(x)) for x in pari.polrootsmod(pari(f"x^2 - x + {c}"), p))
        A, B = (int(x) for x in pari(f"qfbsolve(Qfb(1, 1, {c}), {p})"))
        if (A + B * r) % p:
            A, B = A + B, -B
        s = legendre(A + B * (d + 1) // 2, d)
        out[p] = {"r": r, "lam": (s * A, s * B), "f": len(pari.polrootsmod(pari(f"x^3 - 27*{c4}*x - 54*{c6}"), p)),
                  "g": nroots(G, p) if d in (43, 163) else None}
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=150000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--fit", type=int, default=30000)
    ap.add_argument("--fit2", type=int, default=50000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    pari = cypari2.Pari()
    jobs = [("one", d, p) for d in FIELDS for p in primes(d, args.fit)]
    for d in FIELDS:
        T = prime_table(pari, d, max(args.max // 5, args.max3 // 35), quartic(pari, d)[0] if d in (43, 163) else None)

        def wanted(x):                                                   # the prime with three roots, of (75) or (76)
            return x["f"] == 3 if d in (11, 19, 67) else x["g"] == 4

        def rest(x):
            return x["f"] == 0 if d in (11, 19, 67) else x["g"] == 1
        ps = sorted(T)
        tuples = [(p, q) for p, q in itertools.product(ps, ps) if p % 4 == 3 and q % 4 == 1 and p * q < args.max]
        tuples += [t for t in itertools.combinations(ps, 3)
                   if math.prod(t) < args.max3 and sum(p % 4 == 3 for p in t) % 2 == 1]
        for t in tuples:
            xs = [T[p] for p in t]
            if sum(map(wanted, xs)) != 1 or not all(wanted(x) or rest(x) for x in xs):
                continue
            i = next(j for j, x in enumerate(xs) if wanted(x))
            choices = [(xs[1]["r"], 1 - xs[1]["r"])] if len(t) == 2 else [(xs[1]["r"],)]
            for rr in choices[0]:
                rs = (xs[0]["r"], rr) + tuple(x["r"] for x in xs[2:])
                lams = [x["lam"] for x in xs]
                if rr != xs[1]["r"]:                                     # λ of 𝔭̄₂ = (p₂, ω − (1 − r₂))
                    A, B = lams[1]
                    lams[1] = (A + B, -B)
                jobs.append(("n", d, t, rs, lams, i))
    jobs.sort(key=lambda j: -(j[2] if j[0] == "one" else math.prod(j[2])))
    with multiprocessing.Pool(args.jobs, initializer=init) as pool:
        rows = pool.map(job, jobs, chunksize=8)
    print(f"# 𝔫 = 𝔭₁𝔭₂ with p₁ ≡ 3, p₂ ≡ 1 mod 4, p₁p₂ < {args.max:,}, both conjugates of 𝔭₂, and 𝔫 = 𝔭₁𝔭₂𝔭₃ with "
          f"p₁p₂p₃ < {args.max3:,}; ν_d and μ_d fitted at single primes below {args.fit:,}, ν⁺_d and μ⁺_d at 𝔫 "
          f"below {args.fit2:,}")
    for d in FIELDS:
        one = {}
        for row in rows:
            if row[0] == "one" and row[1] == d and row[3] is not None and row[3]:
                _, _, p, U, gens, _ = row
                for k, s in gens:
                    if d in (11, 19, 67):
                        one[k] = s if U % 8 == 4 else -s
                    elif v2(U) == 3:
                        one[k] = -s
        ns = [row for row in rows if row[0] == "n" and row[1] == d]

        def twist(row, orient):
            _, _, ps, U, i, gens, cross = row
            x = 1
            for j in range(len(ps)):
                if j != i:
                    x *= cross[i][j] if orient == 0 else cross[j][i]
            return x
        own = {3: 0, 1: 1}                                               # the orientation of X by p_i mod 4
        tables = {}
        for orient in (0, 1):
            plus, clash = {}, 0
            for row in ns:
                _, _, ps, U, i, gens, cross = row
                if ps[i] % 4 != 1 or len(ps) != 2 or math.prod(ps) >= args.fit2 or U == 0:
                    continue
                x = twist(row, orient)
                for k, s in gens:
                    if d in (11, 19, 67):
                        want = s * x if v2(U) == 2 else -s * x
                    elif v2(U) == 3:
                        want = -s * x
                    else:
                        continue
                    clash += plus.setdefault(k, want) != want
            tables[orient] = (plus, clash)
        c = Counter()
        for row in ns:
            _, _, ps, U, i, gens, cross = row
            m = ps[i] % 4
            if m == 1 and len(ps) == 2 and math.prod(ps) < args.fit2:
                continue
            k, s = gens[0]
            for tag, orient, use in (("law", own[m], True), ("other", 1 - own[m], True), ("alone", own[m], False)):
                table = one if m == 3 else tables[orient][0]
                if k not in table:
                    c[tag, "unseen"] += 1
                    continue
                hit = (s * (twist(row, orient) if use else 1)) == table[k]
                if d in (11, 19, 67):
                    if U:
                        c[tag, "n"] += 1
                        c[tag, "ok"] += hit == (v2(U) == 2)
                    else:
                        c[tag, "zero, differs"] += not hit
                else:
                    c[tag, "n"] += 1
                    c[tag, "match"] += hit
                    c[tag, "match, 16 |"] += hit and U % 16 == 0
                    c[tag, "differ, 8 mod 16"] += not hit and v2(U) == 3
            c["p_i ≡ 3"] += m == 3
            c["three"] += len(ps) == 3
        nt = sum(1 for row in ns)
        if d in (11, 19, 67):
            print(f"(75) d = {d}: ν_d on {len(one)} classes; ν⁺_d on {len(tables[1][0])} classes, {tables[1][1]} "
                  f"generators against; tested at {c['law', 'n'] + c['law', 'zero, differs']} 𝔫 of {nt} "
                  f"({c['p_i ≡ 3']} with p_i ≡ 3 mod 4, {c['three']} over three primes): (σϖ/𝔓) X = ν exactly where "
                  f"U ≡ 4 mod 8 at {c['law', 'ok']} of {c['law', 'n']} with U ≠ 0, and differs at the "
                  f"{c['law', 'zero, differs']} zeros; unseen {c['law', 'unseen']}; controls, the other orientation "
                  f"({tables[0][1]} against in the fit of ν⁺) {c['other', 'ok']} of {c['other', 'n']}, the spin alone "
                  f"{c['alone', 'ok']} of {c['alone', 'n']}")
        else:
            print(f"(76) d = {d}: μ_d on {len(one)} classes; μ⁺_d on {len(tables[1][0])} classes, {tables[1][1]} "
                  f"generators against; tested at {c['law', 'n']} of {nt} 𝔫 "
                  f"({c['p_i ≡ 3']} with p_i ≡ 3 mod 4, {c['three']} over three primes): (σϖ/𝔓) X = μ at "
                  f"{c['law', 'match']}, 16 | U at {c['law', 'match, 16 |']} of them; where it differs U ≡ 8 mod 16 "
                  f"at {c['law', 'differ, 8 mod 16']}; unseen {c['law', 'unseen']}; controls, the other orientation "
                  f"16 | U at {c['other', 'match, 16 |']} of {c['other', 'match']}, the spin alone at "
                  f"{c['alone', 'match, 16 |']} of {c['alone', 'match']}")


if __name__ == "__main__":
    main()
