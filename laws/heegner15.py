"""Laws 69–71: the next power of 2 in W(p) of (58) at three-root primes, by a spin or by a quartic of d.

With d, p ≡ 1 mod 4, 𝔭 = (p, ω − r), π_𝔭 and W(p) as in (58), f as in (54) and g as in (64), let f have three roots
mod p. With L, σ, 𝔓 and the spin (σϖ/𝔓) as in (65), the twist of (58) is by ±π_𝔭, which is bad at √−d, and the class
of ϖ that matters is the one mod 4√−d, not mod 4.

Let F be the cubic field of f, where d = 𝔞²𝔟, and α a generator of 𝔞, with conjugates α₁, α₂, α₃. Its quartic has
roots Σ_(i<j) ε_i ε_j √(α_i α_j) over the four sign vectors ε of product 1. Up to sign and squares, 𝔞 has two
generators, α and αυ with υ the unit of F; G_d is the quartic of the one whose discriminant has the lower power of 2:

    G_11 = x⁴ − 2x³ − 4x² − 6x − 2,  G_19 = x⁴ − x³ − 2x² − 6x − 2,  G_67 = x⁴ − 2x³ − 32x² − 34x − 46

At 43 and 163 both give one field. G_d is an S4 quartic with cubic resolvent F, as g is in (64), and it has four roots
mod p exactly where 𝔓 splits in L(√α₁, √α₂). At d = 11, 19, 67, v₂(W) ≥ 3 by (58), and there is a sign ν'_d(ϖ) of
ϖ mod 4√−d such that for every generator ϖ of 𝔓

    (69) W(p) ≡ 8 (mod 16)  ⟺  (σϖ/𝔓) = ν'_d(ϖ),                where π_𝔭³ ≡ −1 mod 4
    (70) W(p) ≡ 8 (mod 16) if G_d has no root mod p, 16 | W(p) if it has four,   where π_𝔭³ ≡ 1 mod 4

At d = 43, 163, let g have four roots, so that 16 | W(p) by (64). There is a sign μ'_d(ϖ) of ϖ mod 4√−d such that

    (71) 32 | W(p)  wherever  (σϖ/𝔓) = μ'_d(ϖ),   where π_𝔭³ ≡ 1 mod 4
         32 | W(p)  wherever  G_d has four roots mod p,   where π_𝔭³ ≡ −1 mod 4

So L(φ, 1) ≠ 0 at the p ≡ 1 mod 4 where (69) or (70) gives W ≡ 8 mod 16, about two thirds of those with three roots.
ν'_d and μ'_d are fitted below --fit, over all eight generators of 𝔓 up to squares of units, and predict above. For
μ'_d, a prime with W ≡ 16 mod 32 forces μ'_d = −(σϖ/𝔓). G_d is not fitted: the script builds it from 𝔞 as above.

The script computes W(p) by the L-value of heegner16.py, with the character of heegner5.py, at one prime over each
p below --max, and L, σ and the generators by PARI as heegner12.py does.

Controls: at (69) and the first line of (71), the class of ϖ mod 4, as in (65), in place of mod 4√−d, and the spin
alone; at (70), the other quartic of 𝔞, and G of the next field, 11 → 19 → 67 → 11; at the second line of (71), G
of the other field, 43 ↔ 163, and the same line where π_𝔭³ ≡ 1 mod 4.

usage: uv run --with numpy --with sympy --with cypari2 python laws/heegner15.py [--max 300000] [--fit 100000]
       [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import cypari2

from heegner import CURVES, eta2, isprime
from heegner11 import nroots, quartic
from heegner12 import field, legendre
from heegner16 import lval

FIELDS = (11, 19, 67, 43, 163)
NEXT = {11: 19, 19: 67, 67: 11, 43: 163, 163: 43}


def quartics(pari, d):
    """the quartics of α and of α υ, for a generator α of 𝔞, by the lower power of 2 in the discriminant first"""
    _, c4, c6 = CURVES[d]
    f = pari(f"x^3 - 27*{c4}*x - 54*{c6}")
    F = pari.bnfinit(f, 1)
    A = next(P for P in pari.idealprimedec(F, d) if int(P.pr_get_e()) == 2)
    a0 = pari.nfbasistoalg(F, pari.bnfisprincipal(F, A, 1)[1])
    u = pari.nfbasistoalg(F, F.bnf_get_fu()[0])
    th = pari.polroots(f)
    out = []
    for a in (a0, a0 * u):
        s = [pari.sqrt(pari.subst(pari.lift(a), "x", t)) for t in th]
        G = pari(1)
        for e in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)):
            G *= pari("x") - (e[0] * e[1] * s[0] * s[1] + e[1] * e[2] * s[1] * s[2] + e[0] * e[2] * s[0] * s[2])
        R = pari.round(pari.real(G))
        assert float(pari.vecmax(pari.abs(pari.Vec(G - R)))) < 1e-20
        R = pari.polredabs(R)
        out.append((int(pari.valuation(pari.nfdisc(R), 2)), R))
    return [R for _, R in sorted(out, key=lambda t: t[0])]


def init():
    global PARI, L, G
    PARI = cypari2.Pari()
    PARI.allocatemem(10 ** 9, silent=True)
    L, G = {}, {}
    for d in FIELDS:
        F = field(PARI, d)
        sd = PARI.lift(PARI.Mod(2 * F["z"] - 1, F["h"]))                # √−d in L
        F["bid2"] = PARI.idealstar(F["bnf"], PARI.idealmul(F["bnf"], 4, sd), 1)
        F["even2"] = [i for i, c in enumerate(F["bid2"].bid_get_cyc()) if int(c) % 2 == 0]
        L[d] = F
        G[d] = quartic(PARI, d)[0]


def job(job):
    d, p = job
    c = (d + 1) // 4
    r = min(int(PARI.lift(x)) for x in PARI.polrootsmod(PARI(f"x^2 - x + {c}"), p))
    A, B = (int(x) for x in PARI(f"qfbsolve(Qfb(1, 1, {c}), {p})"))
    if (A + B * r) % p:
        A, B = A + B, -B
    s = legendre(A + B * (d + 1) // 2, d)
    A, B = s * A, s * B                                                  # π_𝔭, of trace a_p
    x, y = 1, 0
    for _ in range(3):
        x, y = (x * A - c * y * B) % 4, (x * B + y * A + y * B) % 4
    plus = (x, y) == (1, 0)                                              # π_𝔭³ ≡ 1 mod 4
    _, c4, c6 = CURVES[d]
    if len(PARI.polrootsmod(PARI(f"x^3 - 27*{c4}*x - 54*{c6}"), p)) != 3:
        return None
    ng = nroots(G[d], p)
    W = round((d * p) ** 0.25 * abs(lval(d, [p], [r], 1)) / (math.pi * eta2(d)))
    if (d in (11, 19, 67) and plus) or (d in (43, 163) and ng != 4):
        return d, p, W, plus, ng, None                                   # no spin needed
    F = L[d]
    bnf, h = F["bnf"], F["h"]
    P = next(P for P in PARI.idealprimedec(bnf, p) if int(PARI.nfeltval(bnf, F["z"] - r, P)) > 0)
    cp = next(int(PARI.lift(t)) for t in PARI.polrootsmod(h, p)
              if int(PARI.nfeltval(bnf, PARI("y") - int(PARI.lift(t)), P)) > 0)   # 𝔓 = (p, y − cp)

    def res(x):
        return int(PARI.lift(PARI.Mod(PARI.subst(x, "y", cp), p)))

    def cls(x, bid, even):
        lg = PARI.ideallog(bnf, x, F[bid])
        return tuple(int(lg[i]) % 2 for i in F[even])

    w = PARI.lift(PARI.nfbasistoalg(bnf, PARI.bnfisprincipal(bnf, P, 1)[1]))
    gens = []
    for mask in range(1 << len(F["units"])):
        x = w
        for i, u in enumerate(F["units"]):
            if mask >> i & 1:
                x = PARI.lift(PARI.Mod(x * u, h))
        spin = legendre(res(PARI.lift(PARI.Mod(PARI.subst(x, "y", F["sig"]), h))), p)
        gens.append((cls(x, "bid2", "even2"), cls(x, "bid", "even"), spin))
    return d, p, W, plus, ng, gens


def v2(n):
    return 99 if n == 0 else (n & -n).bit_length() - 1


def fit_spin(fit, low, kc):
    """ν with low ⟺ spin = ν(class), over all generators; returns ν and the generators against"""
    nu, clash = {}, 0
    for _, p, W, _, _, gens in fit:
        if W == 0:
            continue
        for g in gens:
            want = g[2] if low(W) else -g[2]
            clash += nu.setdefault(g[kc], want) != want
    return nu, clash


def fit_one(fit, kc):
    """μ forced by the primes with W ≡ 16 mod 32 to be minus the spin, over all generators"""
    mu, clash = {}, 0
    for _, p, W, _, _, gens in fit:
        if W and v2(W) == 4:
            for g in gens:
                clash += mu.setdefault(g[kc], -g[2]) != -g[2]
    return mu, clash


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=300000)
    ap.add_argument("--fit", type=int, default=100000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.set_real_precision(120)
    Q = {d: quartics(pari, d) for d in FIELDS}
    jobs = sorted(((d, p) for d in FIELDS for p in range(5, args.max, 4)
                   if p != d and legendre(-d, p) == 1 and isprime(p)), key=lambda j: -j[1])
    with multiprocessing.Pool(args.jobs, initializer=init) as pool:
        rows = [x for x in pool.map(job, jobs, chunksize=8) if x]
    print(f"# p < {args.max:,}, p ≡ 1 mod 4 split in K with f of three roots mod p; ν'_d and μ'_d fitted below "
          f"{args.fit:,}")
    for d in FIELDS:
        print(f"# G_{d} = {Q[d][0]}, of discriminant {pari.nfdisc(Q[d][0])}; the other quartic of 𝔞 {Q[d][1]}")

    nfs = {}

    def nr(g, p):
        """the roots of g mod p, or at a p that divides the index, the primes of degree 1 over p"""
        if int(pari.poldisc(g)) % p:
            return len(pari.polrootsmod(g, p))
        nf = nfs.setdefault(str(g), pari.nfinit(g))
        return sum(int(P.pr_get_f()) == 1 and int(P.pr_get_e()) == 1 for P in pari.idealprimedec(nf, p))
    for d in FIELDS:
        if d in (11, 19, 67):
            rs = [x for x in rows if x[0] == d and not x[3]]
            fit = [x for x in rs if x[1] < args.fit]
            test = [x for x in rs if x[1] >= args.fit]
            low = 3
            nu, clash = fit_spin(fit, lambda W: v2(W) == low, 0)
            nu4, clash4 = fit_spin(fit, lambda W: v2(W) == low, 1)
            c = Counter()
            for _, p, W, _, _, gens in test:
                g = gens[0]
                c["n"] += 1
                c["bound"] += v2(W) >= 3
                c["low"] += v2(W) == low
                if W == 0:
                    c["zero"] += 1
                    c["zero, differs"] += g[0] in nu and g[2] != nu[g[0]]
                    continue
                c["law"] += g[0] in nu and (g[2] == nu[g[0]]) == (v2(W) == low)
                c["mod 4"] += g[1] in nu4 and (g[2] == nu4[g[1]]) == (v2(W) == low)
                c["alone"] += (g[2] == 1) == (v2(W) == low)
            print(f"(69) d = {d}: π_𝔭³ ≡ −1 mod 4; fit at {len(fit)} p, ν'_d on {len(nu)} classes mod 4√−d, "
                  f"{clash} generators against; from {args.fit:,}, {c['n']} p, v₂(W) ≥ 3 at {c['bound']}, "
                  f"W ≡ 8 mod 16 at {c['low']}, W = 0 at {c['zero']} (spin ≠ ν' at {c['zero, differs']}); "
                  f"(σϖ/𝔓) = ν'_d(ϖ) exactly where W ≡ 8 mod 16 at {c['law']} of {c['n'] - c['zero']}; controls, "
                  f"classes mod 4 ({clash4} against in the fit) {c['mod 4']}, the spin alone {c['alone']}")
            c = Counter()
            for dd, p, W, plus, _, _ in rows:
                if dd != d or not plus:
                    continue
                k = nr(Q[d][0], p)
                c["n"] += 1
                c["bound"] += v2(W) >= 3
                c["roots", k] += 1
                c["law"] += (k == 4) == (W % 16 == 0)
                c["zero, four"] += W == 0 and k == 4
                c["zero"] += W == 0
                c["other"] += (nr(Q[d][1], p) == 4) == (W % 16 == 0)
                c["next"] += (nr(Q[NEXT[d]][0], p) == 4) == (W % 16 == 0)
            print(f"(70) d = {d}: π_𝔭³ ≡ 1 mod 4, {c['n']} p, v₂(W) ≥ 3 at {c['bound']}; G_d has no root at "
                  f"{c['roots', 0]} and four at {c['roots', 4]}; W ≡ 8 mod 16 if none, 16 | W if four, at {c['law']} "
                  f"of {c['n']}; the {c['zero']} zeros all at four: {c['zero'] == c['zero, four']}; controls, the "
                  f"other quartic of 𝔞 {c['other']}, G_{NEXT[d]} {c['next']}")
            continue
        rs = [x for x in rows if x[0] == d and x[3] and x[4] == 4]
        fit = [x for x in rs if x[1] < args.fit]
        test = [x for x in rs if x[1] >= args.fit]
        mu, clash = fit_one(fit, 0)
        mu4, clash4 = fit_one(fit, 1)
        c = Counter()
        for _, p, W, _, _, gens in test:
            g = gens[0]
            c["n"] += 1
            c["bound"] += W % 16 == 0
            if g[0] not in mu:
                c["unseen"] += 1
            elif g[2] == mu[g[0]]:
                c["match"] += 1
                c["match, 32 |"] += W % 32 == 0
            else:
                c["differ, 16 mod 32"] += W != 0 and v2(W) == 4
            c["alone"] += g[2] == 1
            c["alone, 32 |"] += g[2] == 1 and W % 32 == 0
            if g[1] in mu4 and g[2] == mu4[g[1]]:
                c["mod 4"] += 1
                c["mod 4, 32 |"] += W % 32 == 0
        print(f"(71) d = {d}: g with four roots and π_𝔭³ ≡ 1 mod 4; fit at {len(fit)} p, μ'_d forced on "
              f"{len(mu)} classes mod 4√−d, {clash} generators against; from {args.fit:,}, {c['n']} p, "
              f"16 | W at {c['bound']}; (σϖ/𝔓) = μ'_d(ϖ) at {c['match']}, 32 | W at {c['match, 32 |']} of "
              f"them; where it differs W ≡ 16 mod 32 at {c['differ, 16 mod 32']}; unseen {c['unseen']}; "
              f"controls, classes mod 4 ({clash4} against in the fit) 32 | W at {c['mod 4, 32 |']} of "
              f"{c['mod 4']}, the spin alone at {c['alone, 32 |']} of {c['alone']}")
        c = Counter()
        for dd, p, W, plus, ng, _ in rows:
            if dd != d or ng != 4:
                continue
            k, o = nr(Q[d][0], p), nr(Q[NEXT[d]][0], p)
            if plus:
                c["plus, four"] += k == 4
                c["plus, four, 32 |"] += k == 4 and W % 32 == 0
                continue
            c["n"] += 1
            c["bound"] += W % 16 == 0
            c["four"] += k == 4
            c["four, 32 |"] += k == 4 and W % 32 == 0
            c["none, 16 mod 32"] += k == 0 and W != 0 and v2(W) == 4
            c["none"] += k == 0
            c["other"] += o == 4
            c["other, 32 |"] += o == 4 and W % 32 == 0
        print(f"(71) d = {d}: g with four roots and π_𝔭³ ≡ −1 mod 4, {c['n']} p, 16 | W at {c['bound']}; G_d has "
              f"four roots at {c['four']}, 32 | W at {c['four, 32 |']} of them; where it has none W ≡ 16 mod 32 at "
              f"{c['none, 16 mod 32']} of {c['none']}; controls, G_{NEXT[d]} with four roots: 32 | W at "
              f"{c['other, 32 |']} of {c['other']}; G_d with four roots where π_𝔭³ ≡ 1 mod 4: at "
              f"{c['plus, four, 32 |']} of {c['plus, four']}")


if __name__ == "__main__":
    main()
