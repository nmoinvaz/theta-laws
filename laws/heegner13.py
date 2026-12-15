"""Law 66: 16 | U(p) of (53) at d = 43, 163 where the quartic of (64) has four roots and a spin matches.

With d, E, p, 𝔭 and U(p) as in (53), f as in (54) and g the quartic of (64), let d = 43 or 163 and let g have four
roots mod p, so that f has three and 8 | U(p) by (64). With L = K(E[2]), σ, 𝔓 and the spin (σϖ/𝔓) as in (65), there
is a sign μ_d(ϖ), depending only on ϖ mod 4, such that

    (66) 16 | U(p)   wherever   (σϖ/𝔓) = μ_d(ϖ)

for every generator ϖ of 𝔓. Where the spin differs from μ_d, U(p) ≡ 8 mod 16 at about half of the primes, and no
rule is known. The script fits μ_d on the primes below --fit where U ≡ 8 mod 16, over all eight generators of each 𝔓
up to squares of units, as such a prime forces μ_d = −spin, and predicts the primes above.

The script computes U(p) as heegner.py does, at one prime over each p below --max, and L, its units, σ and the
generators by PARI, as heegner12.py does.

Controls: the symbol (θ/𝔓) of a root θ of f in L in place of the spin, fitted and tested the same way; the spin
alone. A unit's symbol is no control here: by reciprocity it is a function of ϖ mod 4, so its fit predicts nothing.

usage: uv run --with numpy --with cypari2 python laws/heegner13.py [--max 300000] [--fit 30000] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import cypari2

from heegner import CURVES, eta2, lval, primes
from heegner12 import field, legendre

FIELDS = (43, 163)
QUARTIC = {43: "x^4 - 2*x - 1", 163: "x^4 - 2*x^2 - 2*x - 2"}            # g of (64)


def init():
    global PARI, L, THETA
    PARI = cypari2.Pari()
    L = {d: field(PARI, d) for d in FIELDS}
    THETA = {d: PARI.lift(PARI.nfroots(L[d]["bnf"], PARI(f"x^3 - 27*{CURVES[d][1]}*x - 54*{CURVES[d][2]}"))[0])
             for d in FIELDS}


def job(job):
    d, p = job
    if len(PARI.polrootsmod(PARI(QUARTIC[d]), p)) != 4:
        return None
    F = L[d]
    bnf, h = F["bnf"], F["h"]
    r = next(x for x in range(p) if (x * x - x + (d + 1) // 4) % p == 0)
    P = next(P for P in PARI.idealprimedec(bnf, p) if int(PARI.nfeltval(bnf, F["z"] - r, P)) > 0)
    c = next(int(PARI.lift(t)) for t in PARI.polrootsmod(h, p)
             if int(PARI.nfeltval(bnf, PARI("y") - int(PARI.lift(t)), P)) > 0)   # 𝔓 = (p, y − c)

    def res(x):
        return int(PARI.lift(PARI.Mod(PARI.subst(x, "y", c), p)))

    def cls(x):
        lg = PARI.ideallog(bnf, x, F["bid"])
        return tuple(int(lg[i]) % 2 for i in F["even"])

    w = PARI.lift(PARI.nfbasistoalg(bnf, PARI.bnfisprincipal(bnf, P, 1)[1]))
    gens = []                                                            # (class of ϖ mod 4, spin) per generator
    for mask in range(1 << len(F["units"])):
        x = w
        for i, u in enumerate(F["units"]):
            if mask >> i & 1:
                x = PARI.lift(PARI.Mod(x * u, h))
        gens.append((cls(x), legendre(res(PARI.lift(PARI.Mod(PARI.subst(x, "y", F["sig"]), h))), p)))
    tsym = legendre(res(THETA[d]), p)                                   # the control, (θ/𝔓)
    U = round(p ** 0.25 * abs(lval(d, p, r)[0]) / (math.pi * eta2(d)))
    return d, p, U, gens, tsym


def v2(n):
    return (n & -n).bit_length() - 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=300000)
    ap.add_argument("--fit", type=int, default=30000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    jobs = sorted(((d, p) for d in FIELDS for p in primes(d, args.max)), key=lambda j: -j[1])
    with multiprocessing.Pool(args.jobs, initializer=init) as pool:
        rows = [x for x in pool.map(job, jobs, chunksize=8) if x]
    print(f"# p < {args.max:,}, p ≡ 3 mod 4 split in K with g of four roots mod p; μ_d fitted below {args.fit:,}")
    for d in FIELDS:
        rs = [x for x in rows if x[0] == d]
        fit, test = [x for x in rs if x[1] < args.fit], [x for x in rs if x[1] >= args.fit]
        mu, clash, trule, tclash, nfit = {}, 0, {}, 0, 0
        for _, p, U, gens, tsym in fit:
            if U == 0 or v2(U) != 3:                                     # only U ≡ 8 mod 16 says anything
                continue
            nfit += 1
            for k, s in gens:
                clash += mu.setdefault(k, -s) != -s
            tclash += trule.setdefault(gens[0][0], -tsym) != -tsym
        c = Counter()
        for _, p, U, gens, tsym in test:
            k, s = gens[0]
            c["n"] += 1
            c["zero"] += U == 0
            c["8 mod 16"] += U != 0 and v2(U) == 3
            c["unseen"] += k not in mu
            c["same"] += len({k2 in mu and s2 == mu[k2] for k2, s2 in gens}) == 1
            if k in mu and s == mu[k]:
                c["match"] += 1
                c["match, 16 |"] += U % 16 == 0
                c["match, zero"] += U == 0
            else:
                c["other, 8 mod 16"] += U != 0 and v2(U) == 3
            if k in trule and tsym == trule[k]:
                c["theta"] += 1
                c["theta, 16 |"] += U % 16 == 0
            if s == 1:
                c["alone"] += 1
                c["alone, 16 |"] += U % 16 == 0
        print(f"(66) d = {d}: fit at {len(fit)} p, {nfit} with U ≡ 8 mod 16, μ_d on {len(mu)} classes mod 4, "
              f"{clash} generators against; from {args.fit:,}, {c['n']} p, U ≡ 8 mod 16 at {c['8 mod 16']}, U = 0 "
              f"at {c['zero']}; (σϖ/𝔓) = μ_d(ϖ) at {c['match']}, 16 | U at {c['match, 16 |']} of them "
              f"({c['match, zero']} zeros); spin ≠ μ_d and U ≡ 8 mod 16 at {c['other, 8 mod 16']}; the eight "
              f"generators agree at {c['same']}, classes unseen {c['unseen']}; controls, (θ/𝔓) fitted the same way "
              f"({tclash} against in the fit) 16 | U at {c['theta, 16 |']} of {c['theta']}, the spin alone "
              f"at {c['alone, 16 |']} of {c['alone']}")


if __name__ == "__main__":
    main()
