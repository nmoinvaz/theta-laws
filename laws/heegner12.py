"""Law 65: the next power of 2 in U(p) of (53) at d = 11, 19, 67 is a spin.

With d, E, p, 𝔭 and U(p) as in (53) and f as in (54), let d = 11, 19 or 67 and let f have three roots mod p, so that
4 | U(p) by (54). Let L = K(E[2]), the cyclic cubic extension of K cut out by f, σ a generator of Gal(L/K), and 𝔓 a
prime of L over 𝔭, of degree 1. L has class number 1, and for a generator ϖ of 𝔓 the spin of Friedlander, Iwaniec,
Mazur and Rubin is the quadratic residue symbol (σϖ/𝔓) = ±1. Then there is a sign ν_d(ϖ), depending only on ϖ mod 4,
such that

    (65) U(p) ≡ 4 (mod 8)   exactly where   (σϖ/𝔓) = ν_d(ϖ)

for every generator ϖ of 𝔓. Changing ϖ by a unit changes both sides alike, by quadratic reciprocity. By the product
formula, (σϖ/𝔓)(σ²ϖ/𝔓) = (ϖ, σϖ)₂, a function of ϖ mod 4 too, so one spin carries the global part. The script fits ν_d
on the primes below --fit, over all eight generators of each 𝔓 up to squares of units, and predicts the primes above.

So at d = 11, 19, 67, whether U(p) ≡ 4 mod 8 is decided at every prime: by f's roots at two thirds of the primes
(54), and by a spin at the rest, where it holds at about half. Spins are not Frobenius
classes: Friedlander, Iwaniec, Mazur and Rubin show that over Q they oscillate with p, like the 2-Selmer ranks of the
twists they govern. At d = 43, 163, (64) gives the same power of 2 by a quartic, a Frobenius class.

The script computes U(p) as heegner.py does, at one prime over each p below --max, and L, its units, σ and the
generators by PARI.

Controls: the symbol (u/𝔓) of a unit u of L in place of the spin, fitted and tested the same way; the spin alone.

usage: uv run --with numpy --with cypari2 python laws/heegner12.py [--max 300000] [--fit 30000] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter, defaultdict

import cypari2

from heegner import CURVES, eta2, lval, primes

FIELDS = (11, 19, 67)


def field(pari, d):
    """L = K(E[2]) in the variable y, with z_d, σ, the units mod squares and the classes mod 4"""
    _, c4, c6 = CURVES[d]
    K = pari.nfinit(pari(f"t^2 - t + {(d + 1) // 4}"))
    h = pari.subst(pari.polredabs(pari.rnfequation(K, pari(f"x^3 - 27*{c4}*x - 54*{c6}"))), "x", pari("y"))
    bnf = pari.bnfinit(h, 1)
    assert int(bnf.bnf_get_no()) == 1
    z = pari.lift(pari.nfroots(bnf, pari(f"x^2 - x + {(d + 1) // 4}"))[0])
    sig = next(a for a in pari.nfgaloisconj(bnf) if pari.Mod(pari.subst(z, "y", a) - z, h) == 0 and a != pari("y"))
    units = [pari(-1)] + [pari.lift(pari.nfbasistoalg(bnf, u)) for u in bnf.bnf_get_fu()]
    bid = pari.idealstar(bnf, 4, 1)
    return {"h": h, "bnf": bnf, "z": z, "sig": sig, "units": units, "bid": bid,
            "even": [i for i, c in enumerate(bid.bid_get_cyc()) if int(c) % 2 == 0]}


def init():
    global PARI, L
    PARI = cypari2.Pari()
    L = {d: field(PARI, d) for d in FIELDS}


def legendre(x, p):
    x %= p
    return 0 if x == 0 else (1 if pow(x, (p - 1) // 2, p) == 1 else -1)


def job(job):
    d, p = job
    _, c4, c6 = CURVES[d]
    if len(PARI.polrootsmod(PARI(f"x^3 - 27*{c4}*x - 54*{c6}"), p)) != 3:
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
    gens = []
    for mask in range(1 << len(F["units"])):
        x = w
        for i, u in enumerate(F["units"]):
            if mask >> i & 1:
                x = PARI.lift(PARI.Mod(x * u, h))
        gens.append((cls(x), legendre(res(PARI.lift(PARI.Mod(PARI.subst(x, "y", F["sig"]), h))), p)))
    usym = legendre(res(F["units"][1]), p)
    U = round(p ** 0.25 * abs(lval(d, p, r)[0]) / (math.pi * eta2(d)))
    return d, p, U, gens, usym


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=300000)
    ap.add_argument("--fit", type=int, default=30000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    jobs = sorted(((d, p) for d in FIELDS for p in primes(d, args.max)), key=lambda j: -j[1])
    with multiprocessing.Pool(args.jobs, initializer=init) as pool:
        rows = [x for x in pool.map(job, jobs, chunksize=8) if x]
    print(f"# p < {args.max:,}, p ≡ 3 mod 4 split in K with f of three roots mod p; ν_d fitted below {args.fit:,}")
    for d in FIELDS:
        rs = [x for x in rows if x[0] == d]
        fit, test = [x for x in rs if x[1] < args.fit], [x for x in rs if x[1] >= args.fit]
        nu, clash = {}, 0
        ueta, uclash = defaultdict(Counter), 0
        for _, p, U, gens, usym in fit:
            if U == 0:
                continue
            low = U % 8 == 4
            for k, s in gens:
                want = s if low else -s
                clash += nu.setdefault(k, want) != want
            ueta[gens[0][0]][usym if low else -usym] += 1
        uclash = sum(min(v.values()) for v in ueta.values() if len(v) > 1)
        urule = {k: max(v, key=v.get) for k, v in ueta.items()}
        c = Counter()
        for _, p, U, gens, usym in test:
            k, s = gens[0]
            c["n"] += 1
            c["zero"] += U == 0
            if U == 0:
                c["zero, spin ≠ ν"] += k in nu and s != nu[k]
                continue
            c["4 mod 8"] += U % 8 == 4
            c["unseen"] += k not in nu
            c["law"] += k in nu and (s == nu[k]) == (U % 8 == 4)
            c["unit"] += k in urule and (usym == urule[k]) == (U % 8 == 4)
            c["spin alone"] += (s == 1) == (U % 8 == 4)
        print(f"(65) d = {d}: fit at {len(fit)} p, ν_d on {len(nu)} classes mod 4, {clash} generators against; "
              f"from {args.fit:,}, {c['n']} p, U ≡ 4 mod 8 at {c['4 mod 8']}, U = 0 at {c['zero']} (spin ≠ ν at "
              f"{c['zero, spin ≠ ν']}); (σϖ/𝔓) = ν_d(ϖ) exactly where U ≡ 4 mod 8 at {c['law']} of "
              f"{c['n'] - c['zero']}, classes unseen {c['unseen']}; controls, a unit's symbol fitted the same way "
              f"({uclash} against in the fit) {c['unit']}, the spin alone {c['spin alone']}")


if __name__ == "__main__":
    main()
