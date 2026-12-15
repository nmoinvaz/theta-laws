"""Laws 88–90: (69)–(71) for twists by products of split primes, where W(𝔫) of (72) is defined.

With 𝔫 = 𝔭₁⋯𝔭_k, λ_i, π_𝔫 = Π λ_i, W(𝔫) and n as in (72), let an even number of the p_i be ≡ 3 mod 4. At d = 11, 19,
67 let f have three roots mod exactly one of them, p_i, so that n = 1 and 8 | W(𝔫) by (73). With G_d of (70),

    (88) W(𝔫) ≡ 8 (mod 16) if G_d has no root mod p_i, 16 | W(𝔫) if it has four,   where π_𝔫³ ≡ 1 mod 4

With L, σ, 𝔓 over 𝔭_i, ϖ and X as in (75), there are signs ν'⁺_d and ν'³_d of ϖ mod 4√−d such that for every ϖ

    (89) W(𝔫) ≡ 8 (mod 16)  ⟺  (σϖ/𝔓) X = ν'_d(ϖ)   if p_i ≡ 1 mod 4, π_i³ ≡ −1,    where π_𝔫³ ≡ −1 mod 4
                                          = ν'⁺_d(ϖ)  if p_i ≡ 1 mod 4, π_i³ ≡ 1,
                                          = ν'³_d(ϖ)  if p_i ≡ 3 mod 4,

with ν'_d that of (69), π_i = λ_i. At d = 43, 163 let g of (64) have four roots mod p_i and one mod the others. Then

    (90) 32 | W(𝔫) wherever G_d has four roots mod p_i,   where π_𝔫³ ≡ −1 mod 4

At one prime, X = 1, and these are (70), (69) and the second line of (71). ν'_d is fitted at single primes below
--fit as in heegner15.py, and ν'⁺_d and ν'³_d at the pairs below --fit2, over all eight generators of 𝔓; every 𝔫
above --fit2, and all over three primes, are predicted.

The script computes W(𝔫) as heegner16.py does, at both 𝔭₁𝔭₂ and 𝔭₁𝔭̄₂ over each p₁ ≡ p₂ mod 4 with p₁p₂ < --max, and at
𝔭₁𝔭₂𝔭₃ over each p₁p₂p₃ < --max3 with an even number ≡ 3 mod 4, and L, σ and the generators by PARI as heegner15.py
does.

Controls: in (88), the condition on π_i³ for π_𝔫³, and G of the next field, 11 → 19 → 67 → 11; in (89), classes mod 4
for mod 4√−d, and the spin alone; in (90), the same line where π_𝔫³ ≡ 1, and G of the other field, 43 ↔ 163.

usage: uv run --with numpy --with sympy --with cypari2 python laws/heegner20.py [--max 150000] [--max3 300000]
       [--fit 100000] [--fit2 50000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter

import cypari2

import heegner15
from heegner import CURVES, isprime
from heegner11 import nroots
from heegner12 import legendre
from heegner16 import job as wjob
from heegner16 import mul4

FIELDS = (11, 19, 67, 43, 163)
NEXT = {11: 19, 19: 67, 67: 11, 43: 163, 163: 43}
GENS = {}


def init():
    heegner15.init()


def gens(d, p, r):
    """the 8 (class of ϖ mod 4√−d, class mod 4, spin) at the prime 𝔓 of L over (p, ω − r)"""
    if (d, p, r) in GENS:
        return GENS[d, p, r]
    P_, F = heegner15.PARI, heegner15.L[d]
    bnf, h = F["bnf"], F["h"]
    P = next(P for P in P_.idealprimedec(bnf, p) if int(P_.nfeltval(bnf, F["z"] - r, P)) > 0)
    cp = next(int(P_.lift(t)) for t in P_.polrootsmod(h, p)
              if int(P_.nfeltval(bnf, P_("y") - int(P_.lift(t)), P)) > 0)   # 𝔓 = (p, y − cp)

    def res(x):
        return int(P_.lift(P_.Mod(P_.subst(x, "y", cp), p)))

    def cls(x, bid, even):
        lg = P_.ideallog(bnf, x, F[bid])
        return tuple(int(lg[i]) % 2 for i in F[even])

    w = P_.lift(P_.nfbasistoalg(bnf, P_.bnfisprincipal(bnf, P, 1)[1]))
    out = []
    for mask in range(1 << len(F["units"])):
        x = w
        for i, u in enumerate(F["units"]):
            if mask >> i & 1:
                x = P_.lift(P_.Mod(x * u, h))
        spin = legendre(res(P_.lift(P_.Mod(P_.subst(x, "y", F["sig"]), h))), p)
        out.append((cls(x, "bid2", "even2"), cls(x, "bid", "even"), spin))
    GENS[d, p, r] = out
    return out


def cube(d, x):
    """π³ mod 4 as +1, −1, or 0 if neither"""
    y = mul4(d, mul4(d, x, x), x)
    return 1 if y == (1, 0) else (-1 if y == (3, 0) else 0)


def job(job):
    if job[0] == "one":
        return ("one",) + (heegner15.job(job[1:]) or (job[1], job[2], None, None, None, None))
    _, d, ps, rs, lams, i = job
    _, _, _, W = wjob((d, ps, rs))
    k = len(ps)
    cross = [[legendre(lams[a][0] + lams[a][1] * rs[b], ps[b]) if a != b else 1 for b in range(k)] for a in range(k)]
    g = gens(d, ps[i], rs[i] % ps[i]) if d in (11, 19, 67) else None
    return "n", d, ps, W, i, g, cross, lams


def triples(ps, top):
    """p₁ < p₂ < p₃ from ps with p₁p₂p₃ < top"""
    for i, p in enumerate(ps):
        if p ** 3 >= top:
            return
        for j in range(i + 1, len(ps)):
            q = ps[j]
            if p * q * q >= top:
                break
            for s in ps[j + 1:]:
                if p * q * s >= top:
                    break
                yield p, q, s


def v2(n):
    return 99 if n == 0 else (n & -n).bit_length() - 1


def prime_table(pari, d, top, Q):
    """per split p < top: r, λ with (λ/√−d) = 1, the roots of f, g, G_d and G of the next field"""
    c = (d + 1) // 4
    _, c4, c6 = CURVES[d]
    out = {}
    for p in range(5, top):
        if p == d or not isprime(p) or legendre(-d, p) != 1:
            continue
        r = min(int(pari.lift(x)) for x in pari.polrootsmod(pari(f"x^2 - x + {c}"), p))
        A, B = (int(x) for x in pari(f"qfbsolve(Qfb(1, 1, {c}), {p})"))
        if (A + B * r) % p:
            A, B = A + B, -B
        s = legendre(A + B * (d + 1) // 2, d)
        out[p] = {"r": r, "lam": (s * A, s * B), "f": len(pari.polrootsmod(pari(f"x^3 - 27*{c4}*x - 54*{c6}"), p)),
                  "g": nroots(Q["g"], p) if d in (43, 163) else None, "G": nroots(Q["G"], p),
                  "Gn": nroots(Q["Gn"], p)}
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=150000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--fit", type=int, default=100000)
    ap.add_argument("--fit2", type=int, default=50000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    pari = cypari2.Pari()
    from heegner11 import quartic
    QG = {d: heegner15.quartics(pari, d)[0] for d in FIELDS}
    jobs = [("one", d, p) for d in (11, 19, 67) for p in range(5, args.fit, 4)
            if p != d and legendre(-d, p) == 1 and isprime(p)]
    tables = {}
    for d in FIELDS:
        Q = {"G": QG[d], "Gn": QG[NEXT[d]], "g": quartic(pari, d)[0] if d in (43, 163) else None}
        T = prime_table(pari, d, max(args.max // 5, args.max3 // 35), Q)
        tables[d] = T

        def wanted(x):
            return x["f"] == 3 if d in (11, 19, 67) else x["g"] == 4

        def rest(x):
            return x["f"] == 0 if d in (11, 19, 67) else x["g"] == 1
        ps = sorted(T)
        tuples = [(p, q) for p, q in itertools.combinations(ps, 2) if p % 4 == q % 4 and p * q < args.max]
        tuples += [t for t in triples(ps, args.max3) if sum(p % 4 == 3 for p in t) % 2 == 0]
        for t in tuples:
            xs = [T[p] for p in t]
            if sum(map(wanted, xs)) != 1 or not all(wanted(x) or rest(x) for x in xs):
                continue
            i = next(j for j, x in enumerate(xs) if wanted(x))
            choices = (xs[1]["r"], 1 - xs[1]["r"]) if len(t) == 2 else (xs[1]["r"],)
            for rr in choices:
                rs = (xs[0]["r"], rr) + tuple(x["r"] for x in xs[2:])
                lams = [x["lam"] for x in xs]
                if rr != xs[1]["r"]:                                     # λ of 𝔭̄₂ = (p₂, ω − (1 − r₂))
                    A, B = lams[1]
                    lams[1] = (A + B, -B)
                jobs.append(("n", d, t, rs, tuple(lams), i))
    jobs.sort(key=lambda j: -(j[2] if j[0] == "one" else math.prod(j[2])))
    with multiprocessing.Pool(args.jobs, initializer=init) as pool:
        rows = pool.map(job, jobs, chunksize=8)
    print(f"# 𝔫 = 𝔭₁𝔭₂ with p₁ ≡ p₂ mod 4, p₁p₂ < {args.max:,}, both conjugates of 𝔭₂, and 𝔫 = 𝔭₁𝔭₂𝔭₃ with "
          f"p₁p₂p₃ < {args.max3:,} and an even number ≡ 3 mod 4; ν'_d fitted at single primes below {args.fit:,}, "
          f"ν'⁺_d and ν'³_d at 𝔫 below {args.fit2:,}")

    for d in FIELDS:
        ns = [row for row in rows if row[0] == "n" and row[1] == d]
        pn = {}
        for row in ns:
            _, _, ps, W, i, g, cross, lams = row
            x = (1, 0)
            for la in lams:
                x = mul4(d, x, la)
            pn[id(row)] = cube(d, x)
        if d in (43, 163):
            c = Counter()
            for row in ns:
                _, _, ps, W, i, g, cross, lams = row
                x = tables[d][ps[i]]
                key = "minus" if pn[id(row)] == -1 else "plus"
                c[key, "n"] += 1
                c[key, "four"] += x["G"] == 4
                c[key, "four, 32 |"] += x["G"] == 4 and W % 32 == 0
                c[key, "next four"] += x["Gn"] == 4
                c[key, "next four, 32 |"] += x["Gn"] == 4 and W % 32 == 0
                c[key, "16 |"] += W % 16 == 0
            print(f"(90) d = {d}: {c['minus', 'n']} 𝔫 with π_𝔫³ ≡ −1, 16 | W at {c['minus', '16 |']}; G_d with four "
                  f"roots mod p_i at {c['minus', 'four']}, 32 | W at {c['minus', 'four, 32 |']} of them; controls, "
                  f"π_𝔫³ ≡ 1: 32 | W at {c['plus', 'four, 32 |']} of {c['plus', 'four']}; G_{NEXT[d]}: 32 | W at "
                  f"{c['minus', 'next four, 32 |']} of {c['minus', 'next four']}")
            continue
        c = Counter()
        for row in ns:
            _, _, ps, W, i, g, cross, lams = row
            x = tables[d][ps[i]]
            li = cube(d, lams[i])
            for tag, cond in (("law", pn[id(row)] == 1), ("π_i³", li == 1)):
                if not cond:
                    continue
                c[tag, "n"] += 1
                c[tag, "ok"] += (x["G"] == 0 and W % 16 == 8) or (x["G"] == 4 and W % 16 == 0)
                c[tag, "next"] += (x["Gn"] == 0 and W % 16 == 8) or (x["Gn"] == 4 and W % 16 == 0)
                c[tag, "zero"] += W == 0
                c[tag, "zero, four"] += W == 0 and x["G"] == 4
                c[tag, "none"] += x["G"] == 0
        print(f"(88) d = {d}: {c['law', 'n']} 𝔫 with π_𝔫³ ≡ 1, G_d with no root mod p_i at {c['law', 'none']}; the law "
              f"at {c['law', 'ok']}; the {c['law', 'zero']} zeros at four roots: "
              f"{c['law', 'zero'] == c['law', 'zero, four']}; controls, π_i³ ≡ 1 for π_𝔫³: {c['π_i³', 'ok']} of "
              f"{c['π_i³', 'n']}, G_{NEXT[d]}: {c['law', 'next']} of {c['law', 'n']}")

        one = {}
        for row in rows:
            if row[0] == "one" and row[1] == d and row[6] is not None and row[3] and not row[4]:
                _, _, p, W, _, _, gs = row
                for k2, _, s in gs:
                    one[k2] = s if v2(W) == 3 else -s

        def twist(row):
            _, _, ps, W, i, g, cross, lams = row
            x = 1
            for j in range(len(ps)):
                if j != i:
                    x *= cross[i][j] if ps[i] % 4 == 3 else cross[j][i]
            return x

        def sub(row):
            _, _, ps, W, i, g, cross, lams = row
            if ps[i] % 4 == 3:
                return "3"
            return "-" if cube(d, lams[i]) == -1 else "+"
        minus = [row for row in ns if pn[id(row)] == -1]
        fitted = {}
        for kc in (0, 1):
            for s_ in ("+", "3"):
                tab, clash = {}, 0
                for row in minus:
                    _, _, ps, W, i, g, cross, lams = row
                    if sub(row) != s_ or len(ps) != 2 or math.prod(ps) >= args.fit2 or W == 0:
                        continue
                    x = twist(row)
                    for gg in g:
                        want = gg[2] * x if v2(W) == 3 else -gg[2] * x
                        clash += tab.setdefault(gg[kc], want) != want
                fitted[kc, s_] = (tab, clash)
        c = Counter()
        for row in minus:
            _, _, ps, W, i, g, cross, lams = row
            s_ = sub(row)
            if s_ != "-" and len(ps) == 2 and math.prod(ps) < args.fit2:
                continue
            for tag, kc, use in (("law", 0, True), ("mod 4", 1, True), ("alone", 0, False)):
                if s_ == "-" and kc == 1:
                    continue                                             # ν'_d is fitted mod 4√−d only
                table = one if s_ == "-" else fitted[kc, s_][0]
                gg = g[0]
                if gg[kc] not in table:
                    c[tag, "unseen"] += 1
                    continue
                hit = gg[2] * (twist(row) if use else 1) == table[gg[kc]]
                if W:
                    c[tag, s_, "n"] += 1
                    c[tag, s_, "ok"] += hit == (v2(W) == 3)
                else:
                    c[tag, s_, "zero, differs"] += not hit
                    c[tag, s_, "zero"] += 1
            c["three"] += len(ps) == 3
        parts = []
        for s_, nm in (("-", "π_i³ ≡ −1 (ν'_d)"), ("+", "π_i³ ≡ 1 (ν'⁺_d)"), ("3", "p_i ≡ 3 (ν'³_d)")):
            parts.append(f"{nm}: {c['law', s_, 'ok']} of {c['law', s_, 'n']}, zeros {c['law', s_, 'zero']} all where "
                         f"the sides differ: {c['law', s_, 'zero'] == c['law', s_, 'zero, differs']}")
        print(f"(89) d = {d}: ν'_d on {len(one)} classes; ν'⁺_d on {len(fitted[0, '+'][0])}, ν'³_d on "
              f"{len(fitted[0, '3'][0])}, {fitted[0, '+'][1] + fitted[0, '3'][1]} generators against; tested, "
              f"{c['three']} over three primes: " + "; ".join(parts) + f"; unseen {c['law', 'unseen']}; controls, "
              f"classes mod 4 ({fitted[1, '+'][1] + fitted[1, '3'][1]} against in the fit) "
              f"{c['mod 4', '+', 'ok'] + c['mod 4', '3', 'ok']} of {c['mod 4', '+', 'n'] + c['mod 4', '3', 'n']}, "
              f"the spin alone {sum(c['alone', s_, 'ok'] for s_ in '-+3')} of "
              f"{sum(c['alone', s_, 'n'] for s_ in '-+3')}")


if __name__ == "__main__":
    main()
