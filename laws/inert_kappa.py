"""κ(q) of the law (256) at scale: from the formula of proofs/inert-kappa.md, with no ellrank.

For d in {11, 19, 43, 67, 163}, q inert in K = Q(√−d) with P_E ∈ 2E(F_q), ξ_E the class of the point P_E, F = L(√ξ_E)
(fixed for d), ξ' the class of G_q other than 0 and ξ_E, α ∈ F(S, 2), S = {2, d, q}, with N_{F/L}(α) ≡ ξ', and H a point
of E(F_q) with 2H = P_E:

  κ(q) = ℓ_2(−q) + [α < 0] + [(−q, α)_{𝔔_1} (−q, α)_{𝔔_2} = −1] + [H ∉ 2E(F_q)],

with 𝔔_i the prime of F over the prime of L of degree i over q aligned with H (inert_base.py, Theorem 3). It is the
bit [s(q*) = 2] of ellrank at the twist by q* = −q or −4q (read as q if q ≡ 3 mod 4, 4q otherwise).

Parts:
  scan     κ(q) for every inert q in [QLO, QHI] with P_E ∈ 2E(F_q), by the formula alone, at one α. With --nalpha > 1
           the formula is evaluated at that many solutions α of the norm equation, which must agree, and each α is
           checked by nffactor (N(α) ≡ ξ') and idealfactor (even valuation outside S). Output: the number of q, the
           share of κ = 1 against the bound, by q mod 8, by [H ∉ 2E(F_q)] and by the type of ξ_E at 2.
  sample   the formula against ellrank at NS random q in [QLO, QHI] with P_E ∈ 2E(F_q) (α checked as above), with the
           time of both and the controls (each term dropped, D = −1, 2α, one prime exchanged, the other half), which
           must fail.
  identity (D, ξ')_{𝔮_1} = [q ≡ 1 mod 4] and the cyclic E(F_q), at every such q of the range.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part scan|sample|identity --d 11
       --qlo 1 --qhi 100000 [--workers 4] [--ns 100] [--nalpha 1] [--dump FILE]
"""

import argparse
import random
import time
from collections import Counter
from multiprocessing import get_context

import cypari2

import inert_261 as J
import inert_262 as Q
import inert_259_kappa as K
import inert_base as B
from inert_256_fit import f2_space, same_class, setup
from inert_257 import inert_primes, kummer_class
from inert_weighted import CURVES

_ctx = {}


def fast_halves(en, PE, q, kmul):
    """the points H ∈ E(F_q) with 2H = kmul · P_E in the model Y² = X³ + A4 X + A6, by the roots of the duplication
    quartic, with the flag H ∈ 2E(F_q); the format of inert_base.halves"""
    pari, E = en.pari, en.E
    A4, A6 = B.short_model(en)
    Eq = pari.ellinit([A4 % q, A6 % q], q)
    PK = pari.ellmul(E, PE, kmul) if kmul != 1 else PE
    x, y = PK[0], PK[1]
    X = 36 * x + 3 * E[5]
    Y = 108 * (2 * y + int(E[0]) * x + int(E[2]))
    Pq = pari([pari.Mod(X, q), pari.Mod(Y, q)])
    assert int(pari.ellisoncurve(Eq, Pq)) == 1
    den = int(pari.denominator(X))
    rx = int(pari.sqrtint(den))
    assert rx * rx == den
    n = int(pari.ellcard(Eq))
    a = 0
    while n % 2 ** (a + 1) == 0:
        a += 1
    Xq = int(pari.lift(pari.Mod(X, q)))
    poly = pari(f"Mod(1, {q}) * (x^4 - 2*({A4})*x^2 - 8*({A6})*x + ({A4})^2 - 4*{Xq}*(x^3 + ({A4})*x + ({A6})))")
    out = []
    for xx in pari.polrootsmod(poly, q):
        xx = int(pari.lift(xx))
        for yy in pari.ellordinate(Eq, xx):
            R = pari([pari.Mod(xx, q), yy])
            if pari.ellmul(Eq, R, 2) == Pq:
                R2 = pari.ellmul(Eq, R, n // 2 ** a)
                in2 = len(pari.ellmul(Eq, R2, 2 ** (a - 1))) == 1
                out.append(dict(X=xx, Y=int(pari.lift(yy)), in2E=int(in2)))
    return dict(A4=A4, rx=rx, halves=out, X=X, den=den)


B.halves = fast_halves


def init(d):
    """the data of d that does not depend on q: the Engine without primes q, ξ_E, P_E and F = L(√ξ_E)"""
    pari = J.new_pari()
    pari.setrand(1)
    en = J.Engine(pari, d, [])
    en.Q = 0
    en.Lnf = pari.nfinit(en.Lpol)
    xiE, PE = kummer_class(pari, d, en.Lpol)
    rnf = pari.rnfequation(en.L, pari("x") ** 2 - xiE, 1)
    F = pari.bnfinit(rnf[0], 1)
    R = pari.rnfinit(en.L, pari("x") ** 2 - xiE)
    _ctx.clear()
    _ctx.update(d=d, pari=pari, en=en, xiE=xiE, PE=PE, F=F, R=R, theta=pari.lift(rnf[1]), zc={})
    return _ctx


def use_q(en, q):
    """the Engine with the generators of the two primes of L over q only"""
    pari = en.pari
    del en.gens[5:], en.names[5:], en.table[5:]
    en.pool = [q]
    en.qgens = {q: 5}
    for i in range(5):
        en.table[i]["at"] = {q: en.symbols(en.gens[i], q)}
    for pr in sorted(pari.idealprimedec(en.L, q), key=lambda p: int(p[3])):
        en.add(en.prime_gen(pr), q)
    en.m = {q: en.m_q(q)}
    if hasattr(en, "_ptab"):
        del en._ptab


def class_rep(q):
    """the class of D = −q at 2 as a representative in {1, 3, 5, 7} (the 2-adic symbols depend on it only)"""
    return (-q) % 8


def solve_q(c, q, nalpha=1):
    """one pair (d, q): ξ', α, and the data of the formula"""
    pari, en, d = c["pari"], c["en"], c["d"]
    T = (q,)
    use_q(en, q)
    G = en.sel(T, 1)
    assert len(G) == 2, (d, q)
    xs = [en.element(m, T) for m in G]
    tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + T)
    engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(2)}
    e = [cm for cm in tab if same_class(pari, en.Lnf, tab[cm][0], c["xiE"])]
    assert len(e) == 1
    e = e[0]
    tab[e] = (c["xiE"],) + tuple(tab[e][1:])
    F = c["F"]
    S = sorted([2, d, q])
    basis = f2_space(pari, F, S)
    nc = [Q.coords(en, T, pari.lift(pari.rnfeltnorm(c["R"], pari.rnfeltabstorel(c["R"], b)))) for b in basis]
    fld = dict(F=F, R=c["R"], theta=c["theta"], basis=basis, nc=nc, S=S)
    sol = None
    for x in (cm for cm in tab if cm != e):
        sol = Q.norm_solutions(en, T, fld, engm[x])
        if sol is not None:
            break
    assert sol is not None, (d, q)
    return en, T, tab, e, x, fld, sol


def kappa_q(c, q, nalpha=1, keep=False):
    """κ(q) from the formula, with the terms; at nalpha > 1 the sum of the terms must agree at further solutions α"""
    t0 = time.time()
    pari = c["pari"]
    en, T, tab, e, x, fld, sol = solve_q(c, q)
    F = fld["F"]
    xi = tab[e][0]
    triv2 = bool(tab[e][1][0])
    part, kern = sol
    d1, d2, info = B.align_data(en, fld, tab, e, c["xiE"], c["PE"], q)
    pick = [h for h in info if h["in2E"]] or info
    h = pick[0]
    i1, i2 = (h["i1"], h["i2"]) if h["i1"] is not None else (0, 0)
    lam = int(not tab[x][1][1])
    tq = lam * (1 - h["in2E"])
    drep = class_rep(q)
    res = None
    for ci in range(min(1 << len(kern), nalpha)):
        bits = part
        for i, kv in enumerate(kern):
            if ci >> i & 1:
                bits ^= kv
        al = Q.alpha_of(pari, fld, bits)
        l2 = B.ell2(en, fld, xi, triv2, al, drep, c["zc"])
        li = B.ell_inf(pari, F, al)
        sp = B.sym_pair(pari, F, al, -q, d1, d2, i1, i2)
        k_ = l2 ^ li ^ sp ^ tq
        if res is None:
            res = dict(q=q, kappa=k_, l2=l2, li=li, sp=sp, tq=tq, lam=lam, in2E=h["in2E"], aligned=h["i1"] is not None,
                       triv2=int(triv2))
            if keep:
                res.update(al=al, fld=fld, en=en, xi=xi, d1=d1, d2=d2, i1=i1, i2=i2, info=info, h=h, tab=tab, e=e, x=x)
        else:
            assert res["kappa"] == k_ and res["l2"] ^ res["li"] ^ res["sp"] == l2 ^ li ^ sp, (c["d"], q, ci)
    res["secs"] = time.time() - t0
    res["nalpha"] = min(1 << len(kern), nalpha)
    return res


def mutants(c, r):
    """the predictions of the formula with one input changed, for the controls"""
    pari, fld, en, F = c["pari"], r["fld"], r["en"], r["fld"]["F"]
    q, al, xi, triv2 = r["q"], r["al"], r["xi"], bool(r["triv2"])
    base = r["l2"] ^ r["li"] ^ r["sp"] ^ r["tq"]
    out = {"no ∞ term": base ^ r["li"], "no 2-adic term": base ^ r["l2"], "no term at q": base ^ r["sp"],
           "no [H ∉ 2E] term": base ^ r["tq"]}
    out["D = −1 in place of D = −q"] = (B.ell2(en, fld, xi, triv2, al, 7, c["zc"]) ^ r["li"]
                                         ^ B.sym_pair(pari, F, al, -1, r["d1"], r["d2"], r["i1"], r["i2"]) ^ r["tq"])
    a2 = B.mul_alpha(pari, F, al, 2)
    out["2α in the 2-adic term only"] = base ^ r["l2"] ^ B.ell2(en, fld, xi, triv2, a2, class_rep(q), c["zc"])
    if r["aligned"]:
        sp2 = B.sym_pair(pari, F, al, -q, r["d1"], r["d2"], r["i1"], 1 - r["i2"])
        out["one prime of the pair exchanged"] = base ^ r["sp"] ^ sp2
    other = [h for h in r["info"] if h is not r["h"]]
    if other:
        out["the term of the other half"] = base ^ r["tq"] ^ r["lam"] * (1 - other[0]["in2E"])
    return out


def ellrank_kappa(c, q):
    """κ(q) = [s(q*) = 2] from ellrank at the twist by −q*, q* = q or 4q, with ellrank(F) after a PARI error"""
    pari, E = c["pari"], c["en"].E
    t0 = time.time()
    F = pari.ellinit(pari.elltwist(E, -Q.fund(q)))
    fb = 0
    try:
        rk = pari.ellrank([c["er"], F])
    except cypari2.PariError:
        rk = pari.ellrank(F)
        fb = 1
    r1, s = int(rk[1]), int(rk[2])
    assert r1 + s == 2, (c["d"], q, rk)
    return int(s == 2), fb, time.time() - t0


def winit(d):
    c = init(d)
    c["er"] = c["pari"].ellrankinit(c["en"].E)


def eligible(c, q):
    return bool(J.in_2e(c["pari"], c["d"], c["PE"], q))


def scan_job(args):
    qs, nalpha = args
    c = _ctx
    out, n_in = [], 0
    for q in qs:
        n_in += 1
        if not eligible(c, q):
            continue
        r = kappa_q(c, q, nalpha, keep=nalpha > 1)
        if nalpha > 1:
            ok, even = Q.valid_alpha(r["en"], (q,), r["fld"], r["al"], r["tab"][r["x"]][0])
            assert ok and even, (c["d"], q)
        out.append((q, r["kappa"], r["l2"], r["li"], r["sp"], r["tq"], r["lam"], r["in2E"], int(r["aligned"]),
                    r["triv2"], r["secs"]))
    return n_in, out


def sample_job(args):
    q, nalpha = args
    c = _ctx
    r = kappa_q(c, q, nalpha, keep=True)
    ok, even = Q.valid_alpha(r["en"], (q,), r["fld"], r["al"], r["tab"][r["x"]][0])
    assert ok and even, (c["d"], q)
    ek, fb, te = ellrank_kappa(c, q)
    mu = mutants(c, r)
    return dict(q=q, f=r["kappa"], e=ek, fb=fb, tf=r["secs"], te=te, mut={k: int(v != ek) for k, v in mu.items()},
                lam=r["lam"], tq=r["tq"], aligned=r["aligned"], triv2=r["triv2"])


def identity_job(args):
    qs, = args
    c = _ctx
    pari, en, d = c["pari"], c["en"], c["d"]
    out = Counter()
    for q in qs:
        Eq = pari.ellinit(CURVES[d], q)
        cyc = [int(u) for u in pari.ellgroup(Eq)]
        assert cyc == [q + 1], (d, q, cyc)
        out["cyclic E(F_q) of order q + 1"] += 1
        use_q(en, q)
        mq = en.m[q]
        assert mq == int(q % 4 == 1), (d, q, mq)
        out["f'(θ_1) nonsquare mod q iff q = 1 mod 4"] += 1
        if not eligible(c, q):
            continue
        out["q with P_E in 2E"] += 1
        T = (q,)
        G = en.sel(T, 1)
        xs = [en.element(m, T) for m in G]
        tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + T)
        q1 = sorted(pari.idealprimedec(en.L, q), key=lambda p: int(p[3]))[0]
        for cm, (u, flags, par) in tab.items():
            sym = int(pari.nfhilbert(en.L, -q, u, q1) == -1)
            nz = not flags[1]
            if same_class(pari, en.Lnf, u, c["xiE"]):
                assert not nz and sym == 0, (d, q, cm)
                out["ξ_E: symbol 0, trivial at q"] += 1
            else:
                assert nz and sym == int(q % 4 == 1), (d, q, cm, sym)
                out["ξ' and ξ_E ξ': nonzero at q, (D, ξ')_{𝔮_1} = −1 iff q = 1 mod 4"] += 1
                out["of which q = 1 mod 4"] += int(q % 4 == 1)
    return out


def qlist(d, qlo, qhi):
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    return [q for q in inert_primes(pari, d, qhi) if q >= qlo]


def chunks(xs, n):
    return [xs[i:i + n] for i in range(0, len(xs), n)]


def bounds(qhi):
    out, b = [], 1000
    while b < qhi:
        out.append(b)
        out.append(3 * b)
        b *= 10
    return sorted({x for x in out if x < qhi} | {qhi})


def pct(sub):
    return 100 * sum(r[1] for r in sub) / max(1, len(sub))


def stats(d, rows, n_in, qlo, qhi, secs, workers):
    n = len(rows)
    k1 = sum(r[1] for r in rows)
    print(f"d = {d}, inert q in [{qlo}, {qhi}]: {n_in}; with P_E ∈ 2E(F_q): {n} ({100 * n / n_in:.1f}%); κ = 1 at {k1} "
          f"({pct(rows):.2f}%), κ = 0 at {n - k1}; ξ_E trivial at 2 at {sum(r[9] for r in rows)}; alignment "
          f"undefined at {sum(1 - r[8] for r in rows)} (all q ≡ 3 mod 4: "
          f"{all(r[0] % 4 == 3 for r in rows if not r[8])}); mean time per q {sum(r[10] for r in rows) / n * 1000:.1f}"
          f" ms; wall {secs:.0f} s on {workers} workers")
    print("  terms, share of 1: ℓ_2 {:.3f}, [α < 0] {:.3f}, symbols at q {:.3f}, [H ∉ 2E] {:.3f}".format(
        *(sum(r[i] for r in rows) / n for i in (2, 3, 4, 5))))
    print("  share of κ = 1 against the bound (cumulative):")
    for b in bounds(qhi):
        sub = [r for r in rows if r[0] <= b]
        if sub:
            p = pct(sub) / 100
            print(f"    q ≤ {b}: {len(sub)} q, κ = 1 at {sum(r[1] for r in sub)} = {100 * p:.2f}% "
                  f"(± {100 * (p * (1 - p) / len(sub)) ** .5:.2f})")
    cls = [[r for r in rows if r[0] % 8 == c] for c in (1, 3, 5, 7)]
    print("  by q mod 8: " + "; ".join(
        f"{c}: {len(sub)} q, κ = 1 {pct(sub):.2f}%" for c, sub in zip((1, 3, 5, 7), cls)))
    for c4 in (3, 1):
        for t in (0, 1):
            sub = [r for r in rows if r[0] % 4 == c4 and r[5] == t]
            if sub:
                print(f"  q ≡ {c4} mod 4, [H ∉ 2E] = {t}: {len(sub)} q, κ = 1 {pct(sub):.2f}%")
    ty = [[r for r in rows if r[9] == t] for t in (1, 0)]
    print("  by type of ξ_E at 2: " + "; ".join(
        f"{name}: {len(sub)} q, κ = 1 {pct(sub):.2f}%" for name, sub in zip(("trivial", "not trivial"), ty)),
        flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", choices=("scan", "sample", "identity"), required=True)
    ap.add_argument("--d", type=int, nargs="*", default=[11])
    ap.add_argument("--qlo", type=int, default=1)
    ap.add_argument("--qhi", type=int, default=100000)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--ns", type=int, default=100)
    ap.add_argument("--nalpha", type=int, default=1)
    ap.add_argument("--chunk", type=int, default=40)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--dump", default="")
    a = ap.parse_args()
    for d in a.d:
        t0 = time.time()
        qs = qlist(d, a.qlo, a.qhi)
        with get_context("spawn").Pool(a.workers, initializer=winit, initargs=(d,)) as pool:
            if a.part == "scan":
                rows, n_in = [], 0
                for ni, out in pool.imap_unordered(scan_job, [(ch, a.nalpha) for ch in chunks(qs, a.chunk)]):
                    n_in += ni
                    rows += out
                rows.sort()
                stats(d, rows, n_in, a.qlo, a.qhi, time.time() - t0, a.workers)
                if a.nalpha > 1:
                    print(f"  S = ℓ_2 + [α < 0] + symbols at q the same at up to {a.nalpha} solutions α at every q")
                if a.dump:
                    with open(a.dump, "a") as fh:
                        for r in rows:
                            fh.write(f"{d} " + " ".join(str(v) for v in r) + "\n")
            elif a.part == "sample":
                pari = cypari2.Pari()
                PE = kummer_class(pari, d, setup(pari, d)[3])[1]
                el = [q for q in qs if q > 1000 and J.in_2e(pari, d, PE, q)]
                rng = random.Random(a.seed)
                pick = sorted(rng.sample(el, min(a.ns, len(el))))
                res = pool.map(sample_job, [(q, a.nalpha) for q in pick], chunksize=1)
                nm = sum(r["f"] == r["e"] for r in res)
                assert nm == len(res), [r for r in res if r["f"] != r["e"]]
                mt = Counter()
                for r in res:
                    for k_, v in r["mut"].items():
                        mt[k_] += v
                print(f"d = {d}: {len(res)} random q in ({max(1000, a.qlo)}, {a.qhi}] with P_E ∈ 2E(F_q) "
                      f"(of {len(el)}), q from {pick[0]} to {pick[-1]}: formula = ellrank at {nm}, failures "
                      f"{len(res) - nm}; κ = 1 at "
                      f"{sum(r['e'] for r in res)}; ellrank(F) fallbacks {sum(r['fb'] for r in res)}; mean time per q: "
                      f"formula {1000 * sum(r['tf'] for r in res) / len(res):.1f} ms, ellrank "
                      f"{sum(r['te'] for r in res) / len(res):.2f} s (max {max(r['te'] for r in res):.1f} s); "
                      f"controls fail at: " + ", ".join(f"{k_} {v}" for k_, v in mt.items())
                      + f"; wall {time.time() - t0:.0f} s", flush=True)
                for k_, v in mt.items():
                    assert v > 0 or len(res) < 50, k_
            else:
                tot = Counter()
                for out in pool.imap_unordered(identity_job, [(ch,) for ch in chunks(qs, a.chunk)]):
                    tot.update(out)
                print(f"d = {d}, inert q in [{a.qlo}, {a.qhi}]: " + "; ".join(f"{k_} {v}" for k_, v in tot.items())
                      + f"; wall {time.time() - t0:.0f} s", flush=True)


if __name__ == "__main__":
    main()
