"""Law (256): the 4-part of Ш on the q-family at (d, q) = (11, 13), (19, 13), (43, 19), (67, 11), (163, 5).

The family is the fundamental −m with m = q n or 4 q n, n odd and squarefree, every prime of n in the cell of (255) (split
in K = Q(√−d) with a_p odd, p ∤ dq), and q a fixed prime inert in K. E is the curve of conductor d² with CM by O_K, L =
Q(E[2]) = Q(θ), V = E[2], S = {2, d, q, ∞}. The claim, with 𝒮 the primes p at which P_{d,q} mod p is two sextics:

  Sel_2(E^(−m)) ≅ (Z/2)²  and  [s = 2] ≡ κ + #{p | n : p ∈ 𝒮}  (mod 2),  κ = 0 at d = 163, 1 elsewhere,

with s of ellrank, the rank of Ш[2]/2Ш[4]. This script derives P_{d,q}, as inert_cassels.py derives P_d:

  classes  H¹(G_S, V), the classes of L(S, 2) with square norm, and ξ₁, the least in the order of the generators that
           is the class of a point on a twist of the family.
  field    F = L(√ξ₁), and F(S, 2) with Cl_S[2] taken in by adding primes that span the class group and removing
           them again by valuation; the products of its basis with square norm in Q, at 80 primes.
  fit      β solved over F₂ in that space: [s = 2] = κ + the symbol of χβ at the primes of F of degree 3 over p, for the
           primes n = p of the family with q p ≤ FIT, for each χ in ±1, ±2. P_{d,q} is the polredabs polynomial of
           F(√(χβ)) for the χ that makes it unramified where it can be.
  law      [s = 2] against κ + the count at every twist of the family with m ≤ X, composites held out.
controls: a random right side leaves the system inconsistent; the polynomial with a constant changed does not define
the field; the other two Selmer classes as ξ₁ give other fields.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_fit.py [--pairs 11:13 ...] [--fit 60000]
"""

import argparse
import itertools
import random
import time
from collections import Counter
from multiprocessing import get_context

import cypari2
import numpy as np

from inert_cassels import f2_kernel, f2_rank, f2_solve, symbols
from inert_weighted import CURVES

PAIRS = [(11, 13), (19, 13), (43, 19), (67, 11), (163, 5)]
KAPPA = {11: 1, 19: 1, 43: 1, 67: 1, 163: 0}
P_DQ = {
    (11, 13): "x^12 - 6*x^11 - 3*x^10 + 70*x^9 - 17*x^8 - 418*x^7 + 103*x^6 + 1514*x^5 + 2512*x^4 - 8208*x^3"
              " - 13620*x^2 + 18072*x - 3964",
    (19, 13): "x^12 - 4*x^11 + 7*x^10 - 18*x^9 + 33*x^8 - 40*x^7 + 81*x^6 - 70*x^5 + 42*x^4 - 92*x^3 + 68*x^2"
              " + 136*x + 104",
    (43, 19): "x^12 - 4*x^11 + 21*x^10 - 54*x^9 + 145*x^8 - 252*x^7 + 463*x^6 - 512*x^5 + 850*x^4 - 404*x^3"
              " + 940*x^2 - 48*x + 472",
    (67, 11): "x^12 - 4*x^11 - 2*x^10 - 2*x^9 + 9*x^8 - 22*x^7 + 174*x^6 + 552*x^5 + 561*x^4 + 326*x^3 - 46*x^2"
              " + 14*x + 1",
    (163, 5): "x^12 - 2*x^11 - 24*x^10 - 2*x^9 - 11*x^8 + 44*x^7 + 2240*x^6 - 2668*x^5 - 5527*x^4 + 5906*x^3"
              " + 1586*x^2 - 274*x + 81",
}
FIT = 60000
CHIS = (1, -1, 2, -2)


def two_class(m):
    return ("m", m % 8) if m % 2 else ("4n", m // 4 % 8)


def setup(pari, d):
    E = pari.ellinit(CURVES[d])
    a4, a6 = -27 * int(E[9]), -54 * int(E[10])
    Lpol = pari(f"t^3 + ({a4})*t + ({a6})")
    return E, a4, a6, Lpol


def cell_prime_table(pari, E, d, top):
    """odd primes p ≤ top, p ≠ d, that split in K with a_p odd"""
    isp = np.ones(top + 1, dtype=bool)
    isp[:2] = False
    for p in range(2, int(top ** 0.5) + 1):
        if isp[p]:
            isp[p * p::p] = False
    an = pari.ellan(E, top)
    ps = [int(p) for p in np.flatnonzero(isp) if p > 2 and p != d]
    return ps, {p for p in ps if int(pari.kronecker(-d, p)) == 1 and int(an[p - 1]) % 2}


def family(pari, E, d, q, X):
    """the m ≤ X with −m fundamental, m = q n or 4 q n, n odd squarefree with every prime in the cell; m ↦ n"""
    top = X // q
    ps, cell = cell_prime_table(pari, E, d, top)
    ok = np.ones(top + 1, dtype=bool)
    ok[0] = False
    ok[::2] = False
    for p in ps:
        if p in cell:
            ok[p * p::p * p] = False
        else:
            ok[p::p] = False
    out = {}
    for n in np.flatnonzero(ok):
        n = int(n)
        m = q * n if q * n % 4 == 3 else 4 * q * n
        if m <= X and int(pari.isfundamental(-m)):
            out[m] = n
    return out, cell


def h1_classes(pari, Lpol, S):
    """L, and the nonzero classes of L(S, 2) with square norm, which is H¹(G_S, V); S is a list of rational primes"""
    L = pari.bnfinit(Lpol, 1)
    cyc = L.bnf_get_cyc()
    assert len(cyc) == 0 and int(pari.bnfcertify(L)) == 1
    P = [pr for p in S for pr in pari.idealprimedec(L, p)]
    gens = [pari.lift(pari.nfbasistoalg(L, u)) for u in pari.bnfsunit(L, P)[0]]
    gens += [pari.lift(pari.nfbasistoalg(L, u)) for u in L.bnf_get_fu()] + [pari.lift(L.bnf_get_tu()[1])]
    sel = []
    for r in range(1, len(gens) + 1):
        for sub in itertools.combinations(gens, r):
            u = pari(1)
            for x in sub:
                u = pari.lift(pari.Mod(u * x, Lpol))
            if int(pari.issquare(pari.norm(pari.Mod(u, Lpol)))):
                sel.append(u)
    return L, gens, sel


def same_class(pari, Lnf, u, w):
    return len(pari.nffactor(Lnf, pari("y") ** 2 - pari.lift(pari.Mod(u * w, Lnf.nf_get_pol())))[0]) == 2


def point_classes(pari, a4, a6, Lpol, sel, ms):
    """for each m with a point on E^(−m): the index in sel of the class of each point found"""
    Lnf = pari.nfinit(Lpol)
    out = {}
    for m in ms:
        D = -m
        r = pari.ellrank(pari.ellinit([0, 0, 0, a4 * D * D, a6 * D ** 3]))
        cl = []
        for Pt in r[3]:
            x = Pt[0]
            u = pari.lift(pari.Mod(pari.denominator(x) * (x - D * pari("t")), Lpol))
            cl.append([i for i, sv in enumerate(sel) if same_class(pari, Lnf, u, sv)])
        if cl:
            out[m] = cl
    return out


def spanning_primes(pari, F, S):
    """primes of F outside S that, with S, generate the class group"""
    cyc = [int(c) for c in F.bnf_get_cyc()]
    if not cyc:
        return []

    def closure(vecs):
        sub = {tuple(0 for _ in cyc)}
        for v in vecs:
            while True:
                new = {tuple((a + b) % c for a, b, c in zip(s, v, cyc)) for s in sub} | sub
                if new == sub:
                    break
                sub = new
        return sub

    cls = lambda pr: tuple(int(c) % o for c, o in zip(pari.bnfisprincipal(F, pr, 0), cyc))
    have = [cls(pr) for pr in S]
    extra = []
    for p in pari.primes(40):
        for pr in pari.idealprimedec(F, int(p)):
            if len(closure(have)) == int(np.prod(cyc)):
                return extra
            if pr not in S and len(closure(have + [cls(pr)])) > len(closure(have)):
                have.append(cls(pr))
                extra.append(pr)
    assert len(closure(have)) == int(np.prod(cyc))
    return extra


def f2_space(pari, F, primes):
    """F(S, 2) for S the primes of F over `primes`: elements, as polynomials, with Cl_S[2] taken in"""
    S = [pr for p in primes for pr in pari.idealprimedec(F, p)]
    extra = spanning_primes(pari, F, S)
    su = pari.bnfsunit(F, S + extra)
    assert len(su[4][1]) == 0
    basis = [pari.nfbasistoalg(F, u) for u in su[0]] + list(F.bnf_get_fu()) + [F.bnf_get_tu()[1]]
    pol = F.nf_get_pol()
    basis = [pari.lift(pari.Mod(pari.lift(b) if pari.type(b) == "t_POLMOD" else b, pol)) for b in basis]
    if not extra:
        return basis
    rows = [[int(pari.nfeltval(F, b, pr)) % 2 for pr in extra] for b in basis]
    out = []
    for c in f2_kernel(rows):
        e = pari(1)
        for ci, b in zip(c, basis):
            if ci:
                e = pari.lift(pari.Mod(e * b, pol))
        out.append(e)
    return out


def norm_square_basis(pari, F, basis):
    """the products of the basis whose norm to Q is a square, found by characters at 80 primes"""
    pol = F.nf_get_pol()
    qs = [int(pari.nextprime(10 ** 5 + 977 * i)) for i in range(80)]
    rows = []
    for b in basis:
        nb = pari.norm(pari.Mod(b, pol))
        nb = nb * pari.denominator(nb) ** 2
        rows.append([0 if pari.kronecker(int(nb), qq) == 1 else 1 for qq in qs])
    els = []
    for c in f2_kernel(rows):
        e = pari(1)
        for ci, b in zip(c, basis):
            if ci:
                e = pari.lift(pari.Mod(e * b, pol))
        els.append(e)
    return els


def conductor(pari, F, alpha):
    """norm of the conductor of F(√α)/F, its prime factors, the real places it ramifies at, and the degree 12 field"""
    w = pari("w")
    Fw = pari.bnfinit(pari.subst(F.nf_get_pol(), "x", w), 1)
    rel = pari("y") ** 2 - pari.subst(alpha, "x", w)
    cond = pari.rnfconductor(Fw, rel)
    nm = pari.idealnorm(Fw, cond[0][0])
    return int(nm), [int(p) for p in pari.factor(nm)[0]], cond[0][1], pari.polredabs(pari.rnfequation(Fw, rel))


def combine(pari, F, els, x):
    beta = pari(1)
    for ci, e in zip(x, els):
        if ci:
            beta = pari.lift(pari.Mod(beta * e, F.nf_get_pol()))
    return beta


_st = {}


def init(d):
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    E = pari.ellinit(CURVES[d])
    _st.update(pari=pari, E=E, e=pari.ellrankinit(E))


def twist_s(ms):
    pari, E, e = _st["pari"], _st["E"], _st["e"]
    out = []
    for m in ms:
        r = pari.ellrank([e, pari.ellinit(pari.elltwist(E, -m))])
        out.append((m, int(r[0]), int(r[1]), int(r[2])))
    return out


def ranks(d, ms, workers):
    ms = sorted(ms)
    chunks = [ms[i::workers * 8] for i in range(workers * 8)]
    with get_context("spawn").Pool(workers, initializer=init, initargs=(d,)) as pool:
        res = [r for part in pool.imap_unordered(twist_s, chunks) for r in part]
    return {m: (r1, r2, s) for m, r1, r2, s in res}


def derive(pari, d, q, fit, scan, workers):
    """L, the classes, ξ₁ from a point, F, and the symbol data of the primes n = p of the family with m ≤ fit"""
    E, a4, a6, Lpol = setup(pari, d)
    fam, cell = family(pari, E, d, q, max(fit, scan))
    L, gens, sel = h1_classes(pari, Lpol, (2, d, q))
    res = ranks(d, [m for m in fam if m <= scan], workers)
    withpts = sorted(m for m, r in res.items() if r[0] > 0)
    pts = point_classes(pari, a4, a6, Lpol, sel, withpts[:60])
    found = sorted({i for cl in pts.values() for c in cl for i in c})
    i1 = found[0]
    m0 = min(m for m, cl in pts.items() if any(i1 in c for c in cl))
    print(f"d = {d}, q = {q}: L = Q[t]/({Lpol}), q = 𝔮₁𝔮₂ in L with degrees (1, 2); L(S, 2) has rank {len(gens)}, "
          f"{len(sel)} nonzero classes with square norm; {len(res)} family twists with m ≤ {scan}, points on "
          f"{len(withpts)}, classes of the points seen: {found}; ξ₁ = class {i1}, the class of a point of E^(−{m0})",
          flush=True)
    xi1 = sel[i1]
    rnf = pari.rnfequation(L, pari("x") ** 2 - xi1, 1)
    F = pari.bnfinit(rnf[0], 1)
    basis = f2_space(pari, F, sorted((2, d, q)))
    els = norm_square_basis(pari, F, basis)
    print(f"  F = L(√ξ₁) = {pari.polredabs(rnf[0])}, class group {F.bnf_get_cyc()}; F(S, 2) has a basis of "
          f"{len(basis)} elements, {len(els)} products with square norm", flush=True)
    ms = sorted(m for m in fam if m <= fit and fam[m] in cell)
    rows, ys = [], []
    for m in ms:
        sy = symbols(pari, F, els, fam[m])
        assert sy is not None and sy[0] == sy[1]
        rows.append(sy[0])
        ys.append(int(res[m][2] == 2))
    return dict(E=E, fam=fam, cell=cell, res=res, F=F, els=els, rows=rows, ys=ys, ms=ms, i1=i1, m0=m0)


def fit_field(pari, D):
    """for each χ: β from [s = 2] + (χ/p) = κ + symbol(β), and the data of F(√(χβ)); the system, the right sides"""
    F, els, rows, ys, ms, fam = D["F"], D["els"], D["rows"], D["ys"], D["ms"], D["fam"]
    ps = [fam[m] for m in ms]
    A = [[1] + r for r in rows]
    out = {}
    for chi in CHIS:
        rhs = [(y + (0 if int(pari.kronecker(chi, p)) == 1 else 1)) % 2 for y, p in zip(ys, ps)]
        x = f2_solve(A, rhs)
        assert x is not None
        alpha = pari.lift(pari.Mod(chi * combine(pari, F, els, x[1:]), F.nf_get_pol()))
        out[chi] = (x[0], alpha) + conductor(pari, F, alpha)
    return A, out


def pattern(pari, P, p):
    return sorted(int(pari.poldegree(f)) for f in pari.factormod(P, p)[0])


def law(pari, d, q, D, P, kappa):
    """[s = 2] against κ + #{p | n : P mod p is two sextics}, and C = r₂ + s = 2, at every twist of the family"""
    fam, cell, res = D["fam"], D["cell"], D["res"]
    cache = {}

    def in_s(p):
        if p not in cache:
            degs = pattern(pari, P, p)
            assert degs in ([3, 3, 3, 3], [6, 6]), (p, degs)
            cache[p] = int(degs == [6, 6])
        return cache[p]

    tab = Counter()
    for m, (r1, r2, s) in sorted(res.items()):
        n = fam[m]
        k = sum(in_s(int(p)) for p in pari.factor(n)[0])
        assert r2 + s == 2, (m, r1, r2, s)
        tab[("prime" if pari.isprime(n) else "composite" if n > 1 else "n = 1", m <= FIT, (s == 2) == ((kappa + k) % 2 == 1))] += 1
    return tab


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pairs", nargs="*", default=[f"{d}:{q}" for d, q in PAIRS])
    ap.add_argument("--fit", type=int, default=FIT)
    ap.add_argument("--scan", type=int, default=300000)
    ap.add_argument("--workers", type=int, default=4)
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10 ** 9)
    for pair in a.pairs:
        d, q = map(int, pair.split(":"))
        pari.setrand(1)
        t0 = time.time()
        D = derive(pari, d, q, a.fit, a.scan, a.workers)
        A, res = fit_field(pari, D)
        print(f"  the fit: {len(D['ms'])} primes n = p with m ≤ {a.fit}, symbol matrix of rank "
              f"{f2_rank([[1] + r for r in D['rows']])}", flush=True)
        for chi, (kap, alpha, nm, pr, real, pol) in res.items():
            print(f"  χ = {chi:2d}: κ = {kap}, F(√(χβ))/F has conductor of norm {nm} = {pr} and ramifies at the real places "
                  f"{real}", flush=True)
        for chi, v in res.items():
            print("   same as stored", chi, bool(pari.nfisisom(v[5], pari(P_DQ[(d, q)]))))


if __name__ == "__main__":
    main()
