"""Law (256): the 4-part of Ш on the q-family at (d, q) = (11, 13), (19, 13), (43, 19), (67, 11), (163, 5).

The family is the fundamental −m with m = q n or 4 q n, n odd and squarefree, every prime of n in the cell of (255)
(split in K = Q(√−d) with a_p odd, p ∤ dq), and q a fixed prime inert in K. E is the curve of conductor d² with CM by
O_K, L = Q(E[2]) = Q(θ), V = E[2], S = {2, d, q, ∞}. The claim, with 𝒮 the primes p at which P_{d,q} mod p is two
sextics:

  Sel_2(E^(−m)) ≅ (Z/2)²  and  [s = 2] ≡ κ + #{p | n : p ∈ 𝒮}  (mod 2),  κ = 0 at d = 163, 1 elsewhere,

with s of ellrank, the rank of Ш[2]/2Ш[4]. This script derives P_{d,q}, as inert_cassels.py derives P_d:

  classes  H¹(G_S, V), the classes of L(S, 2) with square norm, and ξ₁, the first in the order of the generators that
           is the class of a point on a twist of the family.
  field    F = L(√ξ₁), and F(S, 2) with Cl_S[2] taken in by adding primes that span the class group and removing
           them again by valuation; the products of its basis with square norm in Q, found by characters at 80 primes.
  fit      β solved over F₂ in that space: [s = 2] = κ + the symbol of β at the primes of F of degree 3 over p, for the
           primes n = p of the cell with q p ≤ SCAN, plus the few primes that raise the rank of the symbol matrix to its
           rank at all cell primes ≤ 20000. The solutions form a coset of the kernel of the symbol map; the fields
           F(√α) of its elements are P_{d,q}'s candidates, each with its conductor. χ = ±1, ±2 gives the same coset.
           P_{d,q} is the polredabs polynomial of the stored field where one is stored, else the least conductor.
  law      [s = 2] against κ + the count at every twist of the family with m ≤ SCAN, composites held out.
  which    with --which: at every inert q ≤ 100, the Selmer group of the family from the local images, and the test of
           the rule "q qualifies exactly when the generator of E(Q) lies in 2E(F_q)".
controls: a random right side leaves the system inconsistent; P + 1 fails the law at half the twists.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_fit.py [--pairs 11:13 ...] [--which]
"""

import argparse
import itertools
import random
import time
from collections import Counter
from multiprocessing import get_context

import cypari2
import numpy as np

from inert_255_proof import in_span, loc_sq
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
    ok[d::d] = False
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

    def cls(pr):
        return tuple(int(c) % o for c, o in zip(pari.bnfisprincipal(F, pr, 0), cyc))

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


def inert_in_l(pari, Lnf, p):
    return [(int(pr[2]), int(pr[3])) for pr in pari.idealprimedec(Lnf, p)] == [(1, 3)]


def eight_classes(pari, d, q, fam):
    """the least m of the family in each class (class at 2, (−n/q))"""
    out = {}
    for m in sorted(fam):
        out.setdefault((two_class(m), int(pari.kronecker(-fam[m], q))), m)
    return out


def local_image(pari, L, a4, a6, D, v, rng):
    """a basis of the image of E^(D)(Q_v)/2 in ⊕_{w | v} L_w^×/□, E^(D): y² = x³ + a4 D² x + a6 D³, roots Dθ"""
    f = pari(f"x^3 + ({a4 * D * D})*x + ({a6 * D ** 3})")
    roots = sum(1 for pr in pari.idealprimedec(L, v) if int(pr[2]) == 1 and int(pr[3]) == 1)
    want = {0: 0, 1: 1, 3: 2}[roots] + (1 if v == 2 else 0)
    gens = []
    for _ in range(400000):
        if len(gens) == want:
            break
        x = pari(rng.randint(-v ** 6, v ** 6)) * pari(v) ** (2 * rng.randint(-3, 3))
        if rng.random() < 0.5:
            x = x + rng.randint(-50, 50)
        if rng.random() < 0.3:
            x = x * v
        fx = pari.subst(f, "x", x)
        if fx == 0 or not int(pari.issquare(fx + pari(f"O({v}^40)"))):
            continue
        u = pari.lift(pari.Mod(x - D * pari("t"), L.nf_get_pol()))
        if not in_span(pari, L, gens, u, v):
            gens.append(u)
    assert len(gens) == want, (v, D, len(gens), want)
    return gens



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


def derive(pari, d, q, scan, workers):
    """L, the classes, ξ₁ from a point, F, and the symbols of the primes n = p of the family with m ≤ scan"""
    E, a4, a6, Lpol = setup(pari, d)
    fam, cell = family(pari, E, d, q, scan)
    pari.setrand(1)
    L, gens, sel = h1_classes(pari, Lpol, (2, d, q))
    res = ranks(d, [m for m in fam if m <= scan], workers)
    withpts = sorted(m for m, r in res.items() if r[0] > 0)
    pts = point_classes(pari, a4, a6, Lpol, sel, withpts[:60])
    found = sorted({i for cl in pts.values() for c in cl for i in c})
    if found:
        i1 = found[0]
        m0 = min(m for m, cl in pts.items() if any(i1 in c for c in cl))
        how = f"the class of a point of E^(−{m0})"
    else:
        key, m = next(iter(sorted(eight_classes(pari, d, q, fam).items(), key=str)))
        rng = random.Random(1)
        W = {v: local_image(pari, L, a4, a6, -m, v, rng) for v in (2, d, q)}
        found = [i for i, u in enumerate(sel) if loc_sq(pari, L, u, 0) and all(in_span(pari, L, W[v], u, v) for v in W)]
        i1, m0 = found[0], None
        how = "the first Selmer class by the local images, as no twist to the bound has a point"
    print(f"d = {d}, q = {q}: L = Q[t]/({Lpol}), q = 𝔮₁𝔮₂ in L with degrees (1, 2); L(S, 2) has rank {len(gens)}, "
          f"{len(sel)} nonzero classes with square norm; {len(res)} family twists with m ≤ {scan}, points on "
          f"{len(withpts)}, Selmer classes seen: {found}; ξ₁ = class {i1}, {how}", flush=True)
    xi1 = sel[i1]
    rnf = pari.rnfequation(L, pari("x") ** 2 - xi1, 1)
    pari.setrand(1)
    F = pari.bnfinit(rnf[0], 1)
    basis = f2_space(pari, F, sorted((2, d, q)))
    els = norm_square_basis(pari, F, basis)
    print(f"  F = L(√ξ₁) = {pari.polredabs(rnf[0])}, class group {F.bnf_get_cyc()}; F(S, 2) has a basis of "
          f"{len(basis)} elements, {len(els)} products with square norm", flush=True)
    ms = sorted(m for m in fam if m <= scan and fam[m] in cell)
    rows, ys, rp = [], [], []
    for m in ms:
        sy = symbols(pari, F, els, fam[m])
        assert sy is not None
        for v in sy:
            rows.append(v)
            ys.append(int(res[m][2] == 2))
            rp.append(fam[m])
    return dict(E=E, fam=fam, cell=cell, res=res, F=F, els=els, rows=rows, ys=ys, rp=rp, ms=ms, i1=i1, m0=m0,
                fitset=set(ms))


def extend(pari, d, q, D, B=20000):
    """add the primes n = p ≤ B of the cell, with the ellrank data of their twist, until the symbol matrix of the data
    has the rank it has at all the cell primes ≤ B, both primes of F over p counted; returns the primes added, that rank
    and the number of primes"""
    E = D["E"]
    _, cellB = cell_prime_table(pari, E, d, B)
    big = []
    for p in sorted(cellB):
        sy = symbols(pari, D["F"], D["els"], p)
        if sy is not None:
            big += [(p, [1] + v) for v in sy]
    rank_big = f2_rank([r for _, r in big])
    A = [[1] + r for r in D["rows"]]
    have = f2_rank(A)
    added = []
    er = pari.ellrankinit(E)
    for p, row in big:
        if have == rank_big:
            break
        if f2_rank(A + [row]) > have:
            m = q * p if q * p % 4 == 3 else 4 * q * p
            if m not in D["res"]:
                r = pari.ellrank([er, pari.ellinit(pari.elltwist(E, -m))])
                D["fam"][m] = p
                D["res"][m] = (int(r[0]), int(r[1]), int(r[2]))
                D["fitset"].add(m)
                D["ms"].append(m)
            D["rows"].append(row[1:])
            D["ys"].append(int(D["res"][m][2] == 2))
            D["rp"].append(p)
            A.append(row)
            have += 1
            added.append(p)
    assert have == rank_big
    return sorted(set(added)), rank_big, len({p for p, _ in big})


def coset(pari, D):
    """the α ∈ F(S, 2) whose symbols at the primes n = p of the fit are [s = 2] + κ, as the polredabs fields F(√α)
    with the data of each: all solutions of the system, the constant column free"""
    F, els, rows, ys = D["F"], D["els"], D["rows"], D["ys"]
    A = [[1] + r for r in rows]
    x0 = f2_solve(A, ys)
    assert x0 is not None
    ker = f2_kernel([list(c) for c in zip(*A)])
    out = {}
    for k in itertools.product((0, 1), repeat=len(ker)):
        x = x0[:]
        for ki, kv in zip(k, ker):
            if ki:
                x = [a ^ b for a, b in zip(x, kv)]
        alpha = combine(pari, F, els, x[1:])
        nm, pr, real, pol = conductor(pari, F, alpha)
        out.setdefault(str(pol), dict(pol=pol, nm=nm, primes=pr, real=real, kappa=x[0], alpha=alpha))
    return A, x0, ker, out


def index_inert(pari, Lnf, P):
    """the odd primes of the index of P that are inert in L"""
    disc, fd = pari.poldisc(P), pari.nfdisc(P)
    index = [int(p) for p in pari.factor(disc)[0] if pari.valuation(disc, p) > pari.valuation(fd, p)]
    return [p for p in index if p % 2 and inert_in_l(pari, Lnf, p)]


def splitting(pari, nf, p):
    return sorted((int(pr[2]), int(pr[3])) for pr in pari.idealprimedec(nf, p))


def pattern(pari, P, p):
    return sorted(int(pari.poldegree(f)) for f in pari.factormod(P, p)[0])


def law(pari, D, P, kappa, strict=True):
    """[s = 2] against κ + #{p | n : P mod p is two sextics}, and C = r₂ + s = 2, at every twist of the family"""
    fam, res = D["fam"], D["res"]
    cache = {}

    def in_s(p):
        if p not in cache:
            degs = pattern(pari, P, p)
            assert not strict or degs in ([3, 3, 3, 3], [6, 6]), (p, degs)
            cache[p] = int(degs == [6, 6])
        return cache[p]

    tab = Counter()
    for m, (r1, r2, s) in sorted(res.items()):
        n = fam[m]
        k = sum(in_s(int(p)) for p in pari.factor(n)[0])
        assert not strict or r2 + s == 2, (m, r1, r2, s)
        kind = "prime" if pari.isprime(n) else "composite" if n > 1 else "n = 1"
        tab[(kind, m in D["fitset"], (s == 2) == ((kappa + k) % 2 == 1))] += 1
    return tab


def chi_check(pari, D, A, cand):
    """χ ∈ F(S, 2) has square norm, so χβ_χ runs over the same solutions for every χ: its field is in cand"""
    F, els, ys, rp = D["F"], D["els"], D["ys"], D["rp"]
    for chi in CHIS:
        rhs = [(y + (0 if int(pari.kronecker(chi, p)) == 1 else 1)) % 2 for y, p in zip(ys, rp)]
        x = f2_solve(A, rhs)
        assert x is not None
        alpha = pari.lift(pari.Mod(chi * combine(pari, F, els, x[1:]), F.nf_get_pol()))
        assert str(conductor(pari, F, alpha)[3]) in cand, chi


def control_random(A, seed=1):
    """a right side of random bits on the same rows"""
    rng = random.Random(seed)
    bad = 0
    for _ in range(20):
        bad += f2_solve(A, [rng.randint(0, 1) for _ in A]) is None
    return bad


def field_for(pari, d, q, scan=300000, workers=4):
    """derive P_{d,q} and κ, print the steps, run the law and the controls; P is the stored field where there is one"""
    t0 = time.time()
    D = derive(pari, d, q, scan, workers)
    added, rank_big, nbig = extend(pari, d, q, D)
    A, x0, ker, cand = coset(pari, D)
    print(f"  the fit: {len(D['ms']) - len(added)} primes n = p of the cell with m ≤ {scan}, plus the primes {added} "
          f"with their twists, two equations each, one per prime of F over p; symbol matrix of rank {f2_rank(A)} "
          f"(constant column included), the rank at all {nbig} cell primes ≤ 20000; {2 ** len(ker)} solutions, "
          f"{len(cand)} distinct fields F(√α)", flush=True)
    for v in sorted(cand.values(), key=lambda v: (v["nm"], str(v["real"]))):
        print(f"    conductor of norm {v['nm']} = {v['primes']}, real places {v['real']}, κ = {v['kappa']}", flush=True)
    kappas = {v["kappa"] for v in cand.values()}
    assert len(kappas) == 1
    kappa = kappas.pop()
    chi_check(pari, D, A, cand)
    free = {p: any(p not in v["primes"] for v in cand.values()) for p in (2, d, q)}
    Lnf = pari.nfinit(setup(pari, d)[3])
    for v in cand.values():
        tabv = law(pari, D, v["pol"], kappa, strict=False)
        v["fails"] = sum(n for (kind, inr, ok), n in tabv.items() if not ok)
        v["bad_index"] = index_inert(pari, Lnf, v["pol"])
    good = [v for v in cand.values() if v["fails"] == 0 and not v["bad_index"]]
    stored = pari(P_DQ[(d, q)]) if (d, q) in P_DQ else None
    if stored is not None:
        hit = [v for v in cand.values() if pari.nfisisom(v["pol"], stored)]
        assert len(hit) == 1 and kappa == KAPPA[d] and hit[0] in good
        pick = hit[0]
    else:
        pick = min(good, key=lambda v: (v["nm"], len(v["primes"]), str(v["real"]), str(v["pol"])))
    P = pick["pol"]
    print(f"  χ = ±1, ±2 give the same solutions, as χ ∈ F(S, 2) has square norm; F(√α) can be unramified at "
          f"{[p for p in free if free[p]]} and at ∞ ({any(not any(v['real']) for v in cand.values())}); κ = {kappa}",
          flush=True)
    print(f"  {len(good)} of the {len(cand)} fields satisfy the law at all {len(D['res'])} twists and have no index "
          f"prime inert in L; failures of the others: {sorted(v['fails'] for v in cand.values() if v not in good)}",
          flush=True)
    print(f"  P_{{{d},{q}}} = {P}, conductor of norm {pick['nm']} = {pick['primes']}, real places {pick['real']}; "
          + ("the same field as the stored polynomial" if stored is not None else "least conductor of those"),
          flush=True)
    nfP = pari.nfinit(P)
    first = sorted(D["cell"])[:300]
    nsame = 0
    for v in good:
        nfv = pari.nfinit(v["pol"])
        nsame += sum(splitting(pari, nfv, p) == splitting(pari, nfP, p) for p in first)
    print(f"  the {len(good)} fields split alike at the first {len(first)} primes of the cell: {nsame} of "
          f"{len(first) * len(good)}", flush=True)
    assert nsame == len(first) * len(good)
    tab = law(pari, D, P, kappa)
    bad = sum(v for (kind, inrange, ok), v in tab.items() if not ok)
    parts = [f"{kind}, {'fit' if inr else 'held out'}: {v}" for (kind, inr, ok), v in sorted(tab.items()) if ok]
    print(f"  the law at the {len(D['res'])} twists with m ≤ {scan}: failures {bad}; " + ", ".join(parts), flush=True)
    assert bad == 0
    tabw = law(pari, D, P + 1, kappa, strict=False)
    badw = sum(v for (kind, inrange, ok), v in tabw.items() if not ok)
    nrand = control_random(A)
    print(f"  controls: random right sides are inconsistent in {nrand} of 20; P + 1 defines the same field: "
          f"{bool(pari.nfisisom(P + 1, P))}, and the law with it fails at {badw} of {len(D['res'])} twists; "
          f"time {time.time() - t0:.0f} s", flush=True)
    assert nrand == 20 and not pari.nfisisom(P + 1, P) and badw > 0
    return dict(P=P, kappa=kappa, D=D)


def _which_job(args):
    d, q = args
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    fam, cell = family(pari, E, d, q, 400000)
    reps = eight_classes(pari, d, q, fam)
    L, gens, sel = h1_classes(pari, Lpol, (2, d, q))
    rng = random.Random(1)
    groups = {}
    for key, m in sorted(reps.items(), key=str):
        W = {v: local_image(pari, L, a4, a6, -m, v, rng) for v in (2, d, q)}
        groups[key] = tuple(i for i, u in enumerate(sel) if loc_sq(pari, L, u, 0)
                            and all(in_span(pari, L, W[v], u, v) for v in W))
    ms = sorted(fam)
    pick = ms[:6] + rng.sample(ms[6:], 6)
    er = pari.ellrankinit(E)
    C = Counter()
    for m in pick:
        r = pari.ellrank([er, pari.ellinit(pari.elltwist(E, -m))])
        C[int(r[1]) + int(r[2])] += 1
    P = pari.ellrank(E)[3][0]
    Eq = pari.ellinit(CURVES[d], q)
    assert int(pari.ellcard(Eq)) == q + 1
    z = pari.ellmul(Eq, pari([pari.Mod(P[0], q), pari.Mod(P[1], q)]), (q + 1) // 2)
    dims = sorted({len(g) for g in groups.values()})
    return d, q, len(reps), dims, len(set(groups.values())) == 1, dict(C), len(z) == 1


def which_q(workers):
    pari = cypari2.Pari()
    jobs = [(d, int(q)) for d in sorted({d for d, _ in PAIRS}) for q in pari.primes(25)
            if int(q) > 2 and int(q) != d and int(pari.kronecker(-d, int(q))) == -1]
    out = {}
    with get_context("spawn").Pool(workers) as pool:
        for d, q, ncl, dims, same, C, in2e in pool.imap(_which_job, jobs):
            out.setdefault(d, []).append((q, ncl, dims, same, C, in2e))
    tot = bad = 0
    for d, rows in out.items():
        good = [q for q, ncl, dims, same, C, in2e in rows if dims == [3] and same]
        print(f"which q, d = {d}: the inert q ≤ 100 with the same Selmer group of rank 2 in all eight classes: {good}; "
              f"all other q: Selmer group 0 in all eight classes: "
              f"{all(dims == [0] and same for q, ncl, dims, same, C, in2e in rows if q not in good)}", flush=True)
        for q, ncl, dims, same, C, in2e in rows:
            tot += 1
            bad += (q in good) != in2e
            print(f"  q = {q:2d} (mod 8: {q % 8}): classes {ncl}, nonzero Selmer classes {dims}, same group {same}; "
                  f"ellrank r₂ + s at 12 twists: {C}; P_E ∈ 2E(F_q): {in2e}", flush=True)
    print(f"rule: q qualifies exactly when the generator of E(Q) lies in 2E(F_q): {tot - bad} of {tot} (d, q)",
          flush=True)
    assert bad == 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pairs", nargs="*", default=[f"{d}:{q}" for d, q in PAIRS])
    ap.add_argument("--scan", type=int, default=300000)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--which", action="store_true")
    a = ap.parse_args()
    if a.which:
        which_q(a.workers)
        return
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10 ** 9)
    for pair in a.pairs:
        d, q = map(int, pair.split(":"))
        field_for(pari, d, q, a.scan, a.workers)


if __name__ == "__main__":
    main()
