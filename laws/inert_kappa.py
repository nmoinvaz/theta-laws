"""κ(q) of the law (256) at scale: from the formula of proofs/inert-kappa.md, with no ellrank.

For d in {11, 19, 43, 67, 163}, q inert in K = Q(√−d) with P_E ∈ 2E(F_q), ξ_E the class of the point P_E, F = L(√ξ_E)
(fixed for d), ξ' the class of G_q other than 0 and ξ_E, α ∈ F(S, 2), S = {2, d, q}, with N_{F/L}(α) ≡ ξ', and H a point
of E(F_q) with 2H = P_E:

  κ(q) = ℓ_2(−q) + [α < 0] + [(−q, α)_{𝔔_1} (−q, α)_{𝔔_2} = −1] + [H ∉ 2E(F_q)],

with 𝔔_i the prime of F over the prime of L of degree i over q aligned with H (inert_base.py, Theorem 3). It is the
bit [s(q*) = 2] of ellrank at the twist by q* = −q or −4q (read as q if q ≡ 3 mod 4, 4q otherwise).

Parts:
  scan     κ(q) for every inert q in [QLO, QHI] with P_E ∈ 2E(F_q), by the formula alone; rows (q, κ, the four terms,
           q mod 8, seconds). The formula is evaluated at one α; with --nalpha > 1 at further solutions, which must
           agree. Output: one line per range and the cumulative share of κ = 1.
  sample   the formula against ellrank at NS random q in [QLO, QHI] with P_E ∈ 2E(F_q), with the time of both and the
           controls (each term dropped), which must fail.
  identity (D, ξ')_{𝔮_1} = [q ≡ 1 mod 4] and the cyclic E(F_q), at every such q of the range.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa.py --part scan|sample|identity --d 11
       --qlo 1 --qhi 100000 [--workers 4] [--ns 100]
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
from inert_256_fit import f2_space, same_class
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


def kappa_q(c, q, nalpha=1):
    """κ(q) from the formula, with the terms and the number of solutions α compared"""
    t0 = time.time()
    pari, d = c["pari"], c["d"]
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
    res = None
    for ci in range(min(1 << len(kern), nalpha)):
        bits = part
        for i, kv in enumerate(kern):
            if ci >> i & 1:
                bits ^= kv
        al = Q.alpha_of(pari, fld, bits)
        drep = class_rep(q)
        l2 = B.ell2(en, fld, xi, triv2, al, drep, c["zc"])
        li = B.ell_inf(pari, F, al)
        sp = B.sym_pair(pari, F, al, -q, d1, d2, i1, i2)
        k_ = l2 ^ li ^ sp ^ tq
        row = dict(q=q, kappa=k_, l2=l2, li=li, sp=sp, tq=tq, lam=lam, in2E=h["in2E"], aligned=h["i1"] is not None,
                   triv2=int(triv2), al=al, tab=tab, fld=fld, en=en, e=e, x=x)
        if res is None:
            res = row
        else:
            assert res["kappa"] == k_ and res["l2"] ^ res["li"] ^ res["sp"] == l2 ^ li ^ sp, (d, q, ci)
    res["secs"] = time.time() - t0
    return res
