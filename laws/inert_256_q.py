"""Law (256) uniform in q: the 4-part of Ш on the q-family at every rank-2 inert q ≤ 200, at the five d of (190).

For d = 11, 19, 43, 67, 163, K = Q(√−d), E, L = Q(E[2]), V = E[2], ξ_E the Kummer class of P_E (inert_257.py), and
F = L(√ξ_E), which does not depend on q. For q inert in K with P_E ∈ 2E(F_q), the group G_q = Sel_2(E^(D)) of the
q-family has rank 2 and contains ξ_E (proofs/inert-257.md). q = 𝔮₁𝔮₂ in L with degrees 1 and 2, and splits in F into
two primes of degree 1 and two of degree 2, 𝔔 and 𝔔'. The claim, with s of ellrank, 𝔓_p a prime of F of degree 3 over
a cell prime p, and κ(q) = [s = 2] at m = q or 4q:

  [s(qn) = 2] ≡ κ(q) + Σ_{p | n} (B(p, q) + A_q(p)),   B(p, q) = (π_q / 𝔓_p),   A_q(p) = (u_q / 𝔓_p),

where α_q = π_q u_q, π_q is a generator of 𝔔 and u_q lies in the fixed group F({2, d}, 2). α_q is derived from (d, q)
alone. The steps:

  group    G_q from the local images at 2, d, q, and a class ξ₂ ∈ G_q other than ξ_E. L({2, d, q}, 2) has 7 nonzero
           classes with square norm, none trivial at 2, d, q, ∞, and no u ≠ 1 in ⟨−1, 2, d, q⟩ is split there:
           Ш¹_S(V) = Ш¹_S(Z/2) = 0.
  alpha    the α ∈ F({2, d, q}, 2) with N_{F/Q}(α) a square, N_{F/L}(α) ≡ ξ₂ mod L^×², and even valuation at the two
           primes of degree 1 over q. Their symbol vectors differ by (−1/p), (2/p) and the like; α_q is one of the
           vector whose κ_c is the same in the eight classes of the family (the base cases), and κ is that value,
           which is [s = 2] at n = 1.
  shape    F(√α_q)/F is unramified outside 2 and one prime of degree 2 over q, and α_q has odd valuation at exactly
           one of 𝔔, 𝔔'. So α_q = π_q u_q with u_q in the 7-dimensional F({2, d}, 2), and the A_q seen at all q
           of a d lie in a few classes of Frobenius conditions at p.
  law      at every twist of the family with m ≤ X, 𝒮_q = {p : 𝔓_p inert in F(√α_q)} gives [s = 2] ≡ κ(q) + #{p | n :
           p ∈ 𝒮_q}, and r₂ + s = 2.
controls: α_q without the factor π_q (only u_q) fails; α_{q'} of another q' fails; the other solutions of the norm
condition, which differ by (−1/p), (2/p) or (q/p), fail; κ + 1 fails everywhere.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_q.py [--X 500000] [--qmax 200] [--d 11 ...]
"""

import argparse
import itertools
import math
import random
import time
from collections import Counter

import cypari2

from inert_255_proof import in_span, loc_sq
from inert_256_fit import (cell_prime_table, combine, eight_classes, f2_space, family, h1_classes, local_image,
                           norm_square_basis, ranks, same_class, setup)
from inert_257 import inert_primes, kummer_class
from inert_weighted import CURVES

DS = (11, 19, 43, 67, 163)


def fixed_field(pari, d):
    E, a4, a6, Lpol = setup(pari, d)
    pari.setrand(1)
    xi, P = kummer_class(pari, d, Lpol)
    L = pari.bnfinit(Lpol, 1)
    rnf = pari.rnfequation(L, pari("x") ** 2 - xi, 1)
    F = pari.bnfinit(rnf[0], 1)
    Fw = pari.bnfinit(pari.subst(F.nf_get_pol(), "x", pari("w")), 1)
    return dict(E=E, a4=a4, a6=a6, Lpol=Lpol, xi=xi, P=P, L=L, Lnf=pari.nfinit(Lpol), F=F, Fw=Fw,
                R=pari.rnfinit(L, pari("x") ** 2 - xi))


def rank2(pari, D, d, q):
    P = D["P"]
    if int(pari.denominator(P[0])) % q == 0:
        return True
    Eq = pari.ellinit(CURVES[d], q)
    return len(pari.ellmul(Eq, pari([pari.Mod(P[0], q), pari.Mod(P[1], q)]), (q + 1) // 2)) == 1


def selmer_class(pari, D, d, q):
    """ξ₂: a class of G_q other than ξ_E"""
    Lq, gens, sel = h1_classes(pari, D["Lpol"], (2, d, q))
    m = q if q % 4 == 3 else 4 * q
    rng = random.Random(1)
    W = {v: local_image(pari, Lq, D["a4"], D["a6"], -m, v, rng) for v in (2, d, q)}
    G = [s for s in sel if loc_sq(pari, Lq, s, 0) and all(in_span(pari, Lq, W[v], s, v) for v in W)]
    xe = [s for s in G if same_class(pari, D["Lnf"], s, D["xi"])]
    assert len(G) == 3 and len(xe) == 1
    triv = [s for s in sel if all(loc_sq(pari, Lq, s, v) for v in (2, d, q, 0))]
    split = [u for r in range(1, 5) for sub in itertools.combinations((-1, 2, d, q), r)
             for u in [math.prod(sub)] if u > 0 and all(int(pari.issquare(pari(u) + pari(f"O({v}^10)")))
                                                              for v in (2, d, q))]
    assert len(sel) == 7 and not triv and not split
    return [s for s in G if s not in xe][0]


def cond_norm(pari, D, alpha):
    Fw = D["Fw"]
    cond = pari.rnfconductor(Fw, pari("y") ** 2 - pari.subst(alpha, "x", pari("w")))
    nm = int(pari.idealnorm(Fw, cond[0][0]))
    return nm, [int(p) for p in pari.factor(nm)[0]]


def symbol(pari, F, e, p):
    pr = [pr for pr in pari.idealprimedec(F, p) if int(pr[3]) == 3]
    assert len(pr) == 2
    return int(not pari.issquare(pari.nfmodpr(F, e, pari.nfmodprinit(F, pr[0]))))


def norm_solutions(pari, D, d, q, xi2):
    """all α in F(S, 2) with square norm to Q, N_{F/L}(α) ≡ ξ₂ and even valuation at the degree-1 primes over q"""
    F = D["F"]
    pari.setrand(1)
    basis = f2_space(pari, F, sorted((2, d, q)))
    els = norm_square_basis(pari, F, basis)
    prs = pari.idealprimedec(F, q)
    deg1 = [pr for pr in prs if int(pr[3]) == 1]
    assert sorted(int(pr[3]) for pr in prs) == [1, 1, 2, 2]
    sols = []
    for c in itertools.product((0, 1), repeat=len(els)):
        if not any(c):
            continue
        al = combine(pari, F, els, c)
        if any(int(pari.nfeltval(F, al, pr)) % 2 for pr in deg1):
            continue
        nrm = pari.lift(pari.rnfeltnorm(D["R"], pari.rnfeltabstorel(D["R"], al)))
        if same_class(pari, D["Lnf"], nrm, xi2):
            sols.append(al)
    return sols, prs


def derive_alpha(pari, D, d, q, cells, fam, res):
    """the solutions of the norm condition, grouped by symbol vector, and the group whose κ_c is the same in the eight
    classes of the family (the base cases); of that group, one of least conductor"""
    xi2 = selmer_class(pari, D, d, q)
    sols, prs = norm_solutions(pari, D, d, q, xi2)
    F = D["F"]
    classes = eight_classes(pari, d, q, fam)
    assert len(classes) == 8
    groups = {}
    for al in sols:
        vec = tuple(symbol(pari, F, al, p) for p in cells[:300])
        groups.setdefault(vec, []).append(al)
    good = []
    for vec, als in groups.items():
        al = als[0]
        ks = set()
        for m in classes.values():
            k = sum(symbol(pari, F, al, int(p)) for p in pari.factor(fam[m])[0])
            ks.add(((res[m][2] == 2) + k) % 2)
        if len(ks) == 1:
            good.append((als, ks.pop()))
    assert len(good) == 1
    als, kappa = good[0]
    conds = sorted(((cond_norm(pari, D, a), i) for i, a in enumerate(als)), key=lambda t: t[0][0])
    cond, al = conds[0][0], als[conds[0][1]]
    least_all = min(cond_norm(pari, D, a)[0] for a in sols)
    odd = [int(pari.nfeltval(F, al, pr)) % 2 for pr in prs]
    degs = [int(pr[3]) for pr in prs]
    assert sorted(degs) == [1, 1, 2, 2] and sum(o for o, g in zip(odd, degs) if g == 2) == 1
    assert not any(o for o, g in zip(odd, degs) if g == 1)
    others = [a for vec, bs in groups.items() for a in bs if a not in als]
    return dict(alpha=al, cond=cond, ngroups=len(groups), nsol=len(sols), nsame=len(als), least=least_all, odd=odd,
                prs=prs, kappa=kappa, others=others)


def generator(pari, F, prs, odd):
    """a generator of the degree-2 prime over q where α_q has odd valuation (class number 1)"""
    pr = [pr for pr, o in zip(prs, odd) if o][0]
    return pari.nfbasistoalg(F, pari.bnfisprincipal(F, pr, 1)[1])


def kappa_of(res, q):
    m = q if q % 4 == 3 else 4 * q
    r1, r2, s = res[m]
    assert r2 + s == 2
    return int(s == 2)


def law_check(pari, D, fam, res, q, kappa, alpha, cache):
    bad = tot = 0
    kinds = Counter()
    for m, n in sorted(fam.items()):
        k = 0
        for p in pari.factor(n)[0]:
            p = int(p)
            if p not in cache:
                cache[p] = symbol(pari, D["F"], alpha, p)
            k += cache[p]
        r1, r2, s = res[m]
        assert r2 + s == 2, (m, r1, r2, s)
        ok = (s == 2) == ((kappa + k) % 2 == 1)
        tot += 1
        bad += not ok
        kinds[("n = 1" if n == 1 else "prime" if pari.isprime(n) else "composite", ok)] += 1
    return tot, bad, kinds


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--X", type=int, default=500000)
    ap.add_argument("--qmax", type=int, default=200)
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--workers", type=int, default=4)
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10 ** 9)
    t0 = time.time()
    total = totalbad = 0
    ctl = Counter()
    for d in a.d:
        D = fixed_field(pari, d)
        assert list(D["F"].bnf_get_cyc()) == []
        qs = [q for q in inert_primes(pari, d, a.qmax) if rank2(pari, D, d, q)]
        _, cellbig = cell_prime_table(pari, D["E"], d, a.X // 5 + 1)
        cells = sorted(cellbig)
        fams = {q: family(pari, D["E"], d, q, a.X)[0] for q in qs}
        res = ranks(d, sorted({m for f in fams.values() for m in f}), a.workers)
        print(f"d = {d}: F = L(√ξ_E) of class number 1, signature {list(D['F'].nf_get_sign())}; rank-2 inert "
              f"q ≤ {a.qmax}: {qs}; {sum(len(f) for f in fams.values())} twists with m ≤ {a.X}, "
              f"{time.time() - t0:.0f} s", flush=True)
        alphas = {}
        for q in qs:
            alphas[q] = derive_alpha(pari, D, d, q, cells, fams[q], res)
        for q in qs:
            A = alphas[q]
            kappa = kappa_of(res, q)
            assert kappa == A["kappa"]
            tot, bad, kinds = law_check(pari, D, fams[q], res, q, kappa, A["alpha"], {})
            pi_q = generator(pari, D["F"], A["prs"], A["odd"])
            u_q = pari.lift(pari.Mod(A["alpha"] / pi_q, D["F"].nf_get_pol()))
            ps = [p for p in cells if p != q][:400]
            val_u = [int(pari.nfeltval(D["F"], u_q, pr)) % 2 for pr in A["prs"]]
            assert not any(val_u)
            els3 = (("a", A["alpha"]), ("pi", pi_q), ("u", u_q))
            sym = {x: [symbol(pari, D["F"], e, p) for p in ps[:100]] for x, e in els3}
            sym_ok = all((b + c) % 2 == a_ for a_, b, c in zip(sym["a"], sym["pi"], sym["u"]))
            ctrl = {}
            ctrl["no B (u_q only)"] = law_check(pari, D, fams[q], res, q, kappa, u_q, {})[1]
            qo = qs[(qs.index(q) + 1) % len(qs)]
            ctrl["α of the next q"] = law_check(pari, D, fams[q], res, q, kappa, alphas[qo]["alpha"], {})[1]
            ctrl["other symbol vectors"] = law_check(pari, D, fams[q], res, q, kappa, A["others"][0], {})[1]
            ctrl["κ + 1"] = law_check(pari, D, fams[q], res, q, kappa + 1, A["alpha"], {})[1]
            total += tot
            totalbad += bad
            for k, v in ctrl.items():
                ctl[k] += int(v > 0)
            print(f"  q = {q:3d}: κ = {kappa}, {A['nsol']} solutions of the norm condition, {A['ngroups']} symbol "
                  f"vectors, the good one from {A['nsame']}, of conductor {A['cond'][0]} = {A['cond'][1]} (least of "
                  f"all: {A['least'] == A['cond'][0]}); α_q = π_q u_q "
                  f"(π_q generates a prime of degree 2, α_q odd at exactly it): {sym_ok}; law at {tot} twists "
                  f"({dict((k[0], v) for k, v in kinds.items() if k[1])}), "
                  f"failures {bad}; controls fail at {ctrl}", flush=True)
            assert bad == 0 and sym_ok and all(v > 0 for v in ctrl.values())
    print(f"total: {total} twists, failures {totalbad}; (d, q) at which each control fails: {dict(ctl)}; "
          f"{time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
