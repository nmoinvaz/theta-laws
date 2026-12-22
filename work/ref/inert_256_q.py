"""The finite steps of the proof of (256) at the 48 pairs (d, q), q ≤ 200 inert in K with P_E ∈ 2E(F_q), in
proofs/inert-256.md.

Let d = 11, 19, 43, 67, 163, K = Q(√−d), E the curve of conductor d² with CM by O_K, L = Q(E[2]) = Q(θ), V = E[2],
S = {2, d, q, ∞}, ξ_E the Kummer class of P_E and F = L(√ξ_E), which does not depend on q. The family of q is the
fundamental D = −m with m = q n or 4 q n, n odd and squarefree, every prime of n in the cell of (255). The claim: with
G_q = Sel_2(E^(D)) of rank 2 for every D of the family, ξ₁ = ξ_E, ξ₂ ∈ G_q another class, α_q ∈ F(S, 2) with
N_{F/L}(α_q) ≡ ξ₂ and 𝔓_p a prime of F of degree 3 over a cell prime p,

  [s(−m) = 2] ≡ κ + #{p | n : α_q is a nonsquare mod 𝔓_p}  (mod 2),   κ = [s = 2] at n = 1,

with s of ellrank, the rank of Ш[2]/2Ш[4], and the Cassels–Tate pairing on G_q nondegenerate exactly where s = 2. The
steps, each followed by a mutant that fails it:

  classes   D is negative, a square at d, q ∥ m, and takes eight classes: four at 2 (m ≡ 3, 7 mod 8, m = 4n' with
            n' ≡ 1, 5 mod 8) and two at q ((−n/q) = ±1). Every cell prime is inert in L.
  selmer    L(S, 2) with square norm has 7 nonzero classes, the class group of L certified. In each of the eight
            classes the local images at 2, d, q, sampled to their full dimension dim E(Q_v)[2] + [v = 2], cut out the
            same G_q of three nonzero classes, with ξ_E in it. G_q is not inside L({2, d}, 2).
  sha       no nonzero class of L(S, 2) with square norm is trivial at 2, d, q, ∞, and no u ≠ 1 in ⟨−1, 2, d, q⟩ has
            Q(√u) split at 2, d, q, ∞: Ш¹_S(V) = Ш¹_S(Z/2) = 0.
  group     on Γ₀ = (V ⊕ V) ⋊ S₃ the 2-cocycle ξ₁ ∪ ξ₂ is the transfer of y₁ ∪ y₂, and no coboundary on Γ₀.
  alpha     the α ∈ F(S, 2) with N_{F/Q}(α) a square, N_{F/L}(α) ≡ ξ₂ ∈ G_q and even valuation at the two primes of
            degree 1 over q. Of their symbol vectors at the cell primes, one has the eight base cases agree; α_q is
            that one of least conductor. (α_q) is supported on the primes over 2, d, q, so F(√α_q)/F is unramified
            outside {2, d, q} (the conductor is also computed); N_{F/L}(α_q) is a class of G_q other than ξ_E; and
            the two primes of degree 3 over each cell prime p give α_q the same symbol.
  identity  at every twist of the family, t + #{p | n : p ∈ 𝒮_q} depends only on the class of the eight: the identity
            of Steps 3 to 5 for D, D_0 in one class.
  base      s of ellrank at the least m of each class: κ_c = t + count is the same in all eight, equal to κ.
  law       s = 2 exactly where κ + count is odd, and the 2-Selmer rank r₂ + s is 2, at every twist with m ≤ X.
  compare   at the 15 pairs of the earlier form, the primes at which P_{d,q} mod p is two sextics (inert_256_fit.py)
            are those at which α_q is a nonsquare mod 𝔓_p, at every cell prime to 20000, with the same κ.

ellrank is called with ellrankinit(E) and, where PARI 2.19.1 raises "bug in ellrank", directly on the twist; the
number of such twists is printed and none is skipped.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_q.py [--X 500000] [--qmax 200] [--d 11 ...]
       [--no-compare]
"""

import argparse
import contextlib
import io
import itertools
import math
import random
import time
from collections import Counter
from multiprocessing import get_context

import cypari2

from inert_255_proof import ID, S3, V, act, f2_consistent, gmul, in_span, loc_sq
from inert_256_fit import (KAPPA, P_DQ, cell_prime_table, combine, eight_classes, f2_space, family, field_for,
                           h1_classes, inert_in_l, norm_square_basis, pattern, same_class, setup, two_class)
from inert_257 import inert_primes, kummer_class
from inert_weighted import CURVES

DS = (11, 19, 43, 67, 163)
_st = {}
FALLBACK = Counter()


def init(d):
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    E = pari.ellinit(CURVES[d])
    _st.update(pari=pari, E=E, er=pari.ellrankinit(E))


def twist_rank(pari, E, er, m):
    """[r₁, r₂, s] at the twist by −m, and whether the bug of PARI 2.19.1 sent it to the direct call"""
    T = pari.ellinit(pari.elltwist(E, -m))
    try:
        r = pari.ellrank([er, T])
        return int(r[0]), int(r[1]), int(r[2]), False
    except cypari2.PariError as e:
        if "bug in ellrank" not in str(e):
            raise
        r = pari.ellrank(T)
        return int(r[0]), int(r[1]), int(r[2]), True


def twist_job(ms):
    pari, E, er = _st["pari"], _st["E"], _st["er"]
    return [(m,) + twist_rank(pari, E, er, m) for m in ms]


def ranks(d, ms, workers):
    ms = sorted(ms)
    chunks = [ms[i::workers * 8] for i in range(workers * 8)]
    with get_context("spawn").Pool(workers, initializer=init, initargs=(d,)) as pool:
        out = [r for part in pool.imap_unordered(twist_job, chunks) for r in part]
    FALLBACK[d] += sum(r[4] for r in out)
    return {m: (r1, r2, s) for m, r1, r2, s, _ in out}


def fixed_field(pari, d):
    E, a4, a6, Lpol = setup(pari, d)
    pari.setrand(1)
    xi, P = kummer_class(pari, d, Lpol)
    L = pari.bnfinit(Lpol, 1)
    rnf = pari.rnfequation(L, pari("x") ** 2 - xi, 1)
    F = pari.bnfinit(rnf[0], 1)
    Fw = pari.bnfinit(pari.subst(F.nf_get_pol(), "x", pari("w")), 1)
    return dict(E=E, a4=a4, a6=a6, Lpol=Lpol, xi=xi, P=P, L=L, Lnf=pari.nfinit(Lpol), F=F, Fw=Fw, prm={},
                R=pari.rnfinit(L, pari("x") ** 2 - xi))


def rank2(pari, D, d, q):
    P = D["P"]
    if int(pari.denominator(P[0])) % q == 0:
        return True
    Eq = pari.ellinit(CURVES[d], q)
    return len(pari.ellmul(Eq, pari([pari.Mod(P[0], q), pari.Mod(P[1], q)]), (q + 1) // 2)) == 1


def group_identity(bad=False):
    """whether ξ₁ ∪ ξ₂ = Cor(y₁ ∪ y₂) on Γ₀ at every pair, and whether ξ₁ ∪ ξ₂ is a coboundary on Γ₀"""
    G = [(a, b, s) for a in V for b in V for s in S3]
    idx = {g: i for i, g in enumerate(G)}
    inv = {g: next(h for h in G if gmul(g, h) == ID) for g in G}
    tr = {i: ((0, 0, 0), (0, 0, 0), next(p for p in S3 if p[0] == i)) for i in range(3)}

    def split(g, i):
        j = g[2][i]
        return j, gmul(inv[tr[j]], gmul(g, tr[i]))

    def omega(g, h):
        return sum(p * q for p, q in zip(g[0], h[1] if bad else act(g[2], h[1]))) % 2

    def cor(g, h):
        tot = 0
        for i in range(3):
            j, hh = split(h, i)
            tot += split(g, j)[1][0][0] * hh[1][0]
        return tot % 2

    rows = []
    for g in G:
        for h in G:
            r = [0] * len(G)
            for x in (h, gmul(g, h), g):
                r[idx[x]] ^= 1
            rows.append(r + [omega(g, h)])
    return all(omega(g, h) == cor(g, h) for g in G for h in G), f2_consistent(rows)


def arithmetic(pari, d, q, Lnf, fam, cell):
    """every m: d ∤ m, 8 ∤ m, (−m/d) = 1, q ∥ m; and every cell prime inert in L"""
    ok = all(m % d and m % 8 and int(pari.kronecker(-m, d)) == 1 and m % q == 0 and (m // q) % q for m in fam)
    return ok, all(inert_in_l(pari, Lnf, p) for p in cell)


def span_image(pari, L, a4, a6, D, v, rng, extra=0, tries=400000):
    """independent classes in the image of E^(D)(Q_v)/2 in ⊕_{w | v} L_w^×/□, and the dimension wanted"""
    f = pari(f"x^3 + ({a4 * D * D})*x + ({a6 * D ** 3})")
    roots = sum(1 for pr in pari.idealprimedec(L, v) if int(pr[2]) == 1 and int(pr[3]) == 1)
    want = {0: 0, 1: 1, 3: 2}[roots] + (1 if v == 2 else 0) + extra
    gens = []
    for _ in range(tries):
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
    return gens, want


def cut(pari, L, sel, W, places):
    return [i for i, u in enumerate(sel) if loc_sq(pari, L, u, 0) and all(in_span(pari, L, W[v], u, v) for v in places)]


def trivial_at(pari, L, sel, places):
    return [i for i, u in enumerate(sel) if all(loc_sq(pari, L, u, v) for v in places)]


def split_at(pari, d, q, places):
    out = []
    for r in range(1, 5):
        for sub in itertools.combinations((-1, 2, d, q), r):
            u = math.prod(sub)
            if u > 0 and all(int(pari.issquare(pari(u) + pari(f"O({v}^10)"))) for v in places):
                out.append(u)
    return out


def selmer_step(pari, d, q, D, reps):
    """the nonzero classes with square norm, the group cut out in each class of the eight, and the facts"""
    Lq, gens, sel = h1_classes(pari, D["Lpol"], (2, d, q))
    rng = random.Random(1)
    W, groups, full = {}, {}, True
    for key, m in sorted(reps.items(), key=str):
        W[key] = {}
        for v in (2, d, q):
            g, want = span_image(pari, Lq, D["a4"], D["a6"], -m, v, rng)
            full &= len(g) == want
            W[key][v] = g
        groups[key] = cut(pari, Lq, sel, W[key], (2, d, q))
    first = next(iter(groups.values()))
    xe = [i for i in first if same_class(pari, D["Lnf"], sel[i], D["xi"])]
    triv = trivial_at(pari, Lq, sel, (2, d, q, 0))
    split = split_at(pari, d, q, (2, d, q, 0))
    facts = dict(rank=len(gens), nsel=len(sel), full=full, same=all(g == first for g in groups.values()),
                 size=len(first), xe=xe, triv=triv, split=split)
    return Lq, sel, first, W, facts


def selmer_mutants(pari, d, q, D, Lq, sel, first, W, reps):
    """each returns whether the check it breaks fails"""
    out = {}
    rng = random.Random(2)
    key, m = next(iter(sorted(reps.items(), key=str)))
    gens, want = span_image(pari, Lq, D["a4"], D["a6"], -m, 2, rng, extra=1, tries=3000)
    out["local image at 2 sampled to one dimension above its bound"] = len(gens) < want
    _, _, small = h1_classes(pari, D["Lpol"], (2, d))
    inside = [i for i in first if any(same_class(pari, D["Lnf"], sel[i], u) for u in small)]
    out["S = {2, d} in place of {2, d, q}"] = len(inside) < len(first)
    nu = next(a for a in range(2, d) if int(pari.kronecker(a, d)) == -1)
    gd, _ = span_image(pari, Lq, D["a4"], D["a6"], -m * nu, d, rng)
    out["D a nonsquare at d"] = cut(pari, Lq, sel, {**W[key], d: gd}, (2, d, q)) != first
    gq, _ = span_image(pari, Lq, D["a4"], D["a6"], 1, q, rng)
    out["the unramified line of E at q in place of the line of E^(D)"] = cut(pari, Lq, sel, {**W[key], q: gq},
                                                                         (2, d, q)) != first
    out["Ш¹: classes trivial at q and ∞ only"] = len(trivial_at(pari, Lq, sel, (q, 0))) > 0
    out["Ш¹: quadratic fields split at q only"] = len(split_at(pari, d, q, (q,))) > 0
    return out


def symbol(pari, D, e, p):
    """the symbols of e at the two primes of F of degree 3 over a cell prime p"""
    F = D["F"]
    if p not in D["prm"]:
        pr = [x for x in pari.idealprimedec(F, p) if int(x[3]) == 3]
        assert len(pr) == 2
        D["prm"][p] = [pari.nfmodprinit(F, x) for x in pr]
    return [int(not pari.issquare(pari.nfmodpr(F, e, mp))) for mp in D["prm"][p]]


def cond_norm(pari, D, alpha):
    Fw = D["Fw"]
    cond = pari.rnfconductor(Fw, pari("y") ** 2 - pari.subst(alpha, "x", pari("w")))
    nm = int(pari.idealnorm(Fw, cond[0][0]))
    return nm, [int(p) for p in pari.factor(nm)[0]], [int(r) for r in cond[0][1]]


def norm_solutions(pari, D, d, q, xi2, even=True):
    """all α in F(S, 2) with square norm to Q and N_{F/L}(α) ≡ ξ₂, with even valuation at the degree-1 primes over q
    where `even`, and the products of the basis whose norm is trivial in L"""
    F = D["F"]
    pari.setrand(1)
    els = norm_square_basis(pari, F, f2_space(pari, F, sorted((2, d, q))))
    prs = pari.idealprimedec(F, q)
    assert sorted(int(pr[3]) for pr in prs) == [1, 1, 2, 2]
    deg1 = [pr for pr in prs if int(pr[3]) == 1]
    sols, kernel = [], []
    for c in itertools.product((0, 1), repeat=len(els)):
        if not any(c):
            continue
        al = combine(pari, F, els, c)
        if even and any(int(pari.nfeltval(F, al, pr)) % 2 for pr in deg1):
            continue
        nrm = pari.lift(pari.rnfeltnorm(D["R"], pari.rnfeltabstorel(D["R"], al)))
        if same_class(pari, D["Lnf"], nrm, xi2):
            sols.append(al)
        elif int(pari.issquare(nrm)):
            kernel.append(al)
    return sols, kernel, prs


def count_s(pari, D, al, n, cache):
    tot = 0
    for p in pari.factor(n)[0]:
        key = int(p)
        if key not in cache:
            cache[key] = symbol(pari, D, al, key)[0]
        tot += cache[key]
    return tot


def alpha_step(pari, d, q, D, sel, G, fam, res, classes, cells):
    """ξ₂, the solutions grouped by symbol vector, and α_q"""
    xe = [i for i in G if same_class(pari, D["Lnf"], sel[i], D["xi"])]
    i2 = [i for i in G if i not in xe][0]
    sols, kernel, prs = norm_solutions(pari, D, d, q, sel[i2])
    groups = {}
    for al in sols:
        vec = tuple(symbol(pari, D, al, p)[0] for p in cells[:300])
        groups.setdefault(vec, []).append(al)
    good = []
    for als in groups.values():
        ks = {(int(res[m][2] == 2) + count_s(pari, D, als[0], fam[m], {})) % 2 for m in classes.values()}
        if len(ks) == 1:
            good.append((als, ks.pop()))
    assert len(good) == 1
    als, kappa = good[0]
    al = min(als, key=lambda a: cond_norm(pari, D, a)[0])
    return dict(alpha=al, kappa=kappa, i2=i2, nsol=len(sols), ngroups=len(groups), nsame=len(als), prs=prs,
                kernel=kernel, groups=groups)


def alpha_facts(pari, d, q, D, sel, G, alpha, cells):
    """the conditions of Step 6 on α"""
    nm, primes, real = cond_norm(pari, D, alpha)
    nrm = pari.lift(pari.rnfeltnorm(D["R"], pari.rnfeltabstorel(D["R"], alpha)))
    which = [i for i in G if same_class(pari, D["Lnf"], nrm, sel[i])]
    xe = [i for i in G if same_class(pari, D["Lnf"], sel[i], D["xi"])]
    alike = all(len(set(symbol(pari, D, alpha, p))) == 1 for p in cells[:200])
    supp = {int(pr[0]) for pr in pari.idealfactor(D["F"], alpha)[0]}
    return dict(nm=nm, primes=primes, real=real, supp=sorted(supp), outside=sorted((set(primes) | supp) - {2, d, q}),
                norm_in_G=bool(which) and which[0] not in xe, alike=alike)


def alpha_mutants(pari, d, q, D, sel, G, A, cells):
    F = D["F"]
    al = A["alpha"]
    out = {}
    r = next(int(p) for p in pari.primes(20) if int(p) not in (2, d, q) and int(p) % 2)
    out["α times a rational prime outside S"] = bool(alpha_facts(pari, d, q, D, sel, G,
        pari.lift(pari.Mod(al * r, F.nf_get_pol())), cells)["outside"])
    pr = next(x for r in pari.primes([cells[199] + 100, cells[199] + 3000]) for x in pari.idealprimedec(F, int(r))
              if int(x[3]) == 1)
    pi_r = pari.nfbasistoalg(F, pari.bnfisprincipal(F, pr, 1)[1])
    bad = alpha_facts(pari, d, q, D, sel, G, pari.lift(pari.Mod(al * pi_r, F.nf_get_pol())), cells)
    out["α times a generator of a prime of F outside S"] = not bad["alike"]
    beta = A["kernel"][0]
    out["α with N_{F/L}(α) a square in place of ξ₂"] = not alpha_facts(pari, d, q, D, sel, G, beta, cells)["norm_in_G"]
    return out


def identity_step(pari, D, fam, res, alpha, classes_of):
    """t + count of every twist, by class of the eight: the values taken in each, and the Selmer rank check"""
    cache = {}
    vals = {}
    sel_rank = True
    for m, n in sorted(fam.items()):
        r1, r2, s = res[m]
        sel_rank &= r2 + s == 2
        k = (int(s == 2) + count_s(pari, D, alpha, n, cache)) % 2
        vals.setdefault(classes_of[m], Counter())[k] += 1
    return vals, sel_rank


def class_of(pari, q, fam):
    return {m: (two_class(m), int(pari.kronecker(-n, q))) for m, n in fam.items()}


def law_failures(pari, D, fam, res, kappa, alpha):
    cache = {}
    bad = 0
    for m, n in fam.items():
        k = count_s(pari, D, alpha, n, cache)
        bad += (res[m][2] == 2) != ((kappa + k) % 2 == 1)
    return bad


OLD = {11: (13, 19, 29), 19: (13, 31, 53), 43: (19, 37, 71), 67: (11, 41, 79), 163: (5, 11, 23)}


def compare_old(pari, d, q, D, alpha, kappa, cells, workers):
    """the primes at which P_{d,q} mod p is two sextics, against those with α_q a nonsquare mod 𝔓_p"""
    if (d, q) in P_DQ:
        P, k = pari(P_DQ[(d, q)]), KAPPA[d]
    else:
        with contextlib.redirect_stdout(io.StringIO()):
            got = field_for(pari, d, q, 300000, workers)
        P, k = got["P"], got["kappa"]
    top = [p for p in cells if p != q and p % 2]
    diff = [p for p in top if (pattern(pari, P, p) == [6, 6]) != bool(symbol(pari, D, alpha, p)[0])]
    wrong = [p for p in top if (pattern(pari, P + 1, p) == [6, 6]) != bool(symbol(pari, D, alpha, p)[0])]
    return k == kappa, len(top), diff, len(wrong)


def generator(pari, F, prs, alpha):
    """a generator of the degree-2 prime over q where α has odd valuation (class number 1)"""
    odd = [pr for pr in prs if int(pr[3]) == 2 and int(pari.nfeltval(F, alpha, pr)) % 2]
    return pari.nfbasistoalg(F, pari.bnfisprincipal(F, odd[0], 1)[1]), len(odd)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--X", type=int, default=500000)
    ap.add_argument("--qmax", type=int, default=200)
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--no-compare", dest="compare", action="store_false")
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    t0 = time.time()
    ident, cobound = group_identity()
    bad_ident, _ = group_identity(bad=True)
    print(f"group: |Γ₀| = 96; ξ₁ ∪ ξ₂ = Cor(y₁ ∪ y₂) at every pair: {ident}; ξ₁ ∪ ξ₂ a coboundary on Γ₀: {cobound}; "
          f"mutant, ω without the action of g: identity holds: {bad_ident}", flush=True)
    assert ident and not cobound and not bad_ident
    total = totalbad = npairs = 0
    muts = Counter()
    for d in a.d:
        D = fixed_field(pari, d)
        assert list(D["F"].bnf_get_cyc()) == []
        qs = [q for q in inert_primes(pari, d, a.qmax) if rank2(pari, D, d, q)]
        _, cellbig = cell_prime_table(pari, D["E"], d, a.X // 5 + 1)
        cells = sorted(cellbig)
        cells_old = [p for p in cells if p <= 20000]
        fams = {q: family(pari, D["E"], d, q, a.X)[0] for q in qs}
        res = ranks(d, sorted({m for f in fams.values() for m in f}), a.workers)
        print(f"d = {d}: F = L(√ξ_E) of class number 1, signature {list(D['F'].nf_get_sign())}; rank-2 inert "
              f"q ≤ {a.qmax}: {qs}; {sum(len(f) for f in fams.values())} twists with m ≤ {a.X}, ellrank direct at "
              f"{FALLBACK[d]}, {time.time() - t0:.0f} s", flush=True)
        for q in qs:
            fam = fams[q]
            reps = eight_classes(pari, d, q, fam)
            assert len(reps) == 8
            cof = class_of(pari, q, fam)
            cc = cells[:3000]
            sq, inert = arithmetic(pari, d, q, D["Lnf"], fam, cc)
            m_bad = next(q * r for r in range(3, 10 ** 4, 2) if pari.isprime(r) and r % q and r % d
                         and int(pari.kronecker(-q * r, d)) != 1)
            p_bad = next(int(p) for p in pari.primes(40) if int(p) % 2 and int(p) not in (d, q)
                         and not inert_in_l(pari, D["Lnf"], int(p)))
            mu = {"a twist that is a nonsquare at d": not arithmetic(pari, d, q, D["Lnf"], {m_bad: 1},
                                                                                  cells[:5])[0],
                  "a prime of n not inert in L": not arithmetic(pari, d, q, D["Lnf"], fam,
                                                                               cells[:5] + [p_bad])[1]}
            print(f"classes, d = {d}, q = {q}: {len(fam)} twists; −m a square at {d}, q ∥ m, 8 ∤ m at all: {sq}; "
                  f"every one of {len(cc)} cell primes to {cc[-1]} inert in L: {inert}", flush=True)
            assert sq and inert
            pari.setrand(1)
            Lq, sel, G, W, f = selmer_step(pari, d, q, D, reps)
            D["L"] = Lq
            print(f"selmer, d = {d}, q = {q}: L(S, 2) has rank {f['rank']}, {f['nsel']} nonzero classes with square "
                  f"norm; images at 2, {d}, {q} of full dimension in the eight classes: {f['full']}; the same "
                  f"{f['size']} classes cut out in all eight, indices {G}, ξ_E is {f['xe']}", flush=True)
            print(f"sha, d = {d}, q = {q}: classes trivial at 2, {d}, {q}, ∞: {len(f['triv'])}; u ≠ 1 with Q(√u) "
                  f"split there: {len(f['split'])}", flush=True)
            assert f["rank"] == 7 and f["nsel"] == 7 and f["full"] and f["same"]
            assert f["size"] == 3 and len(f["xe"]) == 1
            assert not f["triv"] and not f["split"]
            mu.update(selmer_mutants(pari, d, q, D, Lq, sel, G, W, reps))
            A = alpha_step(pari, d, q, D, sel, G, fam, res, reps, cells)
            af = alpha_facts(pari, d, q, D, sel, G, A["alpha"], cells)
            pi_q, nodd = generator(pari, D["F"], A["prs"], A["alpha"])
            print(f"alpha, d = {d}, q = {q}: ξ₂ is class {A['i2']}; {A['nsol']} solutions of the norm condition in "
                  f"{A['ngroups']} symbol vectors, the good one from {A['nsame']}; α_q has F(√α_q)/F of conductor "
                  f"norm {af['nm']}, primes {af['primes']}, real places ramified {af['real']}; (α) supported on "
                  f"{af['supp']}; outside S: "
                  f"{af['outside']}; N_{{F/L}}(α_q) is a class of G_q other than ξ_E: {af['norm_in_G']}; the two "
                  f"primes of degree 3 give the same symbol at 200 cell primes: {af['alike']}; odd valuation at "
                  f"{nodd} prime of degree 2 over q", flush=True)
            assert not af["outside"] and af["norm_in_G"] and af["alike"]
            mu.update(alpha_mutants(pari, d, q, D, sel, G, A, cells))
            vals, sel_rank = identity_step(pari, D, fam, res, A["alpha"], cof)
            within = all(len(c) == 1 for c in vals.values())
            ks = {k for c in vals.values() for k in c}
            kappa = A["kappa"]
            n1 = q if q % 4 == 3 else 4 * q
            base = {key: (int(res[m][2] == 2) + count_s(pari, D, A["alpha"], fam[m], {})) % 2
                    for key, m in reps.items()}
            print(f"identity, d = {d}, q = {q}: at all {len(fam)} twists t + count takes one value in each of the "
                  f"eight classes: {within}", flush=True)
            print(f"base, d = {d}, q = {q}: eight base cases m = {sorted(reps.values())}, ellrank s = "
                  f"{[res[m][2] for m in sorted(reps.values())]}, κ_c = {sorted(set(base.values()))}, κ = {kappa} = "
                  f"[s = 2] at n = 1 (m = {n1}): {kappa == int(res[n1][2] == 2)}", flush=True)
            assert within and len(ks) == 1 and ks == {kappa} and kappa == int(res[n1][2] == 2) and sel_rank
            assert set(base.values()) == {kappa}
            mu["κ + 1 at the eight base cases"] = all(k != 1 - kappa for k in base.values())
            kshift = {}
            for chi in (-1, 2, q):
                ac = pari.lift(pari.Mod(A["alpha"] * chi, D["F"].nf_get_pol()))
                kshift[chi] = {(int(res[m][2] == 2) + count_s(pari, D, ac, fam[m], {})) % 2 for m in reps.values()}
            mu["α times −1, 2 or q at the eight base cases"] = all(len(v) == 2 for v in kshift.values())
            mu["α_q replaced by α_q/π_q in the identity"] = not all(len(c) == 1 for c in identity_step(
                pari, D, fam, res, pari.lift(pari.Mod(A["alpha"] / pi_q, D["F"].nf_get_pol())), cof)[0].values())
            if a.compare and q in OLD.get(d, ()):
                same_k, ntop, diff, nwrong = compare_old(pari, d, q, D, A["alpha"], kappa, cells_old, a.workers)
                print(f"compare, d = {d}, q = {q}: κ of P_{{d,q}} is κ: {same_k}; at the {ntop} cell primes to "
                      f"{cells_old[-1]} the set of P_{{d,q}} (two sextics) and that of α_q differ at {len(diff)}; "
                      f"mutant, P + 1 in place of P: differ at {nwrong}", flush=True)
                assert same_k and not diff and nwrong > 0
            tot = len(fam)
            bad = law_failures(pari, D, fam, res, kappa, A["alpha"])
            mu["κ + 1 in the law"] = law_failures(pari, D, fam, res, kappa + 1, A["alpha"]) == tot
            total += tot
            totalbad += bad
            npairs += 1
            kinds = Counter("n = 1" if n == 1 else "prime" if pari.isprime(n) else "composite" for n in fam.values())
            print(f"law, d = {d}, q = {q:3d}: κ = {kappa}; {tot} twists ({dict(kinds)}), 2-Selmer rank r₂ + s = 2 at "
                  f"all, failures {bad}; s = 2 at {sum(res[m][2] == 2 for m in fam)}", flush=True)
            failed = [k for k, v in mu.items() if not v]
            print(f"mutants, d = {d}, q = {q}: {len(mu)} changed inputs, each fails its step; not failing: {failed}",
                  flush=True)
            assert bad == 0 and not failed
            for k in mu:
                muts[k] += 1
    print(f"total: {npairs} pairs, {total} twists, failures {totalbad}; ellrank called directly at "
          f"{sum(FALLBACK.values())} twists (none skipped); each of the {len(muts)} mutants fails at "
          f"{sorted(set(muts.values()))} pairs; {time.time() - t0:.0f} s")
    for k in muts:
        print(f"  mutant: {k}")
    assert totalbad == 0 and set(muts.values()) == {npairs}


if __name__ == "__main__":
    main()
