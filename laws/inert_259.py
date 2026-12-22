"""Law (259): the 4-part of Ш over the (q1, q2)-family of (258), and the family m = 8n at d = 19.

Notation of inert_258.py. For a pair (q1, q2) with Sel_2 of dimension r = 2 or 4, the same group Sel = ⟨ξ_1, …, ξ_r⟩ ⊂
H¹(G_S, V), S = {2, d, q1, q2, ∞}, serves every D of the family, and the Cassels–Tate pairing on it is an alternating
matrix M(D) over F_2 whose rank is the s of ellrank. The 16 classes of m are the class of n mod 8 and the signs
(−n/q1), (−n/q2). The claim, with F_i = L(√ξ_i) and α_ij ∈ F_i(S, 2) with N_{F_i/L}(α_ij) ≡ ξ_j or ξ_i ξ_j in L^×/□
(steps 3 to 5 of (255), with D' a square at all of S inside a class):

  s(n) = rank(M + Σ_{p | n} N_p),   N_p(i, j) = [α_ij is a nonsquare at a prime of F_i of degree 3 over p],

for one alternating matrix M, which is M(1), and all n of the family. For r = 2 this is [s = 2] = κ + #{p | n : p ∈ 𝒮}.
The steps:

  group    Sel from the local images at 2, d, q1, q2, with exponent vectors; no nonzero class of L(S, 2) with
           square norm is trivial on S ∪ {∞} and no u ≠ 1 of ⟨−1, 2, d, q1, q2⟩ is split there
           (Ш¹_S(V) = Ш¹_S(Z/2) = 0).
  data     ellrank at m = q1 q2 n or 4 q1 q2 n, n ≤ NMAX in the cell (odd, squarefree, every prime inert in L).
  fail     s is not constant on any of the 16 classes (of 10 or more twists). For r = 2 the additive law with one
           κ holds. For r = 4 the additive laws for [s = 4] and for s/2 mod 2 fail.
  alpha    α_ij from the norm equation: one solution each. Solutions differ by the characters (−1/p), (2/p), (q1/p),
           (q2/p) of p, which are characters of the class of n, so they move M by an affine function of the class.
  fit      in each of the 16 classes exactly one M_c ∈ Alt_r(F_2) has rank(M_c + Σ N_p) = s(n) at all n of the class;
           c ↦ M_c(i, j) is affine in the class for each entry. Subtracting the linear part from N_p gives one M, the
           same in all classes, and M = M_{class of n = 1}.
  law      rank(M + Σ N_p) = s at every twist.
controls: the additive laws at r = 4; M with every entry flipped; N_p of another pair; N_p dropped; N_p with one
entry changed.
q = 2: Sel_2(E^(−8n)) from the local images at 2 and d: rank 2 at d = 19 in all four classes at 2 and 0 at the
other four d, for m = 8n ≤ 10^5. At d = 19 the same law with r = 2 and S = {2, d}.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_259.py [--d 11 ...] [--workers 3] [--nmax 4000]
"""

import argparse
import itertools
import random
import time
from multiprocessing import get_context

import cypari2
import numpy as np
from sympy import factorint, jacobi_symbol

import inert_258 as I
from inert_255_proof import in_span, loc_sq
from inert_256_fit import cell_prime_table, combine, f2_space, h1_classes, local_image, norm_square_basis
from inert_256_fit import same_class, setup
from inert_257 import inert_primes
from inert_cassels import symbols

DS = (11, 19, 43, 67, 163)


def kron(a, q):
    return int(jacobi_symbol(a % q, q))


def family_ns(pari, E, d, nmax):
    """odd squarefree n ≤ nmax, every prime in the cell (inert in L), d ∤ n"""
    ps, cell = cell_prime_table(pari, E, d, nmax)
    ok = np.ones(nmax + 1, dtype=bool)
    ok[0] = False
    ok[::2] = False
    ok[d::d] = False
    for p in ps:
        if p in cell:
            ok[p * p::p * p] = False
        else:
            ok[p::p] = False
    return [int(n) for n in np.flatnonzero(ok)]


def solve_f2(rows, rhs, nvar):
    """is the system rows · x = rhs over F_2 consistent; rows are bit masks"""
    piv = {}
    for r, b in zip(rows, rhs):
        v = r | (b << nvar)
        while True:
            low = v & ((1 << nvar) - 1)
            if not low:
                if v >> nvar:
                    return False
                break
            h = low.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                break
    return True


def additive(data, tfun):
    """t(n) = κ + Σ_{p | n} f(p) with one κ and f depending on p only: consistent?"""
    ps = sorted({p for n in data for p in factorint(n)})
    idx = {p: i for i, p in enumerate(ps)}
    kappa = 1 << len(ps)
    rows = [sum(1 << idx[p] for p in factorint(n)) | kappa for n in data]
    return solve_f2(rows, [tfun(s) for s in data.values()], len(ps) + 1), len(data), len(ps)


def class_constancy(data, label, big=10):
    """classes with at least `big` twists on which s is constant, and the number of such classes"""
    cls = {}
    for n, s in data.items():
        cls.setdefault(label(n), []).append(s)
    sized = [v for v in cls.values() if len(v) >= big]
    return sum(1 for v in sized if len(set(v)) == 1), len(sized)


def alt_rank(M, r):
    rows = [[(M[(min(i, j), max(i, j))] if i != j else 0) for j in range(r)] for i in range(r)]
    return I.f2_rank(rows)


def sel_group(pari, d, a4, a6, Lpol, primes, rng, dd, d2s):
    """Sel_2 of the family, in every class at 2 (the twists d2s), as (mask, class) over the generators of L(S, 2), and
    the checks of Ш¹_S; dd is the twist whose line at d is used"""
    L, gens, _ = h1_classes(pari, Lpol, [2, d] + primes)
    S = [2, d] + primes
    ls = {(2, k): local_image(pari, L, a4, a6, D2, 2, rng) for k, D2 in enumerate(d2s)}
    ls[(d, 0)] = local_image(pari, L, a4, a6, dd, d, rng)
    for q in primes:
        ls[(q, 0)] = local_image(pari, L, a4, a6, q, q, rng)
    sel, allcl = [], []
    for r in range(1, len(gens) + 1):
        for sub in itertools.combinations(range(len(gens)), r):
            u = pari(1)
            for i in sub:
                u = pari.lift(pari.Mod(u * gens[i], Lpol))
            if not int(pari.issquare(pari.norm(pari.Mod(u, Lpol)))):
                continue
            mask = sum(1 << i for i in sub)
            allcl.append(u)
            if all(in_span(pari, L, ls[k], u, k[0]) for k in ls):
                sel.append((mask, u))
    triv = [u for u in allcl if all(loc_sq(pari, L, u, v) for v in S + [0])]
    split = [math_prod for r in range(1, 6) for sub in itertools.combinations([-1, 2, d] + primes, r)
             for math_prod in [int(np.prod(sub))]
             if math_prod > 0 and all(int(pari.issquare(pari(math_prod) + pari(f"O({v}^12)"))) for v in S)]
    assert not triv and not split
    return L, sel


def basis_of(sel):
    chosen, masks = [], []
    for m, u in sel:
        if I.f2_rank([[(x >> k) & 1 for k in range(64)] for x in masks + [m]]) > len(masks):
            masks.append(m)
            chosen.append(u)
    return chosen


def solve_entries(pari, Lpol, Lnf, L0, xs, S, primes):
    """for i < j, f_ij(p) from one solution of N_{F_i/L}(α) ≡ ξ_j (or ξ_i ξ_j) in F_i(S, 2)"""
    r = len(xs)
    out = {}
    for i in range(r - 1):
        rnf = pari.rnfequation(L0, pari("x") ** 2 - xs[i], 1)
        F = pari.bnfinit(rnf[0], 1)
        R = pari.rnfinit(L0, pari("x") ** 2 - xs[i])
        els = norm_square_basis(pari, F, f2_space(pari, F, sorted(S)))
        sy = {p: symbols(pari, F, els, p) for p in primes}
        assert all(v is not None for v in sy.values())
        targets = {}
        for j in range(i + 1, r):
            targets[(i, j, "xj")] = xs[j]
            targets[(i, j, "xixj")] = pari.lift(pari.Mod(xs[i] * xs[j], Lpol))
        found = {}
        for c in itertools.product((0, 1), repeat=len(els)):
            if not any(c) or len(found) == len(targets):
                continue
            al = combine(pari, F, els, c)
            nrm = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, al)))
            for key, t in targets.items():
                if key not in found and same_class(pari, Lnf, nrm, t):
                    found[key] = c
        for j in range(i + 1, r):
            key = (i, j, "xj") if (i, j, "xj") in found else (i, j, "xixj")
            c = found[key]
            vec = {}
            for p in primes:
                a, b = (sum(x * y for x, y in zip(c, s)) % 2 for s in sy[p])
                assert a == b
                vec[p] = a
            out[(i, j)] = (vec, key[2], (F, els, c))
    return out


def fit_law(pari, data, label, coord, entries, r, vecs):
    """the unique M_c per class, the affine test, and the matrices M and N'_p of the law"""
    prs = list(itertools.combinations(range(r), 2))
    classes = {}
    for n, s in data.items():
        classes.setdefault(label(n), []).append(n)
    mats = [dict(zip(prs, bits)) for bits in itertools.product((0, 1), repeat=len(prs))]
    Mc, multi = {}, 0
    for c, ns in classes.items():
        good = []
        for M0 in mats:
            ok = True
            for n in ns:
                M = dict(M0)
                for p in factorint(n):
                    for pr in prs:
                        M[pr] ^= vecs[pr][p]
                if alt_rank(M, r) != data[n]:
                    ok = False
                    break
            if ok:
                good.append(M0)
        multi += len(good) != 1
        if len(good) == 1:
            Mc[c] = good[0]
    return classes, Mc, multi


def affine_correct(Mc, label, coord, r, base_label):
    """M_c(i, j) = a + Σ lin_k coord_k(c): the linear parts, and the number of entries for which this holds"""
    prs = list(itertools.product(range(r), range(r)))
    prs = [(i, j) for i, j in prs if i < j]
    by_coord = {coord(c): c for c in Mc}
    assert len(by_coord) == len(Mc) == 16 or len(Mc) == 4
    nco = len(next(iter(by_coord)))
    c1 = coord(base_label)
    lin, nok = {}, 0
    for pr in prs:
        a = Mc[base_label][pr]
        ls = []
        for k in range(nco):
            x = tuple(b ^ (i == k) for i, b in enumerate(c1))
            ls.append(Mc[by_coord[x]][pr] ^ a)
        lin[pr] = ls
        nok += all((a ^ sum(lk * (xk ^ bk) for lk, xk, bk in zip(ls, x, c1))) % 2 == Mc[c][pr]
                   for x, c in by_coord.items())
    return lin, nok, len(prs)


def law_family(pari, d, Lpol, Lnf, L0, a4, a6, data, label, coord, delta, primes_S, r_expect, rng, dd, d2s):
    """everything for one family; returns the printed summary and the vectors"""
    S = [2, d] + primes_S
    L, sel = sel_group(pari, d, a4, a6, Lpol, primes_S, rng, dd, d2s)
    assert len(sel) == 2 ** r_expect - 1
    xs = basis_of(sel)
    primes = sorted({p for n in data for p in factorint(n)})
    ent = solve_entries(pari, Lpol, Lnf, L0, xs, S, primes)
    prs = list(ent)
    vecs = {pr: ent[pr][0] for pr in prs}
    classes, Mc, multi = fit_law(pari, data, label, coord, ent, r_expect, vecs)
    base = label(1)
    lin, nok, nent = affine_correct(Mc, label, coord, r_expect, base)
    nco = len(coord(base))
    vecs2 = {}
    for pr in prs:
        vecs2[pr] = {p: vecs[pr][p] ^ (sum(lin[pr][k] * delta(p)[k] for k in range(nco)) % 2) for p in primes}
    M = dict(Mc[base])
    return dict(xs=xs, ent=ent, vecs=vecs2, lin=lin, M=M, classes=classes, Mc=Mc, multi=multi, nok=nok, nent=nent,
                options=[ent[pr][1] for pr in prs], nclasses=len(classes), nsel=len(sel))


def poly_check(pari, res, label_chars, primes, show):
    """r = 2: α' = α · u with u ∈ ⟨−1, 2, q1*, q2*⟩ the product of the characters of the correction. P is the degree
    12 field of F(√α'); at the primes p of the data, P mod p is two sextics where the symbol is 1, four cubics if 0"""
    pr = (0, 1)
    F, els, c = res["ent"][pr][2]
    u = 1
    for k, base in enumerate(label_chars):
        if res["lin"][pr][k]:
            u *= base
    al = combine(pari, F, els, c)
    al = pari.lift(pari.Mod(al * u, F.nf_get_pol()))
    w = pari("w")
    Fw = pari.bnfinit(pari.subst(F.nf_get_pol(), "x", w), 1)
    P = pari.polredabs(pari.rnfequation(Fw, pari("y") ** 2 - pari.subst(al, "x", w)))
    disc = int(pari.poldisc(P))
    seen = bad = 0
    for p in primes:
        if disc % p == 0:
            continue
        degs = sorted(int(pari.poldegree(f)) for f in pari.factormod(P, p)[0])
        assert degs in ([3, 3, 3, 3], [6, 6]), (p, degs)
        seen += 1
        bad += (degs == [6, 6]) != bool(res["vecs"][pr][p])
    return P if show else None, int(pari.poldegree(P)), seen, bad


def check_law(data, vecs, M, r):
    prs = list(M)
    bad = 0
    for n, s in data.items():
        X = dict(M)
        for p in factorint(n):
            for pr in prs:
                X[pr] ^= vecs[pr][p]
        bad += alt_rank(X, r) != s
    return bad


def run_pair(pari, pool, d, E, a4, a6, Lpol, Lnf, L0, ns, q1, q2, r, tag, prev):
    t0 = time.time()
    f = {n: I.fund(q1 * q2 * n) for n in ns}
    ms = set(f.values())
    got, fb = I.ranks(pool, ms)
    data, rank_bad = {}, 0
    for n in ns:
        r0, r1, s = got[f[n]]
        rank_bad += r1 + s != r
        data[n] = s

    def label(n):
        return (n % 8, kron(-n, q1), kron(-n, q2))

    def coord(c):
        return (int(c[0] % 4 == 3), int(c[0] in (3, 5)), int(c[1] < 0), int(c[2] < 0))

    l1 = label(1)

    def delta(p):
        a, b = coord(label(p)), coord(l1)
        return tuple(x ^ y for x, y in zip(a, b))

    ncon, ncl = class_constancy(data, label)
    t_r = lambda s: int(s == r)  # noqa: E731
    t_h = lambda s: (s // 2) % 2  # noqa: E731
    add_r = additive(data, lambda s: t_r(s))
    add_h = additive(data, lambda s: t_h(s))
    res = law_family(pari, d, Lpol, Lnf, L0, a4, a6, data, label, coord, delta, [q1, q2], r, random.Random(1), -1, [1])
    bad = check_law(data, res["vecs"], res["M"], r)
    primes = sorted({p for n in data for p in factorint(n)})
    ctrl = {}
    ctrl["M flipped"] = check_law(data, res["vecs"], {pr: v ^ 1 for pr, v in res["M"].items()}, r)
    prs = list(res["M"])
    ctrl["N_p dropped"] = sum(alt_rank(res["M"], r) != s for s in data.values())
    flip = {pr: dict(res["vecs"][pr]) for pr in prs}
    flip[prs[0]] = {p: v ^ (p % 3 == 1) for p, v in flip[prs[0]].items()}
    ctrl["one entry changed"] = check_law(data, flip, res["M"], r)
    if prev is not None:
        pv, pM = prev
        if all(p in pv[prs[0]] for p in primes) and list(pv) == prs:
            ctrl["N_p of the previous pair"] = check_law(data, pv, res["M"], r)
    hist = {k: sum(1 for s in data.values() if s == k) for k in (0, 2, 4)}
    pol = ""
    if r == 2:
        chars = (-1, 2, q1 if q1 % 4 == 1 else -q1, q2 if q2 % 4 == 1 else -q2)
        P, deg, seen, pbad = poly_check(pari, res, chars, primes, prev is None and tag == "dev")
        assert pbad == 0
        pol = f"; P of degree {deg} cuts out 𝒮 at {seen} primes, failures {pbad}"
        pol += f", P = {P}" if P is not None else ""
    print(f"  {tag} d = {d}, q = ({q1}, {q2}): r = {r}, {len(data)} twists, rank r₂ + s = {r} at all: {rank_bad == 0}, "
          f"s hist {hist}, ellrank fallbacks {fb}; s constant on {ncon} of {ncl} classes of 10 or more twists; "
          f"additive [s = r] {add_r[0]}, [s/2] {add_h[0]} ({add_r[1]} twists, {add_r[2]} primes); options "
          f"{res['options']}; classes with one M_c {res['nclasses'] - res['multi']} of {res['nclasses']}, entries "
          f"affine in the class {res['nok']} of {res['nent']}; M = {[v for v in res['M'].values()]}, law failures "
          f"{bad}{pol}; controls fail at {ctrl}; {time.time() - t0:.0f} s", flush=True)
    assert rank_bad == 0 and bad == 0 and res["multi"] == 0 and res["nok"] == res["nent"] and ncon == 0
    assert (add_r[0] and add_h[0]) if r == 2 else not (add_r[0] or add_h[0])
    assert ctrl["N_p dropped"] > 0 and ctrl["one entry changed"] > 0
    assert all(v is None or v > 0 for v in ctrl.values())
    return res["vecs"], res["M"], hist


def pick_pairs(pari, d, qmax):
    st = I._st
    qs = inert_primes(pari, d, qmax)
    info = {q: I.q_info((q, True, qs)) for q in qs}
    out = []
    for x, y in itertools.combinations(qs, 2):
        pr = I.predict(st["a"], info, x, y)
        if pr[0] in (2, 4):
            out.append((x * y, x, y, pr[0], pr[1], pr[2]))
    out.sort()
    l2 = [p for p in out if p[3] == 2]
    l4 = [p for p in out if p[3] == 4]
    dev = l2[:4] + l4[:3]
    fresh = [p for p in l2 if p[1] >= 100][:3] + [p for p in l2 if p[4] == 0 and st["a"] == 2 and p not in dev][:1]
    fresh += l4[3:5]
    return dev, fresh


def pair_section(d, workers, nmax, t0):
    I.init(d, 2 * 10 ** 9)
    pari = I._st["pari"]
    pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    Lnf = pari.nfinit(Lpol)
    L0 = pari.bnfinit(Lpol, 1)
    dev, fresh = pick_pairs(pari, d, 300)
    nss = {2: family_ns(pari, E, d, nmax), 4: family_ns(pari, E, d, 2 * nmax)}
    print(f"pairs, d = {d}: family n ≤ {nmax} ({len(nss[2])} values) for r = 2, n ≤ {2 * nmax} ({len(nss[4])} values) "
          f"for r = 4; development pairs (explored first) "
          f"{[(p[1], p[2], p[3]) for p in dev]}, fresh pairs {[(p[1], p[2], p[3]) for p in fresh]}", flush=True)
    with get_context("spawn").Pool(workers, initializer=I.init, initargs=(d, 7 * 10 ** 8)) as pool:
        prev = {2: None, 4: None}
        for tag, lst in (("dev", dev), ("fresh", fresh)):
            for _, x, y, r, v, c in lst:
                prev[r] = run_pair(pari, pool, d, E, a4, a6, Lpol, Lnf, L0, nss[r], x, y, r, tag, prev[r])[:2]
    print(f"d = {d} pairs done, {time.time() - t0:.0f} s", flush=True)


def q2_section(workers, t0):
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.setrand(1)
    rows = {}
    for d in DS:
        E, a4, a6, Lpol = setup(pari, d)
        L, gens, W = h1_classes(pari, Lpol, (2, d))
        rng = random.Random(1)
        ld = local_image(pari, L, a4, a6, 1, d, rng)
        _, cell = cell_prime_table(pari, E, d, 200)
        cl = sorted(cell)
        prods = sorted({1} | set(cl) | {x * y for x in cl for y in cl if x < y})
        out = []
        for res in (1, 3, 5, 7):
            n = next(k for k in prods if k % 8 == res)
            D = -2 * n
            assert kron(D, d) == 1
            l2 = local_image(pari, L, a4, a6, D, 2, rng)
            out.append(sum(1 for u in W if in_span(pari, L, l2, u, 2) and in_span(pari, L, ld, u, d)))
        rows[d] = out
        if d == 19:
            d2s19 = [-2 * next(k for k in prods if k % 8 == res) for res in (1, 3, 5, 7)]
        print(f"q = 2, d = {d}: D = −8n is a square at d; classes of W in the lines at 2 and d, for n ≡ 1, 3, 5, 7 "
              f"(mod 8): {out} nonzero classes, so Sel_2 has rank {[(c + 1).bit_length() - 1 for c in out]}",
              flush=True)
    assert rows[19] == [3, 3, 3, 3] and all(v == [0, 0, 0, 0] for d, v in rows.items() if d != 19)
    for d in DS:
        E, a4, a6, Lpol = setup(pari, d)
        ns = family_ns(pari, E, d, 12500)
        with get_context("spawn").Pool(workers, initializer=I.init, initargs=(d, 7 * 10 ** 8)) as pool:
            got, fb = I.ranks(pool, [8 * n for n in ns if 8 * n <= 10 ** 5])
        ranks = {r1 + s for m, (r0, r1, s) in got.items()}
        print(f"q = 2 check, d = {d}: {len(got)} twists m = 8n ≤ 10^5, r₂ + s takes the values {sorted(ranks)}; "
              f"ellrank fallbacks {fb} of {len(got)}", flush=True)
        assert ranks == ({2} if d == 19 else {0})
        if d == 19:
            data19 = {n: got[8 * n][2] for n in ns if 8 * n <= 10 ** 5}
    d = 19
    E, a4, a6, Lpol = setup(pari, d)
    Lnf = pari.nfinit(Lpol)
    L0 = pari.bnfinit(Lpol, 1)

    def label(n):
        return n % 8

    def coord(c):
        return (int(c % 4 == 3), int(c in (3, 5)))

    def delta(p):
        return tuple(x ^ y for x, y in zip(coord(label(p)), coord(1)))

    ncon, ncl = class_constancy(data19, label)
    add_r = additive(data19, lambda s: int(s == 2))
    res = law_family(pari, d, Lpol, Lnf, L0, a4, a6, data19, label, coord, delta, [], 2, random.Random(1), 1, d2s19)
    bad = check_law(data19, res["vecs"], res["M"], 2)
    flip = {pr: {p: v ^ (p % 3 == 1) for p, v in vv.items()} for pr, vv in res["vecs"].items()}
    cbad = check_law(data19, flip, res["M"], 2)
    kbad = check_law(data19, res["vecs"], {pr: v ^ 1 for pr, v in res["M"].items()}, 2)
    hist = {k: sum(1 for s in data19.values() if s == k) for k in (0, 2)}
    print(f"q = 2 law, d = 19: {len(data19)} twists, s hist {hist}, s constant on {ncon} of {ncl} classes (n mod 8), "
          f"additive with one κ: {add_r[0]}; classes with one M_c {res['nclasses'] - res['multi']} of "
          f"{res['nclasses']}, "
          f"entries affine {res['nok']} of {res['nent']}, M = {list(res['M'].values())}, options {res['options']}; "
          f"law failures {bad}; controls: one symbol changed fails at {cbad}, κ + 1 fails at {kbad}; "
          f"{time.time() - t0:.0f} s", flush=True)
    assert bad == 0 and cbad > 0 and kbad > 0 and res["multi"] == 0 and res["nok"] == res["nent"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--nmax", type=int, default=4000)
    ap.add_argument("--no-q2", action="store_true")
    a = ap.parse_args()
    t0 = time.time()
    for d in a.d:
        pair_section(d, a.workers, a.nmax, t0)
    if not a.no_q2:
        q2_section(a.workers, t0)
    print(f"total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
