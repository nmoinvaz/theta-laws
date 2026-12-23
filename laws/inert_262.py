"""Law (262): the 4-part of Ш over the (q_1, q_2, q_3)-family, and the 2-adic valuation of the central value.

Notation of inert_259.py, inert_259_kappa.py, inert_261.py and proofs/inert-262.md. For d in {11, 19, 43, 67, 163} and a
set T = {q_1, …, q_k} of odd primes inert in K = Q(√−d), the family is D = −m, m = q_1 ⋯ q_k n or 4 q_1 ⋯ q_k n, n odd
squarefree with every prime inert in L (the cell). By (261) Sel_2(E^(D)) is one group G_T of dimension r, with
s = (−1)^{k+1} (D = −m): for k = 3, s = +1, a = 1 and A = ⟨ξ_E⟩. For r ≥ 2 let M_c be the matrix of the Cassels–Tate
pairing on G_T in the class c of D: (n mod 8, (−n/q_1), …, (−n/q_k)), 4 · 2^k classes, with coordinates
x = ([n ≡ 3 mod 4], [n ≡ ±3 mod 8], [(−n/q_1) = −1], …). The claim, with N_p(i, j) the symbol of α_ij at a prime of
degree 3 over p, α_ij ∈ F_i(S, 2), N_{F_i/L}(α_ij) ≡ ξ_j or ξ_i ξ_j, F_i = L(√ξ_i), S = {2, d} ∪ T:

  s(n) = rank(M_c + Σ_{p | n} N_p)   with   M_c(i, j) = A + b_1 x_1 + a_2 x_2 + Σ_t a_{q_t} x_{2+t},

a_{q_t} = [v_𝔔(α) odd] + τ read from the valuations of α at the primes 𝔔 of F_i over the degree-1 prime of L over q_t.
The steps, each with a control (a mutant that must fail), printed one line per set T:

  hyp      H1 to H4 of (259) for T: no root of the cubic in Q_2, one real place of L, d ≡ 3 mod 8, every q inert in K,
           every class of H¹(G_S, V) of even valuation at the degree-1 prime over each q, and n → −dn adds
           (0, 1, 1, …, 1) to x. Controls: five changed inputs.
  group    G_T from the Engine of inert_261.py at s = (−1)^{k+1}: r, v, the weight w of φ(ξ_E); H5: no nonzero class of
           H¹(G_S, V) trivial on S ∪ {∞}, no u ≠ 1 of ⟨−1, 2, d, q_t⟩ split there. Control: the same test without the
           places of T and ∞ finds classes.
  data     ellrank at every twist with n ≤ NMAX, r₂ + s = r at all, ellrank(F) in place of ellrank([ellrankinit(E), F])
           after a PARI error, counted. Control: r + 2 in place of r.
  alpha    for every entry (i, j) a basis (ξ, ξ') of the plane ⟨ξ_i, ξ_j⟩ and α ∈ F_ξ(S, 2) with N(α) ≡ ξ', found by
           linear algebra over F₂ on the coordinates of norms in L(S, 2); α has even valuation outside S; symbols at
           the cell primes by nfislocalpower. Controls: α times a prime element outside S; a second solution of the norm
           equation gives symbols that differ by a character of the class.
  fit      one alternating M_c per class with rank(M_c + Σ N_p) = s at all twists of the class; each M_c(i, j) is a
           sum of local terms f(n mod 8) + Σ g_t((−n/q_t)) (separable) and affine in x; the law with M and N'_p.
           Controls: one data bit flipped; M flipped; N_p dropped; one class value flipped; f(1) flipped.
  val      Proposition C at each q_t: a_{q_t} = [v_𝔔(α) odd] + τ equals the fitted linear part; the three base
           matrices x = 0, e_1, e_2 predict all 4 · 2^k classes and the law holds at the twists of the others; the
           local formula at 2. Controls: τ dropped; the parity at the primes of degree 2; one base matrix flipped.
  case     the number of q_t where both classes of a basis are nonzero (case B2), minimized over the bases of the
           plane, is 1 exactly where v = 1 and w = 3 (r = 2, k = 3), and 0 otherwise. Control: the rule w ≥ 2.
  bsd      the corollary: at the twists with m ≤ 2.8·10⁶/d, v_2(√(dm) L/Ω) = k + 1 + r where s = r, and
           ≥ k + 1 + 2r − s elsewhere, or L = 0; against PARI's L / ellbsd. Controls: k + 1; k + 1 + r at s ≠ r.

ellrank is called as ellrank([ellrankinit(E), F]), and as ellrank(F) after a PARI error; no twist is skipped.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py [--d 11 ...] [--k 3] [--Q 60] [--r4 N]
       [--nmax 8000] [--steps all] [--workers 3] [--bsd] [--limit N] [--sample N]
"""

import argparse
import itertools
import random
import time
from collections import Counter
from multiprocessing import get_context

import cypari2
from sympy import factorint, jacobi_symbol, primerange

import inert_259 as P
import inert_259_kappa as K
import inert_261 as J
from inert_255_proof import loc_sq
from inert_256_fit import combine, f2_space, same_class
from inert_257 import inert_primes
from inert_weighted import CURVES

DS = (11, 19, 43, 67, 163)
_st = {}


def kron(a, q):
    return int(jacobi_symbol(a % q, q))


def prod(T):
    out = 1
    for q in T:
        out *= q
    return out


def label_of(n, T):
    return (n % 8,) + tuple(kron(-n, q) for q in T)


def coord_of(c):
    return (int(c[0] % 4 == 3), int(c[0] in (3, 5))) + tuple(int(x < 0) for x in c[1:])


def coords_of(n, T):
    return coord_of(label_of(n, T))


def sgn(k):
    return 1 if k % 2 else -1


def prime_table(en):
    """the prime ideal of L of each generator of the Engine that is a prime"""
    if hasattr(en, "_ptab"):
        return en._ptab
    pari, L = en.pari, en.L
    t, g = {}, 2
    for p in (2, en.d):
        for pr in pari.idealprimedec(L, p):
            t[g] = pr
            g += 1
    for q in en.pool:
        for k, pr in enumerate(sorted(pari.idealprimedec(L, q), key=lambda x: int(x[3]))):
            t[en.qgens[q] + k] = pr
    en._ptab = t
    return t


def coords(en, T, x):
    """the class of x in L(S, 2) as a mask over the generators idx(T) of the Engine: valuations at the primes of S, then
    the unit left after removing the ideal square outside S"""
    pari, L, Lpol = en.pari, en.L, en.Lpol
    ptab = prime_table(en)
    bits = 0
    y = pari.Mod(x, Lpol)
    for j, gi in enumerate(en.idx(T)):
        if gi >= 2:
            v = int(pari.nfeltval(L, pari.lift(y), ptab[gi]))
            if v:
                y = y / pari.Mod(en.gens[gi], Lpol) ** v
            bits |= (v & 1) << j
    fy = pari.idealfactor(L, pari.lift(y))
    assert all(int(e) % 2 == 0 for e in fy[1]), "not in L(S, 2)"
    if len(fy[1]):
        ideal = pari.idealfactorback(L, fy[0], [int(e) // 2 for e in fy[1]])
        z = pari.lift(pari.nfbasistoalg(L, pari.bnfisprincipal(L, ideal, 1)[1]))
        y = y / pari.Mod(z, Lpol) ** 2
    e = pari.bnfisunit(L, pari.lift(y))
    bits |= (int(e[len(e) - 1]) & 1) << 0
    bits |= (int(e[0]) & 1) << 1
    return bits


def engine(d, Q):
    pari = J.new_pari()
    en = J.Engine(pari, d, inert_primes(pari, d, Q))
    en.Q = Q
    en.Lnf = pari.nfinit(en.Lpol)
    assert len(en.L.bnf_get_fu()) == 1
    return en


def hypotheses(en, T, G, mutant=None):
    """the failed hypotheses H1 to H4; mutant names one changed input"""
    pari, d = en.pari, en.d
    pol = pari("t^3 + t") if mutant == "root in Q_2" else en.Lpol
    pol2 = pari("t^3 - 3*t + 1") if mutant == "three real places" else en.Lpol
    dd = 7 if mutant == "d = 7" else d
    qs = list(T)
    if mutant == "q split in K":
        qs[0] = next(p for p in primerange(3, 400) if jacobi_symbol(-d % p, p) == 1 and p not in T and p != d)
    sign = 1 if mutant == "n* = d n" else -1
    classes = [en.element(m, T) for m in G]
    if mutant == "odd valuation":
        classes = [pari(int(T[0]))] + classes
    bad = []
    if not K.no_root_at_2(pol, pari):
        bad.append("H1:2")
    if not K.one_real(pol2, pari):
        bad.append("H1:inf")
    if dd % 8 != 3:
        bad.append("H2")
    if not all(K.inert_in_K(d, q) for q in qs):
        bad.append("H3:inert")
    if not all(K.even_at_deg1(pari, en.Lnf, x, q) for x in classes for q in T):
        bad.append("H3:val")
    shift = set()
    for n in range(1, 400, 2):
        if n % d and all(n % q for q in T):
            a, b = coords_of(n, T), coords_of(sign * d * n, T)
            shift.add(tuple(x ^ y for x, y in zip(a, b)))
    if shift != {(0,) + (1,) * (len(T) + 1)}:
        bad.append("H4")
    return bad


def h1_masks(en, T):
    """all classes of H¹(G_S, V) = L(S, 2) with square norm, as masks over idx(T)"""
    rows, n = en.rows(T, 0, ())
    nn = 3 + len(T)
    ker = J.f2_solve(rows[:nn], [0] * nn, n)[1]
    out = []
    for c in range(1, 1 << len(ker)):
        m = 0
        for i, kv in enumerate(ker):
            if c >> i & 1:
                m ^= kv
        out.append(m)
    return out


def sha_check(en, T, places_T=True):
    """H5: the classes of H¹(G_S, V) trivial at the places checked, and the u ≠ 1 of ⟨−1, 2, d, q_t⟩ split there"""
    pari, d = en.pari, en.d
    places = [0, 2, d] + (list(T) if places_T else [])
    triv = [m for m in h1_masks(en, T) if all(loc_sq(pari, en.L, en.element(m, T), v) for v in places)]
    gens = [-1, 2, d] + list(T)
    split = []
    for r in range(1, len(gens) + 1):
        for sub in itertools.combinations(gens, r):
            u = prod(sub)
            if u > 0 and all(int(pari.issquare(pari(u) + pari(f"O({v}^20)"))) for v in places if v):
                split.append(u)
    return triv, split


def group_step(en, T):
    """G_T, r, v, the weight w of φ(ξ_E), and the checks of H5; returns the dictionary"""
    k = len(T)
    s = sgn(k)
    law = en.law(T, s)
    G = en.sel(T, s)
    assert len(G) == law["dim"]
    triv, split = sha_check(en, T)
    assert not triv and not split
    ctl, cs = sha_check(en, T, places_T=False)
    assert ctl or cs
    w = bin(law["phi"][0]).count("1") if law["a"] == 1 else None
    return dict(G=G, r=len(G), v=law["v"], a=law["a"], w=w, law=law, ctl=(len(ctl), len(cs)), s=s)


def ainit(d):
    pari = cypari2.Pari()
    pari.allocatemem(7 * 10 ** 8)
    E = pari.ellinit(CURVES[d])
    _st.update(pari=pari, E=E, er=pari.ellrankinit(E), d=d)


def twist_job(ms):
    pari, E, er = _st["pari"], _st["E"], _st["er"]
    out = []
    for m in ms:
        F = pari.ellinit(pari.elltwist(E, -m))
        fb = 0
        try:
            r = pari.ellrank([er, F])
        except cypari2.PariError:
            r = pari.ellrank(F)
            fb = 1
        out.append((m, int(r[0]), int(r[1]), int(r[2]), fb))
    return out


def ranks(pool, ms):
    ms = sorted(set(ms))
    chunks = [ms[i::24] for i in range(24)]
    res = [r for part in pool.imap_unordered(twist_job, chunks) for r in part]
    return {m: (r0, r1, s) for m, r0, r1, s, fb in res}, sum(fb for *_, fb in res)


def fund(m):
    return m if m % 4 == 3 else 4 * m


def class_masks(r):
    return range(1, 1 << r)


def eng_mask(G, cm):
    out = 0
    for i, g in enumerate(G):
        if cm >> i & 1:
            out ^= g
    return out


def field(en, T, tab, e, cache):
    """F = L(√e), F(S, 2) and the classes of the norms of its basis in L(S, 2)"""
    if e not in cache:
        pari, L0 = en.pari, en.L
        eta = tab[e][0]
        rnf = pari.rnfequation(L0, pari("x") ** 2 - eta, 1)
        F = pari.bnfinit(rnf[0], 1)
        R = pari.rnfinit(L0, pari("x") ** 2 - eta)
        S = sorted([2, en.d] + list(T))
        basis = f2_space(pari, F, S)
        nc = [coords(en, T, pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, b)))) for b in basis]
        cache[e] = dict(F=F, R=R, theta=pari.lift(rnf[1]), basis=basis, nc=nc, S=S)
    return cache[e]


def norm_solutions(en, T, fld, target):
    """(a particular solution, kernel) of N(α) ≡ target over F₂ in the basis of F(S, 2), or None"""
    n = len(fld["basis"])
    nb = len(en.idx(T))
    rows = [sum((fld["nc"][t] >> j & 1) << t for t in range(n)) for j in range(nb)]
    return J.f2_solve(rows, [target >> j & 1 for j in range(nb)], n)


def alpha_of(pari, fld, bits):
    return combine(pari, fld["F"], fld["basis"], [bits >> t & 1 for t in range(len(fld["basis"]))])


def valid_alpha(en, T, fld, al, target_elt):
    """N(α) ≡ ξ' (nffactor) and v_𝔓(α) even at every prime outside S"""
    pari = en.pari
    nrm = pari.lift(pari.rnfeltnorm(fld["R"], pari.rnfeltabstorel(fld["R"], al)))
    ok = same_class(pari, en.Lnf, nrm, target_elt)
    fa = pari.idealfactor(fld["F"], al)
    even = all(int(e) % 2 == 0 for pr, e in zip(fa[0], fa[1]) if int(pr[0]) not in fld["S"])
    return ok, even


def symbol_vec(pari, F, al, primes):
    """[α is a nonsquare at a prime of degree 3 over p], the two primes agreeing, v even there"""
    out = {}
    for p in primes:
        dec = [pr for pr in pari.idealprimedec(F, p) if int(pr[3]) == 3]
        assert len(dec) == 2
        vals = []
        for pr in dec:
            assert int(pari.nfeltval(F, al, pr)) % 2 == 0
            vals.append(0 if int(pari.nfislocalpower(F, pr, al, 2)) else 1)
        assert vals[0] == vals[1], p
        out[p] = vals[0]
    return out


def affine_parts(Mc, coord, r, nco):
    """(A, b) per entry from the classes x = 0, e_1, …, and the number of entries affine in x; also the number that are
    separable f(x_1, x_2) + Σ g_t(x_{2+t}) (every mixed second difference vanishes)"""
    by = {coord(c): c for c in Mc}
    assert len(by) == len(Mc) == 2 ** nco
    zero = (0,) * nco
    prs = list(itertools.combinations(range(r), 2))
    lin, nok, nsep = {}, 0, 0
    groups = ((0, 1),) + tuple((k,) for k in range(2, nco))
    for pr in prs:
        h = {x: Mc[by[x]][pr] for x in by}
        A = h[zero]
        b = [h[tuple(int(i == k) for i in range(nco))] ^ A for k in range(nco)]
        lin[pr] = (A, b)
        nok += all((A + sum(bk * xk for bk, xk in zip(b, x))) % 2 == v for x, v in h.items())
        nsep += K.is_sum(h, groups)
    return by, lin, nok, nsep, prs


def is_affine_n(h, nco):
    zero = (0,) * nco
    A = h[zero]
    b = [h[tuple(int(i == k) for i in range(nco))] ^ A for k in range(nco)]
    return all((A + sum(bk * xk for bk, xk in zip(b, x))) % 2 == v for x, v in h.items())


def corrected(vecs, lin, prs, primes, T, nco, c1):
    """N'_p = N_p + Σ_k b_k (x_k(p) + x_k(1)), and M = M_{class of n = 1}"""
    out = {}
    for pr in prs:
        out[pr] = {}
        for p in primes:
            xp = coords_of(p, T)
            out[pr][p] = vecs[pr][p] ^ (sum(lin[pr][1][k] * (xp[k] ^ c1[k]) for k in range(nco)) % 2)
    return out


def predict_from(byx, lin_q, prs, nco, base):
    """M_c of every class from the matrices at x = 0, e_1, e_2 and the constants a_{q_t}"""
    out = {}
    zero = (0,) * nco
    e1 = tuple(int(i == 0) for i in range(nco))
    e2 = tuple(int(i == 1) for i in range(nco))
    for x in itertools.product((0, 1), repeat=nco):
        out[x] = {}
        for pr in prs:
            A = byx[zero][pr]
            b1, b2 = byx[e1][pr] ^ A, byx[e2][pr] ^ A
            out[x][pr] = (A + b1 * x[0] + b2 * x[1] + sum(a * xx for a, xx in zip(lin_q[pr], x[2:]))) % 2
    return out


def rank_fail(data, prs, vecs, M, r):
    bad = 0
    for n, s in data.items():
        X = dict(M)
        for p in factorint(n):
            for pr in prs:
                X[pr] ^= vecs[pr][p]
        bad += P.alt_rank(X, r) != s
    return bad


def case_counts(tab, r, k):
    """over the entries (i, j) and the six ordered bases of the plane, the least number of primes of T at which both
    classes of the basis are nonzero (case B2); tab[cm][1][1 + t] = 1 where the class is zero at q_t"""
    out = []
    for i, j in itertools.combinations(range(r), 2):
        mi, mj = 1 << i, 1 << j
        plane = (mi, mj, mi ^ mj)
        best = min(sum(1 for t in range(k) if not tab[e][1][1 + t] and not tab[x][1][1 + t])
                   for e in plane for x in plane if e != x)
        out.append(best)
    return out


def pipeline(en, pool, T, g, nmax, rng, cache_ns):
    """data, alpha, fit, val and case for one set T, with all controls; returns the summary dictionary"""
    t0 = time.time()
    pari, d, k = en.pari, en.d, len(T)
    r, G = g["r"], g["G"]
    nco = 2 + k
    xs = [en.element(m, T) for m in G]
    tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
    engm = {cm: eng_mask(G, cm) for cm in class_masks(r)}
    assert all(tab[m][2][t] == 1 for m in tab for t in range(k) if not tab[m][1][1 + t]), "ℓ_q not ramified"
    assert all(coords(en, T, tab[cm][0]) == engm[cm] for cm in tab)
    ns = cache_ns(nmax)
    f = {n: fund(prod(T) * n) for n in ns}
    got, fb = ranks(pool, set(f.values()))
    data, bad_rank, hist = {}, 0, Counter()
    for n in ns:
        r0, r1, s = got[f[n]]
        bad_rank += r1 + s != r
        data[n] = s
        hist[s] += 1
    assert bad_rank == 0
    ctl_rank = sum(got[f[n]][1] + got[f[n]][2] != r + 2 for n in ns)
    assert ctl_rank == len(ns)
    primes = sorted({p for n in data for p in factorint(n)})
    label = lambda n: label_of(n, T)  # noqa: E731
    coord = coord_of
    cls = {}
    for n in data:
        cls.setdefault(label(n), {})[n] = data[n]
    nclass = 4 * 2 ** k
    assert len(cls) == nclass, (len(cls), nclass)
    small = min(len(v) for v in cls.values())
    ent, raw, cons, hilb = {}, {}, {}, {}
    fcache, chosen, second = {}, Counter(), None
    for pr in itertools.combinations(range(r), 2):
        i, j = pr
        got_o = None
        for e, x in K.options(tab, 1 << i, 1 << j):
            fld = field(en, T, tab, e, fcache)
            sol = norm_solutions(en, T, fld, engm[x])
            if sol is not None:
                got_o = (e, x, fld, sol)
                break
        assert got_o is not None, ("no alpha", T, pr)
        e, x, fld, (part, kern) = got_o
        al = alpha_of(pari, fld, part)
        ok, even = valid_alpha(en, T, fld, al, tab[x][0])
        assert ok and even
        raw[pr] = symbol_vec(pari, fld["F"], al, primes)
        cons[pr] = K.constants(pari, en.L, tab, fld["F"], fld["theta"], al, e, x, tuple(T))
        hilb[pr] = K.hilbert_two(pari, d, fld["F"], al) if tab[e][1][0] else None
        chosen["ξ trivial at 2" if tab[e][1][0] else "ξ not trivial at 2"] += 1
        ent[pr] = (e, x, fld, al, part, kern)
        if second is None and kern:
            second = pr
    prs = sorted(ent)
    ctl_alpha_val = 0
    for pr in prs[:1]:
        e, x, fld, al, part, kern = ent[pr]
        p0 = next(p for p in primes if p not in fld["S"])
        prp = next(pp for pp in pari.idealprimedec(fld["F"], p0) if int(pp[3]) == 3)
        gen = pari.lift(pari.nfbasistoalg(fld["F"], pari.bnfisprincipal(fld["F"], prp, 1)[1]))
        al2 = pari.lift(pari.Mod(al * gen, fld["F"].nf_get_pol()))
        ok2, even2 = valid_alpha(en, T, fld, al2, tab[x][0])
        ctl_alpha_val += int(not even2)
        assert ctl_alpha_val == 1
    classes, Mc, multi = P.fit_law(pari, data, label, coord, ent, r, raw)
    assert multi == 0, (T, "classes without a unique M_c", multi)
    by, lin, nok, nsep, prs = affine_parts(Mc, coord, r, nco)
    assert nok == nsep == len(prs), (T, nok, nsep, len(prs))
    c1 = coords_of(1, T)
    vecs2 = corrected(raw, lin, prs, primes, T, nco, c1)
    M = dict(Mc[label(1)])
    law_fail = P.check_law(data, vecs2, M, r)
    assert law_fail == 0
    ctl = {}
    ctl["M flipped"] = P.check_law(data, vecs2, {pr: v ^ 1 for pr, v in M.items()}, r)
    ctl["N_p dropped"] = sum(P.alt_rank(M, r) != s for s in data.values())
    flipped = dict(data)
    big = max(cls, key=lambda c: len(cls[c]))
    nb = next(iter(cls[big]))
    flipped[nb] = 2 - flipped[nb] if r == 2 else (4 if flipped[nb] != 4 else 0)
    _, _, mflip = P.fit_law(pari, flipped, label, coord, ent, r, raw)
    ctl["data bit flipped: classes without M_c"] = mflip
    h0 = {x: by[x] and Mc[by[x]][prs[0]] for x in by}
    h1 = dict(h0)
    h1[(1,) * nco] ^= 1
    ctl["class value flipped: not separable"] = int(not K.is_sum(h1, ((0, 1),) + tuple((q,) for q in range(2, nco))))
    h2 = {x: v ^ int(x[:2] == (0, 0)) for x, v in h0.items()}
    ctl["f(1) flipped: not affine"] = int(K.is_sum(h2, ((0, 1),) + tuple((q,) for q in range(2, nco))) and
                                         not is_affine_n(h2, nco))
    assert all(v > 0 for v in ctl.values()), ctl
    second_ok = None
    if second is not None:
        e, x, fld, al, part, kern = ent[second]
        bits = part ^ kern[0]
        al2 = alpha_of(pari, fld, bits)
        ok2, even2 = valid_alpha(en, T, fld, al2, tab[x][0])
        assert ok2 and even2
        raw2 = dict(raw)
        raw2[second] = symbol_vec(pari, fld["F"], al2, primes)
        _, Mc2, multi2 = P.fit_law(pari, data, label, coord, ent, r, raw2)
        by2, lin2, nok2, nsep2, _ = affine_parts(Mc2, coord, r, nco)
        diff = {p: raw2[second][p] ^ raw[second][p] for p in primes}
        rows = [sum(((coords_of(p, T)[kk] ^ c1[kk]) << kk) for kk in range(nco)) for p in primes]
        sol = J.f2_solve(rows, [diff[p] for p in primes], nco)
        second_ok = multi2 == 0 and nok2 == len(prs) and sol is not None
        assert second_ok
    aq = {pr: tuple(c["par"] ^ c["tau"] for c in cons[pr]) for pr in prs}
    fit_q = {pr: tuple(lin[pr][1][2:]) for pr in prs}
    pred = predict_from({x: Mc[by[x]] for x in by}, aq, prs, nco, None)
    base3 = {(0,) * nco, tuple(int(i == 0) for i in range(nco)), tuple(int(i == 1) for i in range(nco))}
    clsx = {x: cls[by[x]] for x in by}
    other_law = sum(rank_fail(clsx[x], prs, raw, pred[x], r) for x in by if x not in base3)
    nother = sum(len(clsx[x]) for x in by if x not in base3)
    notau = sum(c["par"] != fq for pr in prs for c, fq in zip(cons[pr], fit_q[pr]))
    par2 = sum(c["par2"] != fq for pr in prs for c, fq in zip(cons[pr], fit_q[pr]))
    bb = {x: dict(Mc[by[x]]) for x in by}
    bb[tuple(int(i == 0) for i in range(nco))][prs[0]] ^= 1
    pm = predict_from(bb, aq, prs, nco, None)
    mut_base = sum(rank_fail(clsx[x], prs, raw, pm[x], r) for x in by if x not in base3)
    hil_n = sum(1 for pr in prs if hilb[pr] is not None)
    hil_ok = sum(1 for pr in prs if hilb[pr] is not None and hilb[pr] == lin[pr][1][1])
    cases = Counter((c["case"], "inert" if c["inert"] else "split") for pr in prs for c in cons[pr])
    assert aq == fit_q and all(pred[x] == Mc[by[x]] for x in by) and other_law == 0 and hil_ok == hil_n
    assert mut_base > 0
    b2 = case_counts(tab, r, k)
    return dict(T=T, r=r, v=g["v"], w=g["w"], twists=len(data), hist=dict(hist), fb=fb, small=small, nsep=nsep,
                nent=len(prs), ctl=ctl, ctl_alpha=ctl_alpha_val, second=second_ok, nother=nother, other_law=other_law,
                notau=notau, par2=par2, mut_base=mut_base > 0, hil=(hil_ok, hil_n), cases=cases, b2=b2,
                chosen=chosen, maxm=max(f.values()), sec=time.time() - t0, data=data, M=M)


def bsd_init(d):
    ainit(d)
    _st["pari"].allocatemem(11 * 10 ** 8)


def bsd_job(m):
    pari, E, d = _st["pari"], _st["E"], _st["d"]
    Em = pari.ellminimalmodel(pari.ellinit(pari.elltwist(E, -m)))
    rk = pari.ellrank(Em)
    L = pari.ellL1(Em, 0)
    bsd = pari.ellbsd(Em)
    ratio = pari.sqrt(d * m) * L / E.omega()[0]
    sha = L / bsd
    qi = int(pari.round(sha))
    return dict(m=m, r1=int(rk[1]), s=int(rk[2]), L=float(L), qi=qi,
                isint=abs(float(sha - qi)) < 1e-8 * max(1.0, abs(float(sha))),
                v2=(int(pari.valuation(qi, 2)) if qi else 99), ratio=float(ratio),
                tors=int(pari.elltors(Em)[0]))


def run_bsd(d, rows, workers):
    """rows: (m, k, r, s) at the twists to check; the counts by (r, s = r or not) and the controls"""
    ms = sorted({m for m, *_ in rows})
    with get_context("spawn").Pool(workers, initializer=bsd_init, initargs=(d,)) as pool:
        res = {x["m"]: x for x in pool.imap_unordered(bsd_job, ms, chunksize=1)}
    tab = Counter()
    for m, k, r, s in rows:
        x = res[m]
        assert x["s"] == s and x["tors"] == 1
        assert abs(x["ratio"] - 2 ** (k + 1) * x["qi"]) < 1e-6 * max(1.0, x["ratio"]) or x["L"] < 1e-20
        if s == r:
            assert x["r1"] == 0 and x["L"] > 1e-20 and x["isint"] and x["v2"] == r
            tab[("s = r", r, "v₂(√(dm) L/Ω) = k + 1 + r")] += 1
            tab[("s = r", r, "control v₂ = k + 1 fails")] += int(x["v2"] + k + 1 != k + 1)
        elif x["L"] > 1e-20:
            assert x["isint"] and x["v2"] >= 2 * r - s, (m, x, r, s)
            tab[("s < r, L ≠ 0", r, "v₂ ≥ k + 1 + 2r − s")] += 1
            tab[("s < r, L ≠ 0", r, "control v₂ = k + 1 + r fails")] += int(x["v2"] != r)
            tab[("s < r, L ≠ 0", r, "equality v₂ = k + 1 + 2r − s")] += int(x["v2"] == 2 * r - s)
        else:
            tab[("s < r, L = 0", r, "")] += 1
    return tab


def pick_sets(en, k, Q, r4):
    """all sets of k primes ≤ Q (all primes of the pool at most Q) with r ≥ 2, and the r4 least with r = 4 from the
    whole pool"""
    s = sgn(k)
    small = [q for q in en.pool if q <= Q]
    sets = [T for T in itertools.combinations(small, k) if len(en.sel(T, s)) >= 2]
    extra = []
    if r4:
        allr4 = [T for T in itertools.combinations(en.pool, k) if len(en.sel(T, s)) == 4 and T not in sets]
        extra = sorted(allr4, key=prod)[:r4]
    return sets, extra


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--k", type=int, default=3)
    ap.add_argument("--Q", type=int, default=60)
    ap.add_argument("--Qpool", type=int, default=400)
    ap.add_argument("--r4", type=int, default=0, help="the number of sets with r = 4 from the pool, least product")
    ap.add_argument("--nmax", type=int, default=8000)
    ap.add_argument("--nmax4", type=int, default=16000)
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--sample", type=int, default=0, help="a random sample of this many sets of r = 2 instead of all")
    ap.add_argument("--limit", type=int, default=0, help="the first sets only, for a quick run")
    ap.add_argument("--skip", type=int, default=0, help="skip the first sets of r = 2, to split a run")
    ap.add_argument("--bsd", action="store_true")
    ap.add_argument("--tame", action="store_true", help="only the local computation of case B2 of Proposition C")
    a = ap.parse_args()
    t0 = time.time()
    if a.tame:
        ok, bad = K.tame_check()
        print(f"tame model of Proposition C at one prime q: Γ of order {K.TN * K.TF}, a_q = b₁(t) + τ in cases A, B1, "
              f"B2 at q mod 8 = 1, 3, 5, 7 and both unit classes of ξ at the prime of degree 1: {ok}; mutants "
              f"changing the result or the cocycle condition, of 24 runs each: {dict(bad)}; {time.time() - t0:.0f} s",
              flush=True)
        assert ok and all(v > 0 for v in bad.values())
        return
    rng = random.Random(1)
    for d in a.d:
        en = engine(d, a.Qpool)
        pari = en.pari
        pari.setrand(1)
        triv0, split0 = sha_check(en, ())
        assert not triv0 and not split0
        print(f"d = {d}: Ш¹_{{S₀}}(V) = Ш¹_{{S₀}}(Z/2) = 0 for S₀ = {{2, d}} (no class of the {len(h1_masks(en, ()))} "
              f"nonzero ones of H¹(G_{{S₀}}, V) is trivial at 2, d, ∞; no u ≠ 1 of ⟨−1, 2, d⟩ is split there)",
              flush=True)
        sets, extra = pick_sets(en, a.k, a.Q, a.r4)
        if a.sample and len(sets) > a.sample:
            sets = sorted(rng.sample(sets, a.sample))
        sets = sets[a.skip:]
        if a.limit:
            sets, extra = sets[:a.limit], extra[:a.limit]
        E = en.E
        ns_cache = {}

        def cache_ns(nmax, E=E, d=d, pari=pari):
            if nmax not in ns_cache:
                ns_cache[nmax] = P.family_ns(pari, E, d, nmax)
            return ns_cache[nmax]

        print(f"d = {d}, k = {a.k}: sets of inert q ≤ {a.Q} with r ≥ 2: {len(sets)}, with r = 4 from q ≤ {a.Qpool}: "
              f"{len(extra)}", flush=True)
        tot, bsd_rows = Counter(), []
        results = []
        with get_context("spawn").Pool(a.workers, initializer=ainit, initargs=(d,)) as pool:
            for T in sets + extra:
                g = group_step(en, T)
                hyp = hypotheses(en, T, g["G"])
                muts = {m: hypotheses(en, T, g["G"], m) for m in ("root in Q_2", "three real places", "d = 7",
                                                                  "q split in K", "odd valuation", "n* = d n")}
                assert not hyp and all(muts.values()), (T, hyp, muts)
                res = pipeline(en, pool, T, g, a.nmax4 if g["r"] == 4 else a.nmax, rng, cache_ns)
                res["muts"] = muts
                results.append(res)
                tot["sets"] += 1
                tot[("r", res["r"])] += 1
                tot[("v", res["r"], res["v"], res["w"])] += 1
                tot["twists"] += res["twists"]
                tot["fb"] += res["fb"]
                print(f"  d = {d}, T = {T}: r = {res['r']}, v = {res['v']}, w = {res['w']}, H1-H4 hold, all 5 mutants "
                      f"fail; H5 holds (control without T, ∞ finds {g['ctl']}); {res['twists']} twists n ≤ "
                      f"{a.nmax4 if g['r'] == 4 else a.nmax}, m ≤ {res['maxm']}, ≥ {res['small']} per class; s hist "
                      f"{res['hist']}, ellrank(F) fallbacks {res['fb']}; one M_c per class, separable and affine "
                      f"{res['nsep']} of {res['nent']}; law failures 0; controls fail {dict(res['ctl'])}; a second "
                      f"solution of the norm equation {res['second']}; α·prime fails {res['ctl_alpha']}; val: "
                      f"a_q = parity + τ at all, cases {dict(res['cases'])}, bases {dict(res['chosen'])}, three base "
                      f"matrices predict all, law at {res['nother']} twists of the others failures {res['other_law']}; "
                      f"mutants: no τ at {res['notau']}, degree-2 parity at {res['par2']}, flipped base "
                      f"{res['mut_base']}; b₂ = Hilbert at {res['hil'][0]} of {res['hil'][1]}; least #B2 over bases "
                      f"{res['b2']}; {res['sec']:.0f} s", flush=True)
                for key in ("notau", "par2"):
                    tot[key] += res[key]
                for c, v in res["cases"].items():
                    tot[("case",) + c] += v
                tot["hil"] += res["hil"][0]
                tot["hil_n"] += res["hil"][1]
                tot["law"] += res["twists"]
                tot["other"] += res["nother"]
                if res["r"] == 2:
                    forced = res["b2"][0]
                    assert a.k != 3 or forced == int(res["v"] == 1 and res["w"] == 3), (T, res["v"], res["w"], forced)
                    tot[("forced", forced)] += 1
                    tot["wrong_rule"] += int(res["v"] == 1 and (res["w"] or 0) >= 2) != forced
                if a.bsd:
                    bound = 28 * 10 ** 5 // d
                    for n, s in res["data"].items():
                        m = fund(prod(T) * n)
                        if m <= bound:
                            bsd_rows.append((m, a.k, res["r"], s))
        cases = {k[1:]: v for k, v in tot.items() if k[0] == "case"}
        print(f"d = {d}: {tot['sets']} sets, r = 2: {tot[('r', 2)]}, r = 4: {tot[('r', 4)]}; {tot['twists']} twists, "
              f"law failures 0; ellrank(F) fallbacks {tot['fb']}; constants a_q: no τ fails at {tot['notau']}, "
              f"degree-2 parity fails at {tot['par2']}; cases {cases}; B2 forced at {tot[('forced', 1)]} of "
              f"{tot[('forced', 0)] + tot[('forced', 1)]} sets of r = 2, the rule w ≥ 2 mismatches at "
              f"{tot['wrong_rule']}; b₂ = Hilbert at {tot['hil']} of {tot['hil_n']}; {time.time() - t0:.0f} s",
              flush=True)
        by = Counter((x["r"], x["v"], x["w"]) for x in results)
        print(f"d = {d}: by (r, v, w): {dict(sorted(by.items(), key=str))}", flush=True)
        if a.bsd and bsd_rows:
            tab = run_bsd(d, bsd_rows, min(a.workers, 3))
            print(f"d = {d}: bsd at {len(bsd_rows)} twists m ≤ {28 * 10 ** 5 // d}: "
                  f"{dict(sorted(tab.items(), key=str))}", flush=True)
    print(f"total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
