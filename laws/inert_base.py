"""The base matrix of the laws (256), (259), (262) from local data: the constant A and the coefficient b_1.

Notation of inert_262.py, inert_local2.py and proofs/inert-base.md. For a set T of k inert primes and an entry (i, j)
with a basis (ξ, ξ') of its plane and α ∈ F_ξ(S, 2), N_{F/L}(α) ≡ ξ', F = L(√ξ), the claims, with 𝔓 the primes of F
over 2, z_D ∈ F ⊗ L_w with N(z_D) = D exactly in L_w, ℓ_2(D) = [(α, z_D)_{F_w} = −1]:

  b_1   the coefficient of x_1 = [n ≡ 3 mod 4]:  b_1 = ℓ_2(−1), in the three types A, B1, B2 of inert-local2.md.
  A     for ξ = ξ_E, the class of the rational point P_E of E, trivial at every q ∈ T, and every D of the family,
        M_c(i, j) = t(D) + Σ_{p | n} N_p = ℓ_2(D) + [α < 0] + Σ_q Φ_q(D),
        Φ_q(D) = [(D, α)_{𝔔_1} + (D, α)_{𝔔_2} = −1] + [ξ'_q ≠ 0][H_q ∉ 2E(F_q)],
        𝔔_1, 𝔔_2 the primes of F over the primes of L of degrees 1, 2 over q at which √ξ_E reduces to rX · s_i(H_q), H_q
        a point of E(F_q) with 2H_q = P_E, s_i = ((X_H − t_i)² − f'(t_i)) / (2 Y_H), t_i a root of the cubic of L.

The steps, each with controls (mutants that must fail), one printed line per d or per set:

  sweep256  k = 1: every inert q ≤ QMAX with P_E ∈ 2E(F_q), five d. κ(q) = [s(q*) = 2] from ellrank at m = q*; the sum
            S of the four local symbols is the same at all 64 solutions α; κ = S + [H_q ∉ 2E(F_q)] for both halves H_q
            at every q. Also, for each u ∈ ⟨−1, 2, q*⟩, the terms change by the Hilbert symbols (u, D)_v.
            Controls: each term dropped, D = −1 in place of D = −q*, 2α in the 2-adic term only, one prime of the
            pair 𝔔 exchanged, the term of the other half.
  classes   k = 1, 2, 3: M_c(i, j) of every class c from ellrank at the first twists of c, against the formula at a
            twist of c, and s(D) = rank(M_c + Σ N_p) predicted from α alone at every twist. Also at further α and at
            −α. Controls: as above. At k = 2 (the pairs of (259) with ξ_E ∈ G_T, d = 43, 163) D is a nonsquare unit at d
            and the term Φ_d(D) = [(D, α)_{𝔓_1} (D, α)_{𝔓_2} = −1] + λ_d(ξ') [H ∉ 2E(Q_d)] is added, H ∈ E(Q_d) a half
            of P_E, 𝔓_1, 𝔓_2 the primes of F over d (e = 1, 2) aligned with H; controls: each part dropped, one prime
            exchanged.
  b1        every entry used by inert_local2.py, k = 1, 2, 3: b_1 from ellrank at the classes x = 0, e_1 against
            ℓ_2(−1). Controls: ℓ_2(−d), ℓ_2(−1) + 1 in type B2, the symbol of 2α.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part sweep256 [--Q 1000]
       [--d 11 ...] [--workers 3] | --part classes --k 1|2|3 [--Q 200] | --part b1 --k 1|2|3 [--Q 200] [--stretch]
"""

import argparse
import itertools
import random
import time
from collections import Counter
from multiprocessing import get_context

import cypari2
from sympy import factorint

import inert_259 as P
import inert_259_kappa as K
import inert_256_q as Q56
import inert_262 as Q
import inert_local2 as LL
from inert_255_proof import loc_sq
from inert_256_fit import same_class
from inert_257 import kummer_class

DS = Q.DS


def find_zd(en, fld, xi, dval, seed, prec=10, tries=4000):
    """z ∈ F = L(√ξ) with N_{F/L}(z) = dval · (1 + O(w^prec)) in L_w, by the digits of a uniformizer of L_w"""
    pari, L, Lpol = en.pari, en.L, en.Lpol
    w = pari.idealprimedec(L, 2)[0]
    pi = pari.Mod(en.prime_gen(w), Lpol)
    rng = random.Random(seed)
    theta = pari.Mod(pari("t"), Lpol)
    pis = [pari.Mod(1, Lpol)]
    for _ in range(prec + 14):
        pis.append(pis[-1] * pi)

    def val(x):
        return int(pari.nfeltval(L, pari.lift(x), w)) if x != 0 else 10 ** 6

    for _ in range(tries):
        b = pari.Mod(sum(rng.randint(-6, 6) * theta ** i for i in range(3)), Lpol)
        t = pari.Mod(sum(rng.randint(-6, 6) * theta ** i for i in range(3)), Lpol)
        if t == 0:
            continue
        c = pari.Mod(xi, Lpol) * b * b + dval * t * t
        if c == 0 or val(c) % 2 or val(c) > 6 or not int(pari.nfislocalpower(L, w, pari.lift(c), 2)):
            continue
        v0 = val(c) // 2
        cand = [pari.Mod(0, Lpol)]
        for j in range(v0, v0 + prec + 6):
            nxt = []
            for a in cand:
                for eps in (0, 1):
                    a2 = a + eps * pis[j]
                    if val(a2 * a2 - c) >= min(2 * j, j + 3 + v0):
                        nxt.append(a2)
            cand = nxt[:64]
            if not cand:
                break
        for a in cand:
            if val(a * a - c) >= prec + 2 * v0 + 2 * val(t):
                ti = pari.lift(1 / t)
                return pari.rnfeltreltoabs(fld["R"], pari(
                    f"Mod((({pari.lift(a)}) + ({pari.lift(b)})*x) * ({ti}), x^2 - ({xi}))"))
    raise RuntimeError("no z with the norm required")


def ell2(en, fld, xi, triv2, al, dval, zcache):
    """ℓ_2(D) = [(α, z_D)_{F_w} = −1]: at the two primes of F over 2 where ξ is trivial at 2 (type A, z_D = (D, 1)),
    at the one prime where it is not (types B1, B2)"""
    pari, F = en.pari, fld["F"]
    prs = pari.idealprimedec(F, 2)
    if triv2:
        out = {int(pari.nfhilbert(F, dval, al, pr) == -1) for pr in prs}
        assert len(out) == 1, "the two primes over 2 disagree"
        return out.pop()
    assert len(prs) == 1
    if dval not in zcache:
        zcache[dval] = find_zd(en, fld, xi, dval, seed=abs(dval) % 97 + 1)
    return int(pari.nfhilbert(F, al, zcache[dval], prs[0]) == -1)


def ell_inf(pari, F, al):
    sg = {int(s) < 0 for s in pari.nfeltsign(F, al)}
    assert len(sg) == 1, "the real places of F disagree"
    return int(sg.pop())


def short_model(en):
    E = en.E
    return -27 * int(E[9]), -54 * int(E[10])


def halves(en, PE, q, kmul):
    """the points H ∈ E(F_q) with 2H = kmul · P_E in the model Y² = X³ + A4 X + A6, with the flag H ∈ 2E(F_q)"""
    pari, E = en.pari, en.E
    A4, A6 = short_model(en)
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
    out = []
    for xx in range(q):
        for yy in pari.ellordinate(Eq, xx):
            R = pari([pari.Mod(xx, q), yy])
            if pari.ellmul(Eq, R, 2) == Pq:
                R2 = pari.ellmul(Eq, R, n // 2 ** a)
                in2 = len(pari.ellmul(Eq, R2, 2 ** (a - 1))) == 1
                out.append(dict(X=xx, Y=int(pari.lift(yy)), in2E=int(in2)))
    return dict(A4=A4, rx=rx, halves=out, X=X, den=den)


def eps_at(en, fld, xi, prime, h, hv, wl):
    """ε = ±1 with √ξ_E ≡ ε · rX · s(H) at the prime of F, s = ((X_H − t)² − f'(t)) / (2 Y_H), residues"""
    pari, F, R = en.pari, fld["F"], fld["R"]
    mp = pari.nfmodprinit(F, prime)
    t_abs = pari.lift(pari.rnfeltreltoabs(R, pari(f"Mod(t, x^2 - ({xi}))")))
    r_abs = pari.lift(pari.rnfeltreltoabs(R, pari(f"Mod(x, x^2 - ({xi}))")))
    Fpol = F.nf_get_pol()
    w_abs = pari.lift(pari.rnfeltreltoabs(R, pari.Mod(wl, pari(f"x^2 - ({xi})"))))
    r_abs = pari.lift(pari.Mod(r_abs, Fpol) / pari.Mod(w_abs, Fpol))
    tb = pari.nfmodpr(F, t_abs, mp)
    rb = pari.nfmodpr(F, r_abs, mp)
    sb = ((h["X"] - tb) ** 2 - (3 * tb ** 2 + hv["A4"])) / (2 * h["Y"])
    ratio = rb / (hv["rx"] * sb)
    if ratio == 1:
        return 1
    assert ratio == -1
    return -1


def align_data(en, fld, tab, e, xiE, PE, q):
    """for each rational half H of P_E (a multiple of P_E when P_E reduces to a 2-torsion point) the indices of the
    aligned primes of degrees 1, 2 over q and the flag H ∈ 2E(F_q); None where the residues do not decide"""
    pari, F = en.pari, fld["F"]
    prs = pari.idealprimedec(F, q)
    d1 = [p for p in prs if int(p[3]) == 1]
    d2 = [p for p in prs if int(p[3]) == 2]
    xi = tab[e][0]
    for kmul in (1, 3, 5, 7, 9):
        hv = halves(en, PE, q, kmul)
        xip = pari.lift(pari.Mod(hv["den"] * (hv["X"] - pari("t")), en.Lpol))
        wsq = pari.lift(pari.Mod(xi, en.Lpol) / pari.Mod(xip, en.Lpol))
        wl = pari.lift(pari.nfroots(en.Lnf, pari("x") ** 2 - wsq)[0])
        try:
            out = []
            for h in hv["halves"]:
                e1 = [eps_at(en, fld, xi, p, h, hv, wl) for p in d1]
                e2 = [eps_at(en, fld, xi, p, h, hv, wl) for p in d2]
                out.append(dict(in2E=h["in2E"], i1=e1.index(1), i2=e2.index(1), kmul=kmul))
            return d1, d2, out
        except cypari2.PariError:
            continue
    hv = halves(en, PE, q, 1)
    return d1, d2, [dict(in2E=h["in2E"], i1=None, i2=None, kmul=1) for h in hv["halves"]]


MUTANTS_Q = ("no ∞ term", "no 2-adic term", "no term at q", "no [H ∉ 2E] term", "D = −1 in place of D = −q",
             "2α in the 2-adic term only", "one prime of the pair exchanged", "the term of the other half")


def sym_pair(pari, F, al, dval, d1, d2, i1, i2):
    """[(D, α)_{𝔔_1} + (D, α)_{𝔔_2} = −1] at the chosen primes of degrees 1 and 2 over q"""
    return int(pari.nfhilbert(F, dval, al, d1[i1]) == -1) ^ int(pari.nfhilbert(F, dval, al, d2[i2]) == -1)


def mul_alpha(pari, F, al, u):
    return pari.lift(pari.Mod(al * u, F.nf_get_pol()))


def rank1_check(en, pool, d, qmax, xiE, PE, workers):
    """the inert q ≤ qmax of the pool with P_E ∈ 2E(F_q): by the Engine and by the criterion of inert_256_q.py"""
    pari = en.pari
    by_engine = [q for q in en.pool if q <= qmax and len(en.sel((q,), 1)) >= 2]
    by_point = [q for q in en.pool if q <= qmax and Q56.rank2(pari, {"P": PE}, d, q)]
    assert by_engine == by_point, (d, by_engine, by_point)
    return by_engine


def check_q(en, d, q, xiE, PE, kappa, ctl):
    """one pair (d, q): the sum of the local symbols is the same at the 64 solutions α, κ = S + [H ∉ 2E(F_q)] for every
    half H, the terms move by (u, D)_v under α ↦ αu, and the mutants"""
    pari = en.pari
    T = (q,)
    g = LL.group_info(en, T)
    assert g["r"] == 2
    G = g["G"]
    xs = [en.element(m, T) for m in G]
    tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + T)
    engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(2)}
    e = [cm for cm in tab if same_class(pari, en.Lnf, tab[cm][0], xiE)]
    assert len(e) == 1
    e = e[0]
    fld = LL.det_field(en, T, tab, e, {})
    F, xi = fld["F"], tab[e][0]
    triv2 = bool(tab[e][1][0])
    sol = None
    for x in (cm for cm in tab if cm != e):
        sol = Q.norm_solutions(en, T, fld, engm[x])
        if sol is not None:
            break
    assert sol is not None
    part, kern = sol
    d1, d2, al_info = align_data(en, fld, tab, e, xiE, PE, q)
    dval = -q
    zc = {}
    sums = {}
    first = None
    for c in range(1 << len(kern)):
        bits = part
        for i, kv in enumerate(kern):
            if c >> i & 1:
                bits ^= kv
        al = Q.alpha_of(pari, fld, bits)
        ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
        assert ok and even
        l2 = ell2(en, fld, xi, triv2, al, dval, zc)
        li = ell_inf(pari, F, al)
        for i1, i2 in itertools.product(range(2), repeat=2):
            sums.setdefault((i1, i2), set()).add(l2 ^ li ^ sym_pair(pari, F, al, dval, d1, d2, i1, i2))
        if first is None:
            first = al
        if d in (43, 163):
            ad = ell2(en, fld, xi, triv2, al, -d, zc) ^ li ^ sym_pair(pari, F, al, -d, d1, d2, 0, 0)
            prd = pari.idealprimedec(F, d)
            sb = {int(pari.nfhilbert(F, -d, al, pr) == -1) for pr in prd if int(pr[2]) == 1}
            sa = {int(pari.nfhilbert(F, -d, al, pr) == -1) for pr in prd if int(pr[2]) == 2}
            assert len(sb) == 1 and sb == {ad}, (d, q, sb, ad)
            ctl["a_d = (−d, α) at the primes of degree 1 over d (d = 43, 163)"] += 1
            ctl["control: the primes with e = 2 over d"] += sa != {ad}
    assert all(len(v) == 1 for v in sums.values()), (d, q, sums)
    S = {k: next(iter(v)) for k, v in sums.items()}
    if q % 4 == 3:
        assert S[(0, 0)] == S[(0, 1)] == S[(1, 0)] == S[(1, 1)], (d, q, S)
    else:
        assert S[(0, 0)] != S[(0, 1)] and S[(0, 0)] == S[(1, 1)], (d, q, S)
    al = first
    l2 = ell2(en, fld, xi, triv2, al, dval, zc)
    li = ell_inf(pari, F, al)
    rows = []
    for h in al_info:
        i1, i2 = (h["i1"], h["i2"]) if h["i1"] is not None else (0, 0)
        rows.append((h, i1, i2))
    lam = int(not tab[x][1][1])
    n_ok = 0
    for h, i1, i2 in rows:
        sp = sym_pair(pari, F, al, dval, d1, d2, i1, i2)
        tq = lam * (1 - h["in2E"])
        pred = l2 ^ li ^ sp ^ tq
        assert pred == kappa, (d, q, h, pred, kappa)
        n_ok += 1
        other = [hh for hh in al_info if hh is not h]
        ctl["no ∞ term"] += (pred ^ li) != kappa
        ctl["no 2-adic term"] += (pred ^ l2) != kappa
        ctl["no term at q"] += (pred ^ sp) != kappa
        ctl["no [H ∉ 2E] term"] += (pred ^ tq) != kappa
        m1 = ell2(en, fld, xi, triv2, al, -1, zc) ^ li ^ sym_pair(pari, F, al, -1, d1, d2, i1, i2) ^ tq
        ctl["D = −1 in place of D = −q"] += m1 != kappa
        al2 = mul_alpha(pari, F, al, 2)
        ctl["2α in the 2-adic term only"] += (pred ^ l2 ^ ell2(en, fld, xi, triv2, al2, dval, zc)) != kappa
        if h["i1"] is not None:
            sp2 = sym_pair(pari, F, al, dval, d1, d2, i1, 1 - i2)
            ctl["one prime of the pair exchanged"] += (pred ^ sp ^ sp2) != kappa
        if other:
            ctl["the term of the other half"] += (pred ^ tq ^ lam * (1 - other[0]["in2E"])) != kappa
        ctl["pairs"] += 1
    for u in (-1, 2, q if q % 4 == 1 else -q):
        alu = mul_alpha(pari, F, al, u)
        h, i1, i2 = rows[0]
        d2c = ell2(en, fld, xi, triv2, alu, dval, zc) ^ l2
        dinf = ell_inf(pari, F, alu) ^ li
        dq = sym_pair(pari, F, alu, dval, d1, d2, i1, i2) ^ sym_pair(pari, F, al, dval, d1, d2, i1, i2)
        assert d2c == int(pari.hilbert(u, dval, 2) == -1) and dinf == int(u < 0), (d, q, u)
        assert dq == int(pari.hilbert(u, dval, q) == -1), (d, q, u)
        ctl["u-changes"] += 1
        ad = (ell2(en, fld, xi, triv2, alu, -d, zc) ^ ell2(en, fld, xi, triv2, al, -d, zc) ^ dinf
              ^ sym_pair(pari, F, alu, -d, d1, d2, i1, i2) ^ sym_pair(pari, F, al, -d, d1, d2, i1, i2))
        assert ad == int(int(pari.kronecker(u, d)) == -1), (d, q, u)
        ctl["a_v: sum of the changes = [(u/d) = −1]"] += 1
    a_q = sym_pair(pari, F, al, -d, d1, d2, rows[0][1], rows[0][2])
    assert a_q == int(pari.nfeltval(F, al, d1[0])) % 2, (d, q)
    if triv2:
        assert ell2(en, fld, xi, triv2, al, -d, zc) == int(pari.nfeltval(F, al, pari.idealprimedec(F, 2)[0])) % 2
    ctl["a_q = parity of v_𝔔(α), a_2 = parity of v_𝔓(α) (type A)"] += 1
    return dict(q=q, kappa=kappa, S=S, triv2=triv2, halves=al_info, lam=lam)


def init_pool(d):
    Q.ainit(d)


def sweep256(a):
    t0 = time.time()
    tot = Counter()
    for d in a.d:
        en = Q.engine(d, a.Q)
        pari = en.pari
        pari.setrand(1)
        xiE, PE = kummer_class(pari, d, en.Lpol)
        with get_context("spawn").Pool(a.workers, initializer=Q.ainit, initargs=(d,)) as pool:
            qs = rank1_check(en, pool, d, a.Q, xiE, PE, a.workers)
            ms = {Q.fund(q) for q in qs}
            got, fb = Q.ranks(pool, ms)
        ctl = Counter()
        recs = []
        for q in qs:
            kappa = int(got[Q.fund(q)][2] == 2)
            assert got[Q.fund(q)][1] + got[Q.fund(q)][2] == 2
            recs.append(check_q(en, d, q, xiE, PE, kappa, ctl))
        nk = Counter(r["kappa"] for r in recs)
        deg = sum(1 for r in recs if any(h["i1"] is None for h in r["halves"]))
        t2 = Counter("A" if r["triv2"] else "B" for r in recs)
        print(f"d = {d}: {len(qs)} inert q ≤ {a.Q} with P_E ∈ 2E(F_q) (the Engine and the point agree); κ = 1 at "
              f"{nk[1]}, 0 at {nk[0]}; ξ_E at 2: {dict(t2)}; ellrank(F) fallbacks {fb}; κ = S + [H ∉ 2E(F_q)] for both "
              f"halves at {ctl['pairs']} of {2 * len(qs)} (q, H), S the same at all 64 α at every q, failures 0; "
              f"{deg} q with P_E ≡ 2-torsion mod q (alignment not needed, q ≡ 3 mod 4); α ↦ αu, u ∈ ⟨−1, 2, q*⟩: each "
              f"term moves by (u, D)_v and Σ_v a_v moves by [(u/d) = −1] at {ctl['u-changes']}; "
              + (f"a_d = a_2 + Σ a_q + a_∞ = (−d, α) at the primes of degree 1 over d at "
                 f"{ctl['a_d = (−d, α) at the primes of degree 1 over d (d = 43, 163)']} of {64 * len(qs)} (q, α) "
                 f"(the primes with e = 2: {ctl['control: the primes with e = 2 over d']} differ); " if d in (43, 163)
                 else "") +
              "controls, failing at (q, H): " + ", ".join(f"{k} {v}" for k, v in ctl.items()
                                                           if k in MUTANTS_Q) +
              f"; {time.time() - t0:.0f} s", flush=True)
        assert ctl["pairs"] == 2 * len(qs)
        for k, v in ctl.items():
            tot[k] += v
        tot["q"] += len(qs)
    print(f"all {len(a.d)} d: {tot['q']} pairs (d, q), failures 0")
    for k, v in tot.items():
        if k in MUTANTS_Q:
            assert v > 0, k


def d_data(en, fld, xi, PE, N=60):
    """the term at d for even k: the points H ∈ E(Q_d) with 2H = P_E (d-adic roots of the duplication quartic, integers
    mod d^N) with the flag H ∈ 2E(Q_d), and for each the primes of F over d aligned with H, by the residue of
    √ξ_E / (r w) against ((X − θ)² − f'(θ)) / (2Y) as in eps_at; the primes are split by e = 1, 2"""
    pari, d, F, R = en.pari, en.d, fld["F"], fld["R"]
    A4, A6 = short_model(en)
    E = en.E
    x, y = PE[0], PE[1]
    X = 36 * x + 3 * E[5]
    Y = 108 * (2 * y + int(E[0]) * x + int(E[2]))
    den = int(pari.denominator(X))
    rx = int(pari.sqrtint(den))
    assert rx * rx == den
    u = int(pari.numerator(X))
    poly = pari(f"{den}*(x^4 - 2*({A4})*x^2 - 8*({A6})*x + ({A4})^2) - 4*({u})*(x^3 + ({A4})*x + ({A6}))")
    pad = f"O({d}^{N})"
    Yp = pari(f"{Y} + {pad}")
    Fpol = F.nf_get_pol()
    xip = pari.lift(pari.Mod(den * (X - pari("t")), en.Lpol))
    wsq = pari.lift(pari.Mod(xi, en.Lpol) / pari.Mod(xip, en.Lpol))
    wl = pari.lift(pari.nfroots(en.Lnf, pari("x") ** 2 - wsq)[0])
    t_abs = pari.Mod(pari.lift(pari.rnfeltreltoabs(R, pari(f"Mod(t, x^2 - ({xi}))"))), Fpol)
    r_abs = pari.Mod(pari.lift(pari.rnfeltreltoabs(R, pari(f"Mod(x, x^2 - ({xi}))"))), Fpol)
    w_abs = pari.Mod(pari.lift(pari.rnfeltreltoabs(R, pari.Mod(wl, pari(f"x^2 - ({xi})")))), Fpol)
    prs = pari.idealprimedec(F, d)
    e1 = [p for p in prs if int(p[2]) == 1]
    e2 = [p for p in prs if int(p[2]) == 2]
    assert len(e1) == 2 and len(e2) == 2 and all(int(p[3]) == 1 for p in prs), "ξ_E is not trivial at d"
    wprs = pari.idealprimedec(en.Lnf, d)
    wb = [w for w in wprs if int(w[2]) == 1][0]
    assert int(pari.nfeltval(en.Lnf, pari.lift(pari.Mod(3 * pari("t") ** 2 + A4, en.Lpol)), wb)) % 2 == 1, "Lemma 8"
    out = []
    for xr in pari.polrootspadic(poly, d, N):
        fx = xr ** 3 + A4 * xr + A6
        if not int(pari.issquare(fx)):
            continue
        y0 = pari.sqrt(fx)
        lam = (3 * xr ** 2 + A4) / (2 * y0)
        x2 = lam ** 2 - 2 * xr
        if pari.valuation(lam * (xr - x2) - y0 - Yp, d) < N // 2:
            y0 = -y0
        assert pari.valuation(lam * (xr - x2) - y0 - Yp, d) >= N // 2 or pari.valuation(
            (3 * xr ** 2 + A4) / (2 * y0) * (xr - x2) - y0 - Yp, d) >= N // 2
        XN, YN = int(pari.truncate(xr)), int(pari.truncate(y0))
        assert pari.valuation(YN ** 2 - (XN ** 3 + A4 * XN + A6), d) >= N - 4
        in2 = all(int(pari.nfislocalpower(en.Lnf, w, pari.lift(pari.Mod(XN - pari("t"), en.Lpol)), 2)) for w in wprs)
        num = r_abs / w_abs * 2 * YN
        dn = rx * ((XN - t_abs) ** 2 - (3 * t_abs ** 2 + A4))
        ratio = pari.lift(num / dn)
        sg = []
        for grp in (e1, e2):
            sgn = []
            for pr in grp:
                assert int(pari.nfeltval(F, ratio, pr)) == 0, "precision"
                v = pari.nfmodpr(F, ratio, pari.nfmodprinit(F, pr))
                assert v in (1, -1), v
                sgn.append(1 if v == 1 else -1)
            assert sorted(sgn) == [-1, 1], sgn
            sg.append(sgn.index(1))
        out.append(dict(in2E=int(in2), i1=sg[0], i2=sg[1], X=XN, Y=YN))
    assert len(out) == 2 and sorted(h["in2E"] for h in out) == [0, 1], out
    return dict(e1=e1, e2=e2, halves=out)


def d_term(pari, F, al, dval, dd, h, lam, mut=None):
    """[(D, α)_{𝔓_1} (D, α)_{𝔓_2} = −1] + λ_d(ξ') [H ∉ 2E(Q_d)] at the primes aligned with the half h"""
    i1, i2 = h["i1"], h["i2"]
    if mut == "one prime of the pair exchanged at d":
        i2 = 1 - i2
    s1 = int(pari.nfhilbert(F, dval, al, dd["e1"][i1]) == -1)
    s2 = int(pari.nfhilbert(F, dval, al, dd["e2"][i2]) == -1)
    assert s1 == int(pari.nfeltval(F, al, dd["e1"][i1])) % 2 and s2 == int(pari.nfeltval(F, al, dd["e2"][i2])) % 2
    sym = 0 if mut == "no symbols at d" else s1 ^ s2
    return sym ^ (0 if mut == "no [H ∉ 2E(Q_d)] term" else lam * (1 - h["in2E"]))


def coset_d(en, ctx, fld, sol, dval, tot, cap=8):
    """Φ_d over the coset of admissible α: the kernel of the norm acts by the bits ν(κ) = v_{𝔓_1}(κ) + v_{𝔓_2}(κ), and
    Φ_d(ακ) = Φ_d(α) + ν(κ) (enumerated over the whole coset, or over 2^cap random elements)"""
    pari, F, dd = en.pari, fld["F"], ctx["dd"]
    part, kern = sol
    rng = random.Random(7)
    nk = len(kern)
    cs = list(range(1 << nk)) if nk <= cap else [0] + [rng.getrandbits(nk) for _ in range(1 << cap)]
    nu = {}
    for hd, h in enumerate(dd["halves"]):
        for i, kv in enumerate(kern):
            kel = Q.alpha_of(pari, fld, kv)
            nu[hd, i] = d_term(pari, F, kel, dval, dd, h, 0)
    ones = {0: 0, 1: 0}
    base = {}
    for c in cs:
        bits = part
        lin = {0: 0, 1: 0}
        for i, kv in enumerate(kern):
            if c >> i & 1:
                bits ^= kv
                for hd in (0, 1):
                    lin[hd] ^= nu[hd, i]
        al = Q.alpha_of(pari, fld, bits)
        for hd, h in enumerate(dd["halves"]):
            ph = d_term(pari, F, al, dval, dd, h, ctx["lam_d"])
            if c == 0:
                base[hd] = ph
            assert ph == base[hd] ^ lin[hd], "Φ_d is not Φ_d(α) + ν(κ)"
            ones[hd] += ph
    tot["coset α"] += len(cs)
    tot["coset entries"] += 1
    tot["coset Φ_d = 1 (both halves)"] += ones[0] + ones[1]
    tot["coset entries with ν ≠ 0"] += any(nu.values())
    if nk <= cap:
        assert any(nu[0, i] for i in range(nk)) and ones[0] * 2 == len(cs) and ones[1] * 2 == len(cs)
        tot["coset entries exactly half"] += 1
    tot["coset stored α with Φ_d = 0"] += base[0] == 0 and base[1] == 0



def entry_context(en, T, tab, engm, e, x, fld, xiE, PE):
    """what the formula for the entry (ξ_E, ξ') needs: the alignment data at each q of T and the types"""
    ctx = dict(T=tuple(T), tab=tab, e=e, x=x, fld=fld, xi=tab[e][0], triv2=bool(tab[e][1][0]), zc={}, align={})
    ctx["lam"] = [int(not tab[x][1][1 + t]) for t in range(len(T))]
    for q in T:
        ctx["align"][q] = align_data(en, fld, tab, e, xiE, PE, q)
    if len(T) % 2 == 0:
        ctx["dd"] = d_data(en, fld, ctx["xi"], PE)
        ctx["lam_d"] = int(not loc_sq(en.pari, en.L, tab[x][0], en.d))
        wd = en.pari.idealprimedec(en.Lnf, en.d)
        vpar = {int(p[2]): int(en.pari.nfeltval(en.Lnf, tab[x][0], p)) % 2 for p in wd}
        assert vpar == {1: ctx["lam_d"], 2: ctx["lam_d"]}, (en.d, T, vpar, ctx["lam_d"])
    return ctx


def predict(en, ctx, al, dval, hsel, mut=None):
    """ℓ_2(D) + [α < 0] + Σ_q Φ_q(D) with the half H_q = halves[hsel[t]] at the t-th prime q of T"""
    pari, fld = en.pari, ctx["fld"]
    F = fld["F"]
    if mut == "D = −1":
        dval = -1
    a2 = mul_alpha(pari, F, al, 2) if mut == "2α in the 2-adic term only" else al
    tot = 0 if mut == "no 2-adic term" else ell2(en, fld, ctx["xi"], ctx["triv2"], a2, dval, ctx["zc"])
    if mut != "no ∞ term":
        tot ^= ell_inf(pari, F, al)
    for t, q in enumerate(ctx["T"]):
        d1, d2, info = ctx["align"][q]
        h = info[hsel[t]]
        i1, i2 = (h["i1"], h["i2"]) if h["i1"] is not None else (0, 0)
        if mut == "one prime of the pair exchanged" and h["i1"] is not None:
            i2 = 1 - i2
        if mut != "no term at q":
            tot ^= sym_pair(pari, F, al, dval, d1, d2, i1, i2)
        if mut != "no [H ∉ 2E] term":
            tot ^= ctx["lam"][t] * (1 - h["in2E"])
    if "dd" in ctx and mut not in ("no term at d",):
        hd = hsel[len(ctx["T"])] if len(hsel) > len(ctx["T"]) else 0
        tot ^= d_term(pari, F, al, dval, ctx["dd"], ctx["dd"]["halves"][hd], ctx["lam_d"], mut)
    return tot


MUTANTS = ("no ∞ term", "no 2-adic term", "no term at q", "no [H ∉ 2E] term", "D = −1", "2α in the 2-adic term only",
           "one prime of the pair exchanged")
MUTANTS_D = ("no term at d", "no symbols at d", "no [H ∉ 2E(Q_d)] term", "one prime of the pair exchanged at d")


def xi_first(en, T, g, xiE):
    """a basis of G_T (masks of the Engine) whose first vector is ξ_E, or None where ξ_E ∉ G_T"""
    pari, G, r = en.pari, g["G"], g["r"]
    for cm in range(1, 1 << r):
        if same_class(pari, en.Lnf, en.element(Q.eng_mask(G, cm), T), xiE):
            first = Q.eng_mask(G, cm)
            break
    else:
        return None
    basis, span = [first], {0, first}
    for m in G:
        if m not in span:
            basis.append(m)
            span |= {u ^ m for u in span}
    assert len(basis) == r
    return basis


def row_consistency(en, T, ctxs, chosen, by, data, raw, label, pk, ctl, r):
    """r = 4: the entries (0, j) predicted by the formula at each class; the completions of the other three entries
    that fit all twists of the class are counted (at least one must exist), and so are those of the matrices with
    one predicted entry flipped (none must exist for the control)"""
    out = {}
    others = [pr for pr in chosen if pr[0] != 0]
    for lab, nlist in by.items():
        ns = [n for n in nlist if n in data]
        dval = -pk * nlist[0]
        pred = {pr: predict(en, ctx, chosen[pr][3], dval, (0,) * len(T)) for pr, ctx in ctxs.items()}
        out[lab] = {pr: pred[pr] for pr in pred}

        def fits(rowvals):
            cnt = 0
            for bits in itertools.product((0, 1), repeat=len(others)):
                M0 = dict(rowvals)
                M0.update(zip(others, bits))
                ok = True
                for n in ns:
                    M = dict(M0)
                    for p in factorint(n):
                        for pr in M:
                            M[pr] ^= raw[pr][p]
                    if P.alt_rank(M, r) != data[n]:
                        ok = False
                        break
                cnt += ok
            return cnt

        good = fits(pred)
        assert good >= 1, ("no completion fits", T, lab, pred)
        ctl["r = 4 classes consistent"] += 1
        for pr in pred:
            flipped = dict(pred)
            flipped[pr] ^= 1
            ctl["r = 4 flipped entry still consistent"] += fits(flipped) >= 1
            ctl["r = 4 flipped entries"] += 1
    return {lab: {pr: out[lab][pr] if pr in out[lab] else None for pr in chosen} for lab in out}


def classes_set(en, pool, T, g, xiE, PE, a, cache_ns, tot):
    """ξ_E ∈ G_T: M_c(ξ_E, ξ') of every class from ellrank (r = 2: the whole matrix) against the formula at twists of c,
    and at r = 2 the law s(D) = rank(M_c + Σ N_p) at every twist from the formula and α alone"""
    t0 = time.time()
    pari, d, k = en.pari, en.d, len(T)
    G = xi_first(en, T, g, xiE)
    r = g["r"]
    xs = [en.element(m, T) for m in G]
    tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
    engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(r)}
    assert same_class(pari, en.Lnf, tab[1][0], xiE)
    fcache = {}
    fld = LL.det_field(en, T, tab, 1, fcache)
    prs = list(itertools.combinations(range(r), 2))
    chosen, ctxs, sols = {}, {}, {}
    for pr in prs:
        if pr[0] == 0:
            plane = (1 << pr[1], (1 << pr[1]) ^ 1)
            for x in plane:
                sol = Q.norm_solutions(en, T, fld, engm[x])
                if sol is not None:
                    break
            else:
                raise AssertionError(("no α with ξ = ξ_E", T, pr))
            al = Q.alpha_of(pari, fld, sol[0])
            ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
            assert ok and even
            chosen[pr] = (1, x, fld, al)
            ctxs[pr] = entry_context(en, T, tab, engm, 1, x, fld, xiE, PE)
            sols[pr] = sol
        else:
            got_o = LL.entry_basis(en, T, tab, engm, fcache, *pr)
            assert got_o is not None
            chosen[pr] = got_o[:4]
    ns = cache_ns(a.nmax4 if r == 4 else a.nmax)
    by = {}
    for n in ns:
        by.setdefault(Q.label_of(n, T), []).append(n)
    assert len(by) == 4 * 2 ** k, (T, len(by))
    ntw = a.ntw4 if r == 4 else a.ntw
    sel = [n for lab in by for n in by[lab][:ntw]]
    pk = Q.prod(T)
    f = {n: Q.fund(pk * n) for n in sel}
    got, fb = Q.ranks(pool, set(f.values()))
    data = {}
    for n in sel:
        r0, r1, s = got[f[n]]
        assert r1 + s == r
        data[n] = s
    primes = sorted({p for n in data for p in factorint(n)})
    raw = {pr: Q.symbol_vec(pari, chosen[pr][2]["F"], chosen[pr][3], primes) for pr in prs}
    label = lambda n: Q.label_of(n, T)  # noqa: E731
    ctl = Counter()
    if r == 2:
        classes, Mc, multi = P.fit_law(pari, data, label, Q.coord_of, chosen, r, raw)
        assert multi == 0, (T, multi)
    else:
        Mc = row_consistency(en, T, ctxs, chosen, by, data, raw, label, pk, ctl, r)
    for pr, ctx in ctxs.items():
        al = chosen[pr][3]
        ranges = [range(len(ctx["align"][q][2])) for q in T] + ([range(2)] if "dd" in ctx else [])
        combos = list(itertools.product(*ranges))
        for lab, nlist in by.items():
            m_fit = Mc[lab][pr]
            for n1 in nlist[:2]:
                dval = -pk * n1
                for hs in combos:
                    pred = predict(en, ctx, al, dval, hs)
                    assert pred == m_fit, (d, T, pr, lab, n1, hs, pred, m_fit)
                    if r == 2:
                        for mut in MUTANTS + (MUTANTS_D if "dd" in ctx else ()):
                            ctl[mut] += predict(en, ctx, al, dval, hs, mut) != m_fit
                        ctl["M + 1"] += (pred ^ 1) != m_fit
                        ctl["terms"] += 1
    law = 0
    if r == 2:
        ctx, al = ctxs[(0, 1)], chosen[(0, 1)][3]
        for n, s in data.items():
            pred = predict(en, ctx, al, -pk * by[label(n)][0], (0,) * k)
            sp = 2 * ((pred + sum(raw[(0, 1)][p] for p in factorint(n))) % 2)
            law += 1
            assert sp == s, (d, T, n, sp, s)
    if r == 2:
        part, kern = sols[(0, 1)]
        ctx = ctxs[(0, 1)]
        als = []
        for c in range(1, min(1 << len(kern), a.nalpha)):
            bits = part
            for i, kv in enumerate(kern):
                if c >> i & 1:
                    bits ^= kv
            als.append(Q.alpha_of(pari, fld, bits))
        als.append(mul_alpha(pari, fld["F"], chosen[(0, 1)][3], -1))
        n_neg = len(als) - 1
        if "dd" in ctx:
            als.append(mul_alpha(pari, fld["F"], chosen[(0, 1)][3], d))
        for c, al2 in enumerate(als):
            ok, even = Q.valid_alpha(en, T, fld, al2, tab[ctx["x"]][0])
            assert ok and even
            raw2 = {(0, 1): Q.symbol_vec(pari, fld["F"], al2, primes)}
            _, Mc2, multi2 = P.fit_law(pari, data, label, Q.coord_of, None, 2, raw2)
            assert multi2 == 0
            for lab, nlist in by.items():
                dv = -pk * nlist[0]
                assert predict(en, ctx, al2, dv, (0,) * k) == Mc2[lab][(0, 1)], (d, T, c, lab)
                tot["classes at another α"] += 1
                if c == n_neg:
                    tot["classes at −α"] += 1
                    tot["no ∞ term at −α"] += predict(en, ctx, al2, dv, (0,) * k, "no ∞ term") != Mc2[lab][(0, 1)]
                if c > n_neg:
                    tot["classes at dα"] += 1
                    tot["no term at d at dα"] += predict(en, ctx, al2, dv, (0,) * k, "no term at d") != Mc2[lab][(0, 1)]
            tot["other α"] += 1
    for pr, ctx in ctxs.items():
        if "dd" in ctx:
            coset_d(en, ctx, fld, sols[pr], -pk * next(iter(by.values()))[0], tot)
    for key, v in ctl.items():
        tot[key] += v
    tot["sets"] += 1
    tot[f"sets r = {r}"] += 1
    tot["entries"] += len(ctxs)
    tot["classes"] += len(by)
    tot["twists"] += len(data)
    tot["law twists"] += law
    tot["fb"] += fb
    typ = Counter("A" if c["triv2"] else ("B1" if c["tab"][c["x"]][1][0] else "B2") for c in ctxs.values())
    print(f"  d = {d}, T = {T}: r = {r}, ξ_E ∈ G_T, {len(ctxs)} entries with ξ = ξ_E (types at 2: {dict(typ)}), "
          f"{len(by)} classes, {len(data)} twists: M_c(ξ_E, ξ') = formula at every class and every choice of halves, "
          f"law without ellrank at {law} twists, failures 0, fallbacks {fb}; {time.time() - t0:.0f} s", flush=True)


def classes_part(a):
    t0 = time.time()
    tot = Counter()
    for d in a.d:
        en = Q.engine(d, a.Qpool)
        pari = en.pari
        pari.setrand(1)
        xiE, PE = kummer_class(pari, d, en.Lpol)
        E = en.E
        ns_cache = {}

        def cache_ns(nmax, E=E, d=d, pari=pari):
            if nmax not in ns_cache:
                ns_cache[nmax] = P.family_ns(pari, E, d, nmax)
            return ns_cache[nmax]

        if a.k == 1:
            sets = [(q,) for q in en.pool if q <= a.Q and len(en.sel((q,), 1)) >= 2]
        elif a.k == 2:
            sets, extra = LL.pick_pairs259(en), []
        else:
            sets, extra = Q.pick_sets(en, a.k, a.Q, a.r4)
            sets = sets + extra
        with get_context("spawn").Pool(a.workers, initializer=Q.ainit, initargs=(d,)) as pool:
            for T in sets:
                g = LL.group_info(en, T)
                if g["r"] < 2 or xi_first(en, T, g, xiE) is None:
                    tot["sets without ξ_E in G_T"] += 1
                    tot["entries without ξ_E in the plane"] += g["r"] * (g["r"] - 1) // 2
                    continue
                tot["entries in sets with ξ_E"] += g["r"] * (g["r"] - 1) // 2
                classes_set(en, pool, T, g, xiE, PE, a, cache_ns, tot)
    bad = ", ".join(f"{k_} {v}" for k_, v in tot.items() if k_ in MUTANTS + MUTANTS_D or k_ == "M + 1")
    da = (f"; at dα, {tot['classes at dα']} pairs, dropping Φ_d fails at {tot['no term at d at dα']}"
          if tot["classes at dα"] else "")
    r4 = (f"; at r = 4: {tot['r = 4 classes consistent']} classes with a completion that fits all twists, one "
          f"predicted entry flipped still fits at {tot['r = 4 flipped entry still consistent']} of "
          f"{tot['r = 4 flipped entries']}") if tot["sets r = 4"] else ""
    nw = tot["sets without ξ_E in G_T"]
    print(f"k = {a.k}: {tot['sets'] + nw} sets, {nw} without ξ_E in G_T ({tot['entries without ξ_E in the plane']} "
          f"entries), {tot['sets']} with ξ_E ∈ G_T "
          f"({tot['entries in sets with ξ_E']} entries, of which {tot['entries']} hold ξ_E in the plane)")
    print(f"k = {a.k}: {tot['sets']} sets with ξ_E ∈ G_T ({tot['sets r = 2']} with r = 2, {tot['sets r = 4']} with "
          f"r = 4), {tot['entries']} entries, {tot['classes']} classes, {tot['twists']} twists, the law without "
          f"ellrank at {tot['law twists']}, the formula also at {tot['other α']} further solutions α "
          f"({tot['classes at another α']} pairs (α, class), {tot['classes at −α']} at −α, where dropping the term "
          f"at ∞ fails at {tot['no ∞ term at −α']}{da}), failures 0; mutants fail at {bad} of {tot['terms']} "
          f"(entry, class, half) "
          f"triples{r4}; {time.time() - t0:.0f} s")
    if tot["coset entries"]:
        print(f"k = {a.k}: Φ_d over the coset of admissible α at {tot['coset entries']} entries ({tot['coset α']} α, "
              f"both halves H): Φ_d(ακ) = Φ_d(α) + ν(κ) at all, ν ≠ 0 at {tot['coset entries with ν ≠ 0']} entries, "
              f"Φ_d = 1 at {tot['coset Φ_d = 1 (both halves)']} of {2 * tot['coset α']}, exactly half at "
              f"{tot['coset entries exactly half']} entries with the whole coset enumerated; Φ_d = 0 at the stored α "
              f"of {tot['coset stored α with Φ_d = 0']}")
        assert tot["coset entries with ν ≠ 0"] == tot["coset entries"]
    for key in MUTANTS + (MUTANTS_D[1:] if a.k % 2 == 0 else ()) + ("M + 1", "no ∞ term at −α"):
        assert tot[key] > 0 or key in ("no ∞ term", "no ∞ term at −α") and a.k != 1, key


def t0_element(en, fld, xi, rng):
    """t_0 ∈ L with (ξ, t_0)_{L_w} = −1, as an element of F, for the control z t_0"""
    pari, L, Lpol = en.pari, en.L, en.Lpol
    w = pari.idealprimedec(L, 2)[0]
    theta = pari.Mod(pari("t"), Lpol)
    while True:
        t0 = pari.lift(sum(rng.randint(-6, 6) * theta ** i for i in range(3)))
        if t0 != 0 and int(pari.nfhilbert(L, xi, t0, w)) == -1:
            return pari.rnfeltreltoabs(fld["R"], pari(f"Mod({t0}, x^2 - ({xi}))"))


def beta_symbols(en, fld, al, u):
    """{[(u, Tr α + 2η)_{L_w} = −1]} over the primes of L(√N(α)) over 2, η² = N_{F/L}(α), for the type B1"""
    pari, L0, Lpol = en.pari, en.L, en.Lpol
    R = fld["R"]
    nrm = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, al)))
    tr = pari.lift(pari.rnfelttrace(R, pari.rnfeltabstorel(R, al)))
    pol = pari("x") ** 2 - nrm
    F2 = pari.nfinit(pari.rnfequation(L0, pol, 1)[0])
    R2 = pari.rnfinit(L0, pol)
    beta = pari.lift(pari.rnfeltreltoabs(R2, pari.Mod(pari.Mod(tr, Lpol) + 2 * pari.Mod(pari("x"), pol), pol)))
    return {int(pari.nfhilbert(F2, u, beta, pr) == -1) for pr in pari.idealprimedec(F2, 2)}


def b1_entry(en, T, tab, fld, e, x, al, b1, ctl, kind, rng):
    """b_1 of the fit against ℓ_2(−1) for the basis (e, x), and the controls"""
    pari, d, F = en.pari, en.d, fld["F"]
    xi = tab[e][0]
    triv2 = bool(tab[e][1][0])
    zc = {}
    f1 = ell2(en, fld, xi, triv2, al, -1, zc)
    assert f1 == b1, (d, T, kind, f1, b1)
    ctl[f"{kind}: ℓ_2(−d) in place of ℓ_2(−1)"] += ell2(en, fld, xi, triv2, al, -d, zc) != b1
    ctl[f"{kind}: ℓ_2(−1) + 1"] += (f1 ^ 1) != b1
    a2 = mul_alpha(pari, F, al, 2)
    assert ell2(en, fld, xi, triv2, a2, -1, zc) == f1
    if not triv2:
        z = zc[-1]
        z2 = pari.lift(pari.Mod(z * t0_element(en, fld, xi, rng), F.nf_get_pol()))
        pr = pari.idealprimedec(F, 2)[0]
        ctl[f"{kind}: z t_0 in place of z"] += int(pari.nfhilbert(F, al, z2, pr) == -1) != b1
    if kind.endswith("B1"):
        assert beta_symbols(en, fld, al, -1) == {b1}, (d, T, kind)
        ctl[f"{kind}: b_1 = (−1, Tr α + 2η)"] += 1
    ctl[f"{kind}: bases"] += 1
    ctl[f"{kind}: b_1 = 1"] += b1


def b1_set(en, pool, T, g, a, cache_ns, ctl, stretch):
    t0 = time.time()
    pari, k = en.pari, len(T)
    r, G = g["r"], g["G"]
    xs = [en.element(m, T) for m in G]
    tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
    engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(r)}
    c0, c1, c2 = (1,) + (1,) * k, (7,) + (1,) * k, (5,) + (1,) * k
    ntw = a.ntw * (3 if r == 4 else 1)
    ns = [n for n in cache_ns(a.nmax4 if r == 4 else a.nmax) if Q.label_of(n, T) in (c0, c1, c2)]
    sel = []
    for c in (c0, c1, c2):
        sel += [n for n in ns if Q.label_of(n, T) == c][:ntw]
    f = {n: Q.fund(Q.prod(T) * n) for n in sel}
    got, fb = Q.ranks(pool, set(f.values()))
    data = {}
    for n in sel:
        r0, r1, s = got[f[n]]
        assert r1 + s == r
        data[n] = s
    primes = sorted({p for n in data for p in factorint(n)})
    label = lambda n: Q.label_of(n, T)  # noqa: E731
    fcache = {}
    prs = list(itertools.combinations(range(r), 2))
    chosen, raw, sols = {}, {}, {}
    rng = random.Random(1)
    for pr in prs:
        got_o = LL.entry_basis(en, T, tab, engm, fcache, *pr)
        assert got_o is not None
        e, x, fld, al, part, kern = got_o
        chosen[pr] = (e, x, fld, al)
        sols[pr] = (part, kern)
        raw[pr] = Q.symbol_vec(pari, fld["F"], al, primes)
    classes, Mc, multi = P.fit_law(pari, data, label, Q.coord_of, chosen, r, raw)
    assert multi == 0 and c0 in Mc and c1 in Mc and c2 in Mc, (T, multi)
    for pr in prs:
        e, x, fld, al = chosen[pr]
        b1 = Mc[c0][pr] ^ Mc[c1][pr]
        b_entry = Counter()
        b1_entry(en, T, tab, fld, e, x, al, b1, b_entry, "A", rng)
        for kk, v in b_entry.items():
            ctl[kk] += v
    if r == 2:
        e, x, fld, al = chosen[prs[0]]
        part, kern = sols[prs[0]]
        for c in range(min(1 << len(kern), a.maxalpha)):
            bits = part
            for i, kv in enumerate(kern):
                if c >> i & 1:
                    bits ^= kv
            alc = Q.alpha_of(pari, fld, bits)
            ok, even = Q.valid_alpha(en, T, fld, alc, tab[x][0])
            assert ok and even
            rawc = {prs[0]: Q.symbol_vec(pari, fld["F"], alc, primes)}
            _, Mcc, multic = P.fit_law(pari, data, label, Q.coord_of, None, 2, rawc)
            assert multic == 0
            b1c = Mcc[c0][prs[0]] ^ Mcc[c1][prs[0]]
            assert b1c == ell2(en, fld, tab[e][0], True, alc, -1, {}), (T, c)
            ctl["other α: b_1 = ℓ_2(−1)"] += 1
            ctl["other α: b_1 = 1"] += b1c
    e, x, fld, al = chosen[prs[0]]
    al_m = mul_alpha(pari, fld["F"], al, -1)
    raw2 = dict(raw)
    raw2[prs[0]] = Q.symbol_vec(pari, fld["F"], al_m, primes)
    ch2 = dict(chosen)
    ch2[prs[0]] = (e, x, fld, al_m)
    _, Mc2, multi2 = P.fit_law(pari, data, label, Q.coord_of, ch2, r, raw2)
    assert multi2 == 0
    flip = (Mc2[c0][prs[0]] ^ Mc2[c1][prs[0]]) ^ (Mc[c0][prs[0]] ^ Mc[c1][prs[0]])
    assert flip == 1
    ctl["−α: b_1 changes"] += 1
    if stretch and r == 2:
        for e, x in K.options(tab, 1, 2):
            fld = LL.det_field(en, T, tab, e, fcache)
            sol = Q.norm_solutions(en, T, fld, engm[x])
            if sol is None:
                ctl["bases without α"] += 1
                continue
            al = Q.alpha_of(pari, fld, sol[0])
            ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
            assert ok and even
            rawb = {(0, 1): Q.symbol_vec(pari, fld["F"], al, primes)}
            _, Mcb, mb = P.fit_law(pari, data, label, Q.coord_of, None, 2, rawb)
            assert mb == 0
            typ = "A" if tab[e][1][0] else "B1" if tab[x][1][0] else "B2"
            b1 = Mcb[c0][(0, 1)] ^ Mcb[c1][(0, 1)]
            b_entry = Counter()
            b1_entry(en, T, tab, fld, e, x, al, b1, b_entry, "stretch " + typ, rng)
            for kk, v in b_entry.items():
                ctl[kk] += v
    ctl["sets"] += 1
    ctl["entries"] += len(prs)
    ctl["twists"] += len(data)
    ctl["fb"] += fb
    return time.time() - t0


def b1_part(a):
    t0 = time.time()
    for d in a.d:
        en = Q.engine(d, a.Qpool)
        pari = en.pari
        pari.setrand(1)
        E = en.E
        ns_cache = {}

        def cache_ns(nmax, E=E, d=d, pari=pari):
            if nmax not in ns_cache:
                ns_cache[nmax] = P.family_ns(pari, E, d, nmax)
            return ns_cache[nmax]

        if a.k == 2:
            sets, extra = LL.pick_pairs259(en), []
        else:
            sets, extra = Q.pick_sets(en, a.k, a.Q, a.r4)
        sets = sets[a.skip:a.skip + a.limit] if a.limit else sets[a.skip:]
        ctl = Counter()
        with get_context("spawn").Pool(a.workers, initializer=Q.ainit, initargs=(d,)) as pool:
            for T in sets + extra:
                g = LL.group_info(en, T)
                if g["r"] < 2:
                    continue
                b1_set(en, pool, T, g, a, cache_ns, ctl, a.stretch)
        parts = []
        for kind in ("A", "stretch A", "stretch B1", "stretch B2"):
            if not ctl[f"{kind}: bases"]:
                continue
            txt = (f"{kind[8:] + ' ' if kind.startswith('stretch') else 'entry basis '}bases {ctl[kind + ': bases']} "
                   f"(b_1 = 1 at {ctl[kind + ': b_1 = 1']}; controls fail at: ℓ_2(−d) "
                   f"{ctl[kind + ': ℓ_2(−d) in place of ℓ_2(−1)']}, ℓ_2(−1) + 1 {ctl[kind + ': ℓ_2(−1) + 1']}")
            if kind.endswith(("B1", "B2")):
                txt += f", z t_0 {ctl[kind + ': z t_0 in place of z']}"
            if kind.endswith("B1"):
                txt += f"; b_1 = (−1, Tr α + 2η)_{{L_w}} at {ctl[kind + ': b_1 = (−1, Tr α + 2η)']}"
            parts.append(txt + ")")
        print(f"d = {d}, k = {a.k}: {ctl['sets']} sets, {ctl['entries']} entries, {ctl['twists']} twists, ellrank(F) "
              f"fallbacks {ctl['fb']}; b_1 = ℓ_2(−1) at every basis, failures 0; " + "; ".join(parts) +
              f"; solutions α tried at r = 2: {ctl['other α: b_1 = ℓ_2(−1)']} (b_1 = 1 at {ctl['other α: b_1 = 1']}); "
              f"bases without α {ctl['bases without α']}; −α moves b_1 at {ctl['−α: b_1 changes']} sets; "
              f"{time.time() - t0:.0f} s", flush=True)
        assert ctl["A: bases"] == ctl["entries"]
        assert ctl["A: ℓ_2(−d) in place of ℓ_2(−1)"] > 0 or ctl["entries"] < 10
        assert ctl["A: ℓ_2(−1) + 1"] == ctl["entries"]


def algebra_part():
    """the two identities of the proof that are pure algebra: the duplication formula for x(2R) − t_1, and the cochain
    identities of the gauge lemma on S_3 × Z/2 acting on F_2^3 with random cochains"""
    import sympy as sp

    x, t1, t2, t3 = sp.symbols("x t1 t2 t3")
    e1, e2 = t1 + t2 + t3, t1 * t2 + t1 * t3 + t2 * t3
    y2 = (x - t1) * (x - t2) * (x - t3)
    num = (3 * x ** 2 - 2 * e1 * x + e2) ** 2 + 4 * y2 * (e1 - 2 * x - t1)
    assert sp.expand(num - ((x - t1) ** 2 - (t1 - t2) * (t1 - t3)) ** 2) == 0
    assert sp.expand(num - ((x - t1) ** 2 - (t1 - t2) * (t1 - t3)) ** 2 - 1) != 0
    rng = random.Random(3)
    perms = list(itertools.permutations(range(3)))
    G = [(pm, e) for pm in perms for e in (0, 1)]

    def mul(a, b):
        return (tuple(a[0][b[0][i]] for i in range(3)), a[1] ^ b[1])

    def act(g, v):
        w = [0, 0, 0]
        for i in range(3):
            w[g[0][i]] = v[i]
        return tuple(w)

    def add(u, v):
        return tuple(a ^ b for a, b in zip(u, v))

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v)) % 2

    def rnd():
        return tuple(rng.randint(0, 1) for _ in range(3))

    psi = lambda g: g[1]  # noqa: E731
    bad = Counter()
    for _ in range(40):
        v, vp = rnd(), rnd()
        xi = {g: rnd() for g in G}
        xp = {g: rnd() for g in G}
        cc = {g: rnd() for g in G}
        kap = {g: tuple(psi(g) * a for a in act(g, v)) for g in G}
        dv = {g: add(act(g, v), v) for g in G}
        dvp = {g: add(act(g, vp), vp) for g in G}
        for g in G:
            for h in G:
                gh = mul(g, h)
                d_kap = add(add(kap[g], act(g, kap[h])), kap[gh])
                psi_dv = tuple(psi(g) * a for a in act(g, dv[h]))
                bad["dκ = ψ ∪ dv"] += d_kap != psi_dv
                bad["κ ∪ ξ' = ψ ∪ (v ∪ ξ')"] += dot(kap[g], act(g, xp[h])) != psi(g) * dot(v, xp[h])
                bad["ψ ∪ (ξ ∪ v') = (ψ ∪ ξ) ∪ v'"] += psi(g) * dot(xi[h], act(h, vp)) != dot(
                    tuple(psi(g) * a for a in act(g, xi[h])), act(gh, vp))
                bad["ψ ∪ (v ∪ dv') = (ψ ∪ dv) ∪ v'"] += psi(g) * dot(v, dvp[h]) != dot(psi_dv, act(gh, vp))
                dc = add(add(cc[g], act(g, cc[h])), cc[gh])
                lhs2 = dot(cc[g], act(g, dvp[h])) ^ dot(dc, act(gh, vp))
                mu = lambda z: dot(cc[z], act(z, vp))  # noqa: E731
                bad["d(c ∪ v') = dc ∪ v' + c ∪ dv'"] += (mu(g) ^ mu(h) ^ mu(gh)) != lhs2
                bad["control: d(c ∪ v') = c ∪ dv'"] += (mu(g) ^ mu(h) ^ mu(gh)) != dot(cc[g], act(g, dvp[h]))
    def rnd0():
        v = rnd()
        return v if sum(v) % 2 == 0 else (v[0] ^ 1, v[1], v[2])

    def qf(v):
        return (sum(v) // 2) % 2

    for _ in range(40):
        v0, v = rnd0(), rnd0()
        xi = {g: add(act(g, v0), v0) for g in G}
        for g in G:
            dvg = add(act(g, v), v)
            beta = dot(xi[g], dvg) ^ dot(v, act(g, v))
            bad["q(ξ + dv) = q(ξ) + e(ξ, gv + v) + e(v, gv)"] += qf(add(xi[g], dvg)) != qf(xi[g]) ^ beta
            bad["control: q(ξ + dv) = q(ξ) + e(ξ, gv + v)"] += qf(add(xi[g], dvg)) != qf(xi[g]) ^ dot(xi[g], dvg)
            for h in G:
                gh = mul(g, h)
                bad["d(q ∘ ξ) = ξ ∪ ξ"] += qf(xi[gh]) != qf(xi[g]) ^ qf(xi[h]) ^ dot(xi[g], act(g, xi[h]))
                bad["control: d(q ∘ ξ) = 0"] += qf(xi[gh]) != qf(xi[g]) ^ qf(xi[h])
    for k_, v_ in bad.items():
        if k_.startswith("control"):
            assert v_ > 0
        else:
            assert v_ == 0, (k_, v_)
    print("algebra: x(2R) − t_1 = ((x − t_1)² − (t_1 − t_2)(t_1 − t_3))² / (4y²) on y² = (x − t_1)(x − t_2)(x − t_3); "
          "on S_3 × Z/2 at 40 random v, v', ξ, ξ', c and all 144 pairs: " + ", ".join(
              f"{k_}: {'fails at ' + str(v_) if k_.startswith('control') else 'holds'}" for k_, v_ in bad.items()))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", choices=("algebra", "sweep256", "classes", "b1"), required=True)
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--k", type=int, default=1)
    ap.add_argument("--Q", type=int, default=1000)
    ap.add_argument("--Qpool", type=int, default=400)
    ap.add_argument("--nmax", type=int, default=8000)
    ap.add_argument("--nmax4", type=int, default=16000)
    ap.add_argument("--ntw", type=int, default=6)
    ap.add_argument("--ntw4", type=int, default=10)
    ap.add_argument("--nalpha", type=int, default=4)
    ap.add_argument("--maxalpha", type=int, default=16)
    ap.add_argument("--r4", type=int, default=0)
    ap.add_argument("--skip", type=int, default=0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--stretch", action="store_true")
    a = ap.parse_args()
    t0 = time.time()
    if a.part == "algebra":
        algebra_part()
    elif a.part == "sweep256":
        sweep256(a)
    elif a.part == "classes":
        classes_part(a)
    else:
        b1_part(a)
    print(f"total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
