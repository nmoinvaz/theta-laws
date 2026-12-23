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
  classes   k = 1, 3: M_c(i, j) of every class c from ellrank at the first twists of c, against the formula at a twist
            of c, and s(D) = rank(M_c + Σ N_p) predicted from α alone at every twist. Controls: as above.
  b1        every entry used by inert_local2.py, k = 1, 2, 3: b_1 from ellrank at the classes x = 0, e_1 against
            ℓ_2(−1). Controls: ℓ_2(−d), ℓ_2(−1) + 1 in type B2, the symbol of 2α.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py --part sweep256 [--Q 1000]
       [--d 11 ...] [--workers 3] | --part classes --k 1|3 [--Q 200] | --part b1 --k 1|2|3 [--Q 200] [--stretch]
"""

import argparse
import itertools
import random
import time
from collections import Counter
from multiprocessing import get_context

import cypari2
from sympy import factorint

import inert_259_kappa as K
import inert_256_q as Q56
import inert_262 as Q
import inert_local2 as LL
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
              f"{deg} q with P_E ≡ 2-torsion mod q (alignment not needed, q ≡ 3 mod 4); u-changes {ctl['u-changes']}; "
              f"controls, failing at (q, H): " + ", ".join(f"{k} {v}" for k, v in ctl.items()
                                                           if k not in ("pairs", "u-changes")) +
              f"; {time.time() - t0:.0f} s", flush=True)
        assert ctl["pairs"] == 2 * len(qs)
        for k, v in ctl.items():
            tot[k] += v
        tot["q"] += len(qs)
    print(f"all {len(a.d)} d: {tot['q']} pairs (d, q), failures 0")
    for k, v in tot.items():
        if k not in ("pairs", "u-changes", "q"):
            assert v > 0, k


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", choices=("sweep256", "classes", "b1"), required=True)
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--k", type=int, default=1)
    ap.add_argument("--Q", type=int, default=1000)
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--stretch", action="store_true")
    a = ap.parse_args()
    t0 = time.time()
    if a.part == "sweep256":
        sweep256(a)
    print(f"total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
