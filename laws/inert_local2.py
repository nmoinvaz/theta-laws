"""The local term at 2 of the laws (256), (259), (262): b_2 is the parity of a valuation where ξ is trivial at 2.

Notation of inert_262.py and proofs/inert-local2.md. For a set T of k inert primes, an entry (i, j) of the pairing
matrix M_c, a basis (ξ, ξ') of the plane ⟨ξ_i, ξ_j⟩ and α ∈ F_ξ(S, 2) with N_{F/L}(α) ≡ ξ', F = L(√ξ), the
coefficient of x_2 = [n ≡ ±3 mod 8] in M_c(i, j) is a_2 = inv_2(ψ_K ∪ b) at 2 (Φ_2(D, D*) of Step 2 of (262)).
The claim, with 𝔓 a prime of F over 2:

  A   ξ trivial at 2:        b_2 = [(−d, α)_𝔓 = −1] = [v_𝔓(α) odd], the same at both primes over 2;
  B1  ξ' trivial, ξ not:     b_2 = [v_w(Tr_{F/L}(α) + 2η) odd], η² = N_{F/L}(α), w the prime of L over 2.

The steps, each with a control (a mutant that must fail), one printed line per set T:

  local   per d: 2 is totally ramified in L (e = 3, f = 1), −d ≡ 5 mod 8, so (−d, x)_{L_w} = (−1)^{v_w(x)} at random
          x ∈ L, and (−d, x)_{L_w} = (−d, N x)_{Q_2} (projection formula). Controls: (−1, x)_{L_w} against the
          parity of v_w; (a, x)_{L_w} against (N a, N x)_{Q_2} at random a ∈ L.
  data    ellrank at the first twists of the classes x = 0 and x = e_2 of T, with n ≤ NMAX: r₂ + s = r at all;
          ellrank(F) in place of ellrank([ellrankinit(E), F]) after a PARI error, counted.
  alpha   per entry a basis (ξ, ξ') with ξ trivial at 2 and α ∈ F_ξ(S, 2) with N(α) ≡ ξ' (as in inert_262.py); the
          valuations of α at the two primes 𝔓, 𝔓' of F over 2 have one parity.
  fit     the unique M_c in each of the two classes with rank(M_c + Σ N_p) = s at all their twists, and
          b_2 = M_{e_2}(i, j) + M_0(i, j). Check: b_2 = [v_𝔓(α) odd] = [(−d, α)_𝔓 = −1] at every entry.
          Controls: (−1, α)_𝔓, (d, α)_𝔓, (2, α)_𝔓 in place of (−d, α)_𝔓; b_2 + 1.
  stretch (--stretch, r = 2) every ordered basis of the plane with an α: types A, B1, B2 at 2. B1: the formula
          above. B2, as data: b_2 = [v_w(Tr(αν) + 2η') odd], ν = ξ + uρ, ρ² = ξ = u² + v² in L_w with u a nonunit,
          η'² = N(αν). Controls: the parity of v_𝔓(α) on the entries of type B1 and B2.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_local2.py --k 3 [--d 11 ...] [--Q 60]
       [--r4 3] [--nmax 8000] [--nmax4 16000] [--ntw 12] [--workers 3] [--stretch] [--pairs259] [--limit N]
"""

import argparse
import itertools
import random
import time
from collections import Counter
from multiprocessing import get_context

from sympy import factorint

import inert_259 as P
import inert_259_kappa as K
import inert_262 as Q
from inert_257 import inert_primes

DS = Q.DS


def local_step(en, rng, count=200):
    """2 is totally ramified in L, −d ≡ 5 mod 8, and the three symbol identities at random x ∈ L"""
    pari, d, L, Lpol = en.pari, en.d, en.L, en.Lpol
    prs = pari.idealprimedec(L, 2)
    assert len(prs) == 1 and int(prs[0][2]) == 3 and int(prs[0][3]) == 1 and d % 8 == 3
    pr = prs[0]
    theta = pari.Mod(pari("t"), Lpol)
    bad = Counter()

    def rand_elt():
        while True:
            x = pari.lift(sum(rng.randint(-9, 9) * theta ** i for i in range(3)))
            if x != 0:
                return x

    for _ in range(count):
        x, a = rand_elt(), rand_elt()
        par = int(pari.nfeltval(L, x, pr)) % 2
        h = int(pari.nfhilbert(L, -d, x, pr) == -1)
        nx = int(pari.norm(pari.Mod(x, Lpol)))
        na = int(pari.norm(pari.Mod(a, Lpol)))
        hq = int(pari.hilbert(-d, nx, 2) == -1)
        bad["unramified: (−d, x) = (−1)^v"] += h != par
        bad["projection: (−d, x)_{L_w} = (−d, N x)"] += h != hq
        bad["control (−1, x)_{L_w} = (−1)^v"] += int(pari.nfhilbert(L, -1, x, pr) == -1) != par
        bad["control (a, x)_{L_w} = (N a, N x)"] += int(pari.nfhilbert(L, a, x, pr) == -1) != int(
            pari.hilbert(na, nx, 2) == -1)
    assert bad["unramified: (−d, x) = (−1)^v"] == 0 and bad["projection: (−d, x)_{L_w} = (−d, N x)"] == 0
    assert bad["control (−1, x)_{L_w} = (−1)^v"] > 0 and bad["control (a, x)_{L_w} = (N a, N x)"] > 0
    return dict(bad)


def primes2(pari, F):
    """the primes of F over 2 with their (e, f)"""
    return [(pr, int(pr[2]), int(pr[3])) for pr in pari.idealprimedec(F, 2)]


def par_v2(pari, F, al):
    """the parities of v_𝔓(α) at the primes over 2, and their (e, f)"""
    return [(int(pari.nfeltval(F, al, pr)) % 2, e, f) for pr, e, f in primes2(pari, F)]


def hilb_at2(pari, F, u, al):
    """[(u, α)_𝔓 = −1] at each prime 𝔓 of F over 2"""
    return [int(pari.nfhilbert(F, u, al, pr) == -1) for pr, e, f in primes2(pari, F)]


def b1_parity(en, fld, al):
    """[v_w(Tr α + 2η) odd] with η² = N_{F/L}(α) = e, as the valuation at the primes over 2 of L(√e), both equal"""
    pari, L0, Lpol = en.pari, en.L, en.Lpol
    R = fld["R"]
    nrm = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, al)))
    tr = pari.lift(pari.rnfelttrace(R, pari.rnfeltabstorel(R, al)))
    pol = pari("x") ** 2 - nrm
    eq = pari.rnfequation(L0, pol, 1)
    F2 = pari.nfinit(eq[0])
    R2 = pari.rnfinit(L0, pol)
    beta = pari.rnfeltreltoabs(R2, pari.Mod(pari.Mod(tr, Lpol) + 2 * pari.Mod(pari("x"), pol), pol))
    out = set()
    for pr in pari.idealprimedec(F2, 2):
        assert int(pr[2]) == 3 and int(pr[3]) == 1
        out.add(int(pari.nfeltval(F2, pari.lift(beta), pr)) % 2)
    assert len(out) == 1, "the two primes of L(√e) over 2 disagree"
    return out.pop()


def b2_parity(en, fld, tab, e, al, rng, tries=4000):
    """type B2, as data: [v_w(Tr(αν) + 2η') odd] with ν = ξ + uρ, ρ² = ξ, ξ = u² + v² in L_w and u a nonunit"""
    pari, L, Lpol = en.pari, en.L, en.Lpol
    xi = tab[e][0]
    w = pari.idealprimedec(L, 2)[0]
    theta = pari.Mod(pari("t"), Lpol)
    for _ in range(tries):
        u = pari.lift(sum(rng.randint(-20, 20) * theta ** i for i in range(3))) / 2 ** rng.choice([0, 1, 2, 3])
        if u == 0 or int(pari.nfeltval(L, u, w)) <= 0:
            continue
        t = pari.lift(pari.Mod(xi - u * u, Lpol))
        if t != 0 and int(pari.nfeltval(L, t, w)) % 2 == 0 and int(pari.nfislocalpower(L, w, t, 2)):
            break
    else:
        return None
    F = fld["F"]
    nu = pari.rnfeltreltoabs(fld["R"], pari(f"Mod(({xi}) + ({u})*x, x^2 - ({xi}))"))
    return b1_parity(en, fld, pari.lift(pari.Mod(al, F.nf_get_pol()) * pari.Mod(pari.lift(nu), F.nf_get_pol())))


def pick_pairs259(en, qmax=300):
    """the 47 pairs of (259): rank 2 and 4 by q_1 q_2, as inert_259.pick_pairs"""
    pari = en.pari
    qs = inert_primes(pari, en.d, qmax)
    out = []
    for x, y in itertools.combinations(qs, 2):
        g = en.law((x, y), -1)
        if g["dim"] in (2, 4):
            out.append((x * y, x, y, g["dim"], g["v"], g["a"]))
    out.sort()
    l2 = [p for p in out if p[3] == 2]
    l4 = [p for p in out if p[3] == 4]
    dev = l2[:4] + l4[:3]
    fresh = [p for p in l2 if p[1] >= 100][:3] + [p for p in l2 if p[4] == 0 and p[5] == 2 and p not in dev][:1]
    fresh += l4[3:5]
    return [(p[1], p[2]) for p in dev + fresh]


def group_info(en, T):
    """G_T at s = (−1)^{k+1}, r, v, w, and H5: no nonzero class of H¹(G_S, V) trivial on S ∪ {∞}, no u ≠ 1 split"""
    s = Q.sgn(len(T))
    law = en.law(T, s)
    G = en.sel(T, s)
    assert len(G) == law["dim"]
    triv, split = Q.sha_check(en, T)
    assert not triv and not split
    return dict(G=G, r=len(G), v=law["v"], a=law["a"])


def det_field(en, T, tab, e, fcache):
    """Q.field with the PARI generator reset, so that the bnfinit relations, hence the α found, do not depend on the
    calls made before"""
    if e not in fcache:
        en.pari.setrand(1000 + e)
    return Q.field(en, T, tab, e, fcache)


def entry_basis(en, T, tab, engm, fcache, i, j, only_trivial=True):
    """the first admissible (e, x, field, α) for the entry; ξ trivial at 2 first (K.options)"""
    pari = en.pari
    for e, x in K.options(tab, 1 << i, 1 << j):
        if only_trivial and not tab[e][1][0]:
            break
        fld = det_field(en, T, tab, e, fcache)
        sol = Q.norm_solutions(en, T, fld, engm[x])
        if sol is not None:
            part, kern = sol
            al = Q.alpha_of(pari, fld, part)
            ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
            assert ok and even
            return e, x, fld, al, part, kern
    return None


def run_set(en, pool, T, g, a, cache_ns, ntw, nmax):
    """data, alpha and fit at one set T; returns the counters"""
    t0 = time.time()
    pari, d, k = en.pari, en.d, len(T)
    r, G = g["r"], g["G"]
    xs = [en.element(m, T) for m in G]
    tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
    engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(r)}
    c0 = (1,) + (1,) * k
    c2 = (5,) + (1,) * k
    ns = [n for n in cache_ns(nmax) if Q.label_of(n, T) in (c0, c2)]
    sel = [n for n in ns if Q.label_of(n, T) == c0][:ntw] + [n for n in ns if Q.label_of(n, T) == c2][:ntw]
    f = {n: Q.fund(Q.prod(T) * n) for n in sel}
    got, fb = Q.ranks(pool, set(f.values()))
    data = {}
    for n in sel:
        r0, r1, s = got[f[n]]
        assert r1 + s == r
        data[n] = s
    primes = sorted({p for n in data for p in factorint(n)})
    fcache = {}
    prs = list(itertools.combinations(range(r), 2))
    chosen, raw, hil, par, sols = {}, {}, {}, {}, {}
    for pr in prs:
        got_o = entry_basis(en, T, tab, engm, fcache, *pr)
        assert got_o is not None, ("no alpha with ξ trivial at 2", T, pr)
        e, x, fld, al, part, kern = got_o
        assert tab[e][1][0]
        F = fld["F"]
        pv = par_v2(pari, F, al)
        assert len(pv) == 2 and all((e_, f_) == (3, 1) for _, e_, f_ in pv) and pv[0][0] == pv[1][0]
        hs = {m: hilb_at2(pari, F, u, al) for m, u in (("−d", -d), ("−1", -1), ("d", d), ("2", 2))}
        assert hs["−d"][0] == hs["−d"][1] == pv[0][0]
        chosen[pr] = (e, x, fld, al)
        sols[pr] = (e, x, fld, part, kern)
        raw[pr] = Q.symbol_vec(pari, F, al, primes)
        hil[pr] = hs
        par[pr] = pv[0][0]
    label = lambda n: Q.label_of(n, T)  # noqa: E731
    classes, Mc, multi = P.fit_law(pari, data, label, Q.coord_of, chosen, r, raw)
    assert multi == 0 and c0 in Mc and c2 in Mc, (T, multi)
    b2 = {pr: Mc[c0][pr] ^ Mc[c2][pr] for pr in prs}
    assert all(b2[pr] == par[pr] for pr in prs), (T, b2, par)
    ctl = Counter()
    nvar = Counter()
    for pr in prs:
        ctl["b_2 + 1"] += b2[pr] ^ 1 != par[pr]
        for m in ("−1", "d", "2"):
            ctl[f"({m}, α)_𝔓 in place of (−d, α)_𝔓"] += hil[pr][m][0] != b2[pr]
        e, x, fld, al = chosen[pr]
        al2 = pari.lift(pari.Mod(2 * al, fld["F"].nf_get_pol()))
        ok, even = Q.valid_alpha(en, T, fld, al2, tab[x][0])
        assert ok and even
        raw2 = dict(raw)
        raw2[pr] = Q.symbol_vec(pari, fld["F"], al2, primes)
        _, Mc2, multi2 = P.fit_law(pari, data, label, Q.coord_of, chosen, r, raw2)
        assert multi2 == 0
        pv2 = par_v2(pari, fld["F"], al2)
        assert pv2[0][0] == pv2[1][0] == par[pr] ^ 1
        b22 = Mc2[c0][pr] ^ Mc2[c2][pr]
        assert b22 == pv2[0][0], (T, pr, b22, pv2)
        nvar["entries with 2α"] += 1
        nvar["2α with b_2 = 1"] += b22
    out = dict(T=T, r=r, entries=len(prs), twists=len(data), fb=fb, ctl=ctl, par=sum(par.values()),
               b2=sum(b2.values()), var=nvar, sec=time.time() - t0)
    if a.allalpha and r == 2:
        out["alphas"] = all_alphas(en, T, tab, sols[(0, 1)], primes, data, label, c0, c2, a.maxalpha)
    if a.stretch and r == 2:
        out["stretch"] = stretch_set(en, T, tab, engm, fcache, data, primes, label, c0, c2)
    return out


def all_alphas(en, T, tab, sol, primes, data, label, c0, c2, cap):
    """every solution α of the norm equation (at most cap): b_2 from the fit against [v_𝔓(α) odd]"""
    pari = en.pari
    e, x, fld, part, kern = sol
    F = fld["F"]
    cnt = Counter()
    for c in range(min(1 << len(kern), cap)):
        bits = part
        for i, kv in enumerate(kern):
            if c >> i & 1:
                bits ^= kv
        al = Q.alpha_of(pari, fld, bits)
        ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
        assert ok and even
        raw = {(0, 1): Q.symbol_vec(pari, F, al, primes)}
        _, Mc, multi = P.fit_law(pari, data, label, Q.coord_of, None, 2, raw)
        assert multi == 0
        b2 = Mc[c0][(0, 1)] ^ Mc[c2][(0, 1)]
        pv = par_v2(pari, F, al)
        cnt["alphas"] += 1
        cnt["b_2 = parity"] += b2 == pv[0][0] == pv[1][0]
    return cnt


def stretch_set(en, T, tab, engm, fcache, data, primes, label, c0, c2):
    """every ordered basis of the plane with an α: the type at 2, b_2 from the fit, and the candidate formulas"""
    pari, d = en.pari, en.d
    rows = []
    for e, x in K.options(tab, 1, 2):
        fld = det_field(en, T, tab, e, fcache)
        sol = Q.norm_solutions(en, T, fld, engm[x])
        if sol is None:
            rows.append(("no alpha", int(tab[e][1][0]), int(tab[x][1][0])))
            continue
        al = Q.alpha_of(pari, fld, sol[0])
        ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
        assert ok and even
        F = fld["F"]
        raw = {(0, 1): Q.symbol_vec(pari, F, al, primes)}
        _, Mc, multi = P.fit_law(pari, data, label, Q.coord_of, None, 2, raw)
        assert multi == 0
        b2 = Mc[c0][(0, 1)] ^ Mc[c2][(0, 1)]
        typ = "A" if tab[e][1][0] else "B1" if tab[x][1][0] else "B2"
        pv = par_v2(pari, F, al)
        row = dict(type=typ, b2=b2, par=pv[0][0], same=len({p for p, *_ in pv}) == 1, ef=tuple(sorted({(e_, f_)
                   for _, e_, f_ in pv})), naive=hilb_at2(pari, F, -d, al)[0])
        if typ == "B1":
            row["b1"] = b1_parity(en, fld, al)
        if typ == "B2":
            row["b2f"] = b2_parity(en, fld, tab, e, al, random.Random(1))
        rows.append(row)
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--k", type=int, default=3)
    ap.add_argument("--Q", type=int, default=60)
    ap.add_argument("--Qpool", type=int, default=400)
    ap.add_argument("--r4", type=int, default=0)
    ap.add_argument("--nmax", type=int, default=8000)
    ap.add_argument("--nmax4", type=int, default=16000)
    ap.add_argument("--ntw", type=int, default=12, help="twists per class: 12 at r = 2, 3 times this at r = 4")
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--skip", type=int, default=0)
    ap.add_argument("--stretch", action="store_true")
    ap.add_argument("--allalpha", action="store_true", help="r = 2: every solution α of the norm equation")
    ap.add_argument("--maxalpha", type=int, default=64)
    ap.add_argument("--pairs259", action="store_true", help="k = 2: the 47 pairs of (259)")
    a = ap.parse_args()
    t0 = time.time()
    rng = random.Random(1)
    tot = Counter()
    stretch_rows = []
    for d in a.d:
        en = Q.engine(d, a.Qpool)
        pari = en.pari
        pari.setrand(1)
        loc = local_step(en, rng)
        print(f"d = {d}: local: 2 totally ramified in L, −d ≡ 5 mod 8; at 200 random x: (−d, x)_{{L_w}} = (−1)^v(x) "
              f"and = (−d, N x)_{{Q_2}}; controls fail at {loc['control (−1, x)_{L_w} = (−1)^v']} and "
              f"{loc['control (a, x)_{L_w} = (N a, N x)']}", flush=True)
        if a.pairs259:
            sets, extra = [T for T in pick_pairs259(en)], []
            print(f"d = {d}: the pairs of (259): {len(sets)}", flush=True)
        else:
            sets, extra = Q.pick_sets(en, a.k, a.Q, a.r4)
        sets = sets[a.skip:]
        if a.limit:
            sets, extra = sets[:a.limit], extra[:a.limit]
        E = en.E
        ns_cache = {}

        def cache_ns(nmax, E=E, d=d, pari=pari):
            if nmax not in ns_cache:
                ns_cache[nmax] = P.family_ns(pari, E, d, nmax)
            return ns_cache[nmax]

        dt = Counter()
        with get_context("spawn").Pool(a.workers, initializer=Q.ainit, initargs=(d,)) as pool:
            for T in sets + extra:
                g = group_info(en, T)
                if g["r"] < 2:
                    continue
                nmax = a.nmax4 if g["r"] == 4 else a.nmax
                ntw = a.ntw * (3 if g["r"] == 4 else 1)
                res = run_set(en, pool, T, g, a, cache_ns, ntw, nmax)
                dt["sets"] += 1
                dt["entries"] += res["entries"]
                dt["twists"] += res["twists"]
                dt["fb"] += res["fb"]
                dt["par=b2=1"] += res["b2"]
                for key, v in res["var"].items():
                    dt[key] += v
                for key, v in res["ctl"].items():
                    dt[key] += v
                if "alphas" in res:
                    dt["alphas"] += res["alphas"]["alphas"]
                    dt["alphas with b_2 = parity"] += res["alphas"]["b_2 = parity"]
                if "stretch" in res:
                    stretch_rows += [dict(row, d=d, T=T) if isinstance(row, dict) else row for row in res["stretch"]]
                print(f"  d = {d}, T = {T}: r = {res['r']}, {res['entries']} entries, {res['twists']} twists, "
                      f"ellrank(F) fallbacks {res['fb']}; b_2 = [v_𝔓(α) odd] = [(−d, α)_𝔓 = −1] at all, "
                      f"{res['b2']} with b_2 = 1; 2α: {dict(res['var'])}; controls fail {dict(res['ctl'])}"
                      f"{'; all α: ' + str(dict(res['alphas'])) if 'alphas' in res else ''}; {res['sec']:.0f} s",
                      flush=True)
        for key in dt:
            tot[key] += dt[key]
        if dt["entries"] >= 20:
            assert all(dt[f"({m}, α)_𝔓 in place of (−d, α)_𝔓"] > 0 for m in ("−1", "d", "2")), dt
        assert dt["alphas"] == dt["alphas with b_2 = parity"]
        alls = (f"; all {dt['alphas']} solutions α: b_2 = parity at {dt['alphas with b_2 = parity']}"
                if dt["alphas"] else "")
        print(f"d = {d}: {dt['sets']} sets, {dt['entries']} entries, {dt['twists']} twists, failures 0, "
              f"ellrank(F) fallbacks {dt['fb']}, b_2 = 1 at {dt['par=b2=1']}; α → 2α changes b_2 and the parity "
              f"together at {dt['entries with 2α']} entries, b_2 = 1 at {dt['2α with b_2 = 1']}"
              f"{alls}; controls fail at "
              f"{ {k_: v for k_, v in dt.items() if 'α)' in k_ or k_ == 'b_2 + 1'} }; {time.time() - t0:.0f} s",
              flush=True)
    print(f"all: {tot['sets']} sets, {tot['entries']} entries, {tot['twists']} twists, failures 0")
    if stretch_rows:
        typed = [r_ for r_ in stretch_rows if isinstance(r_, dict)]
        noal = [r_ for r_ in stretch_rows if not isinstance(r_, dict)]
        by = Counter()
        for r_ in typed:
            by[(r_["type"], r_["ef"], r_["par"], r_["b2"])] += 1
        print(f"stretch: {len(typed)} bases with α, {len(noal)} without; by (type, (e, f) of F_𝔓/L_w, parity of "
              f"v_𝔓(α), b_2): {dict(sorted(by.items(), key=str))}")
        b1 = [r_ for r_ in typed if r_["type"] == "B1"]
        print(f"stretch B1: b_2 = [v_w(Tr α + 2η) odd] at {sum(r_['b2'] == r_['b1'] for r_ in b1)} of {len(b1)}; the "
              f"parity of v_𝔓(α) agrees at {sum(r_['b2'] == r_['par'] for r_ in b1)}")
        b2s = [r_ for r_ in typed if r_["type"] == "B2"]
        print(f"stretch B2: the parity of v_𝔓(α) agrees with b_2 at {sum(r_['b2'] == r_['par'] for r_ in b2s)} of "
              f"{len(b2s)}; data: b_2 = [v_w(Tr(αν) + 2η') odd] at {sum(r_['b2'] == r_['b2f'] for r_ in b2s)} of "
              f"{len(b2s)} ({sum(r_['b2f'] is None for r_ in b2s)} without a u)")
    print(f"total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
