"""H6 at every set T of inert primes: N_{F_ξ/L}(α) ≡ ξ' with α ∈ F_ξ(S, 2), as in proofs/inert-h6.md.

Let d = 11, 19, 43, 67, 163, E the curve of conductor d² with CM by O_K, K = Q(√−d), L = Q(E[2]), V = E[2], T a finite
set of odd primes inert in K, S = {2, d} ∪ T, and ξ, ξ' ∈ H¹(G_S, V) = L(S, 2) with square norm. Let F_ξ = L(√ξ). The
exact sequence H¹(G_{F,S}, μ₂) → H¹(G_{L,S}, μ₂) → H²(G_{L,S}, μ₂), norm then cup with ξ, gives α exactly where
ξ ∪ ξ' = 0. As the class group of L is trivial, Ш²_S(L, μ₂) = 0, and ξ ∪ ξ' = 0 exactly where the Hilbert symbols
(ξ, ξ')_w are 1 at the places w of L over S and at the real place. For the Selmer classes of (255) to (262) the symbols
are 1 everywhere but at the two places over d, where both are −1 if ξ and ξ' are both nonzero at d. So α exists unless
both are nonzero at d, and every plane of G_T has a basis with α. The class group of F_ξ does not enter. The steps,
each followed by a control that fails it:

  base     the class group of L, narrow too, is trivial and L is certified; L has one real and one complex place; 2 is
           one place with e = 3; d = w_a w_b with (e, f) = (2, 1), (1, 1). The line of the local image at d, for D a
           square and a nonsquare there, is spanned by λ with odd valuation at w_b and w_a, and (λ, λ) = −1 at both
           places. At 2 the four lines (the classes of D at 2) have (λ, λ) = 1. ν(ξ_E) is printed. F = L(√ξ_E) of
           (256) has class number 1, certified, so F(S, 2) is the S-units mod squares for every S. Control: the
           parity at w_a equals that at w_b, so w_a is no other test; the sweep finds other F_ξ with Cl_S[2] ≠ 0.
  exact    F_ξ/L is unramified outside S (rnfdisc) for the classes used. Control: ξ times a prime outside S is not.
  sweep    for every set T below and every ordered pair of distinct nonzero classes (ξ, ξ') of G_T, from the Engine of
           inert_261.py: the symbols (nfhilbert) at every place over 2, d, T and ∞, the global symbol, and α by linear
           algebra over F₂ on the norms of a basis of F_ξ(S, 2), checked exactly (nffactor and valuations). Asserted at
           every pair: all symbols 1, global symbol 1, α exists, and not (ν(ξ) = ν(ξ') = 1), with ν the parity of the
           valuation at w_b; and where not, the symbols are −1 exactly at the two places over d. Every plane of G_T has
           a pair with α. Cl_S(F_ξ) is recorded, certified where bnfcertify ends in the time allowed. Controls: the
           place over q in place of w_b in the criterion; the basis of F_ξ(S, 2) without its units; without its
           classes outside the S-units. The sets:
             255   T = ∅ at d = 43, 163
             256   T = {q}, every inert q ≤ Q256 with r = 2 (P_E ∈ 2E(F_q))
             259   T = {q₁, q₂}, every pair of inert q ≤ Q with r ≥ 2
             262   T = {q₁, q₂, q₃}, every triple of inert q ≤ Q with r ≥ 2
             259r4, 262r4   the first r4 sets with r = 4 among the inert q ≤ Q4
  control  pairs (ξ, ξ'') with ξ'' ∈ H¹(G_S, V) not Selmer: the symbols are not all 1 at most of them, and α exists
           exactly where they are; L = Q(√−21) and Q(√−14), S = {2, ∞}, with class groups (2, 2) and (4): pairs with
           all symbols 1 and no α.

usage: cd laws && uv run --with numpy --with sympy --with cypari2 python inert_h6.py
       [--steps base exact sweep control] [--fams 255 256 259 262 259r4 262r4] [--d 11 ...] [--Q256 2000] [--Q 60]
       [--Q4 400] [--r4 2] [--cert-secs 20] [--cert-q 300] [--workers 4] [--no-detail]
the default is split in runs of at most 15 minutes; results/inert_h6.txt heads each run with its command.
"""
import argparse
import itertools
import time
from collections import Counter
from multiprocessing import get_context

from cysignals.signals import AlarmInterrupt

import inert_261 as J
import inert_262 as I
from inert_256_fit import combine, local_image, same_class, spanning_primes
from inert_257 import CLASSES, inert_primes, kummer_class
from inert_cassels import f2_kernel

DS = (11, 19, 43, 67, 163)
MODES = ("full", "sunits", "nounits")


def span_masks(G):
    out = []
    for c in range(1, 1 << len(G)):
        m = 0
        for i, g in enumerate(G):
            if c >> i & 1:
                m ^= g
        out.append(m)
    return out


def real_symbol(pari, Lpol, a, b):
    """(a, b) at the real place of L: −1 exactly where both are negative"""
    x = next(r for r in pari.polroots(Lpol) if abs(pari.imag(r)) < 1e-20)
    return -1 if pari.real(pari.subst(a, "t", x)) < 0 and pari.real(pari.subst(b, "t", x)) < 0 else 1


def symbols_at(pari, L, Lpol, a, b, places):
    """the Hilbert symbols (a, b)_w at the primes w of L in `places`, and at the real place"""
    return [int(pari.nfhilbert(L, a, b, pr)) for pr in places] + [real_symbol(pari, Lpol, a, b)]


_CERT = {}


def certify(pari, F, secs):
    """True if bnfcertify(F) ends in `secs` seconds, None if not; the result is kept for the same field"""
    key = str(F.nf_get_pol())
    if key not in _CERT:
        try:
            _CERT[key] = int(pari("(F, s) -> alarm(s, bnfcertify(F))")(F, secs)) == 1
        except AlarmInterrupt:
            _CERT[key] = None
    return _CERT[key]


def space_basis(pari, F, S, units=True, classes=True):
    """a basis of F(S, 2), S the primes of F over `S`. units=False drops the fundamental units and −1; classes=False
    takes the S-units only, without the elements of Cl_S[2]."""
    prs = [pr for p in S for pr in pari.idealprimedec(F, p)]
    extra = spanning_primes(pari, F, prs) if classes else []
    su = pari.bnfsunit(F, prs + extra)
    if classes:
        assert len(su[4][1]) == 0
    pol = F.nf_get_pol()
    raw = [pari.nfbasistoalg(F, u) for u in su[0]]
    if units:
        raw += list(F.bnf_get_fu()) + [F.bnf_get_tu()[1]]
    basis = [pari.lift(pari.Mod(pari.lift(b) if pari.type(b) == "t_POLMOD" else b, pol)) for b in raw]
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


def make_field(en, T, xi, cert):
    """F = L(√ξ), its S-class group, and for each mode a basis of F(S, 2) with the coordinates of the norms"""
    pari, d = en.pari, en.d
    rnf = pari.rnfequation(en.L, pari("x") ** 2 - xi, 1)
    F = pari.bnfinit(rnf[0], 1)
    R = pari.rnfinit(en.L, pari("x") ** 2 - xi)
    S = sorted([2, d] + list(T))
    prs = [pr for p in S for pr in pari.idealprimedec(F, p)]
    cyc = [int(c) for c in pari.bnfsunit(F, prs)[4][1]]
    fld = dict(F=F, R=R, S=S, cyc=cyc, cert=certify(pari, F, cert) if cert else False, modes={})
    for mode, kw in (("full", {}), ("sunits", dict(classes=False)), ("nounits", dict(units=False))):
        basis = space_basis(pari, F, S, **kw)
        nc = [I.coords(en, T, pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, b)))) for b in basis]
        fld["modes"][mode] = dict(basis=basis, nc=nc, F=F, R=R, S=S)
    return fld


def unramified_outside(pari, en, S, xi):
    """the primes under the relative discriminant of L(√ξ)/L lie in S"""
    ideal = pari.rnfdisc(en.L, pari("x") ** 2 - xi)[0]
    fa = pari.idealfactor(en.L, ideal)
    return all(int(pr[0]) in S for pr in fa[0])


def primes_over(pari, L, d):
    prs = pari.idealprimedec(L, d)
    return [pr for pr in prs if int(pr[2]) == 2][0], [pr for pr in prs if int(pr[2]) == 1][0]


def analyse(en, T, cert, bad_class=False):
    """all ordered pairs of distinct nonzero classes of G_T: symbols, α in each mode, the criterion"""
    pari, d, L, Lpol = en.pari, en.d, en.L, en.Lpol
    T = tuple(sorted(T))
    G = en.sel(T, I.sgn(len(T)))
    r = len(G)
    if r < 2:
        return dict(r=r)
    S = [2, d] + list(T)
    pra, prb = primes_over(pari, L, d)
    places = [pr for p in S for pr in pari.idealprimedec(L, p)]
    masks = span_masks(G)
    elt = {m: en.element(m, T) for m in masks}
    assert all(I.coords(en, T, elt[m]) == m for m in masks[:4])
    nu = {m: int(pari.nfeltval(L, elt[m], prb)) % 2 for m in masks}
    prq = [pr for pr in pari.idealprimedec(L, T[0]) if int(pr[3]) == 2][0] if T else None
    nuq = {m: int(pari.nfeltval(L, elt[m], prq)) % 2 if T else 0 for m in masks}
    out = Counter()
    good_pair = {}
    cyc2, certs = Counter(), Counter()
    fields = []
    dpos = [i for i, pr in enumerate(places) if int(pr[0]) == d]
    for m in masks:
        fld = make_field(en, T, elt[m], cert)
        assert unramified_outside(pari, en, S, elt[m])
        k2 = sum(1 for c in fld["cyc"] if c % 2 == 0)
        cyc2[k2] += 1
        certs[fld["cert"]] += 1
        fields.append((m, fld["cyc"], fld["cert"]))
        for m2 in masks:
            if m2 == m:
                continue
            sym = symbols_at(pari, L, Lpol, elt[m], elt[m2], places)
            glob = int(pari.nfhilbert(L, elt[m], elt[m2]))
            sol = {md: I.norm_solutions(en, T, fld["modes"][md], m2) for md in MODES}
            ex = {md: sol[md] is not None for md in MODES}
            pred = not (nu[m] and nu[m2])
            assert (all(s == 1 for s in sym), glob == 1, ex["full"]) == (pred, pred, pred), (T, m, m2, sym, glob)
            if pred:
                out["symbols all 1"] += 1
            else:
                assert [i for i, s in enumerate(sym) if s == -1] == dpos, (T, m, m2, sym)
                out["symbols -1 at the two places over d only"] += 1
            if ex["full"]:
                al = I.alpha_of(pari, fld["modes"]["full"], sol["full"][0])
                ok, even = I.valid_alpha(en, T, fld["modes"]["full"], al, elt[m2])
                assert ok and even
            out["pairs"] += 1
            out["alpha"] += ex["full"]
            out["no alpha, both nonzero at d"] += not ex["full"]
            out["alpha needs class part"] += ex["full"] and not ex["sunits"]
            out["alpha needs units"] += ex["full"] and not ex["nounits"]
            out["wrong place q predicts wrongly"] += bool(T) and (not (nuq[m] and nuq[m2])) != ex["full"]
            good_pair[(m, m2)] = ex["full"]
    planes = {frozenset((a, b, a ^ b)) for a in masks for b in masks if a < b}
    out["planes"] = len(planes)
    out["planes with a good basis"] = sum(
        1 for pl in planes if any(good_pair[(a, b)] for a in pl for b in pl if a != b))
    return dict(r=r, out=out, cyc2=cyc2, certs=certs, nu=[nu[m] for m in masks], G=G, fields=fields)


def non_selmer(en, T):
    """pairs (ξ, ξ'') with ξ in G_T and ξ'' in H¹(G_S, V) not in G_T: symbols, α, and whether they agree"""
    pari, d, L, Lpol = en.pari, en.d, en.L, en.Lpol
    T = tuple(sorted(T))
    G = en.sel(T, I.sgn(len(T)))
    S = [2, d] + list(T)
    places = [pr for p in S for pr in pari.idealprimedec(L, p)]
    sel = {0} | set(span_masks(G))
    others = [m for m in I.h1_masks(en, T) if m not in sel]
    out = Counter()
    for m in span_masks(G):
        xi = en.element(m, T)
        fld = make_field(en, T, xi, 0)
        for m2 in others:
            xi2 = en.element(m2, T)
            sym = symbols_at(pari, L, Lpol, xi, xi2, places)
            ex = I.norm_solutions(en, T, fld["modes"]["full"], m2) is not None
            assert all(s == 1 for s in sym) == ex == (int(pari.nfhilbert(L, xi, xi2)) == 1)
            out["pairs"] += 1
            out["all symbols 1, α exists"] += ex
            out["some symbol -1, no α"] += not ex
    return out


def base_step(d):
    pari = J.new_pari()
    en = J.Engine(pari, d, [])
    L, Lpol = en.L, en.Lpol
    assert int(pari.bnfcertify(L)) == 1 and not L.bnf_get_cyc()
    assert len(pari.bnrinit(L, [1, [1]], 1)[4][1]) == 0
    r1, r2 = (int(x) for x in L.nf_get_sign())
    p2 = [(int(pr[2]), int(pr[3])) for pr in pari.idealprimedec(L, 2)]
    pd = sorted((int(pr[2]), int(pr[3])) for pr in pari.idealprimedec(L, d))
    assert (r1, r2) == (1, 1) and p2 == [(3, 1)] and pd == [(1, 1), (2, 1)]
    pra, prb = primes_over(pari, L, d)
    pr2 = pari.idealprimedec(L, 2)[0]
    rng = __import__("random").Random(1)
    a4, a6 = en.a4, en.a6
    info = {}
    for name, D in (("D square at d", 1), ("D nonsquare at d", -1)):
        ln = local_image(pari, L, a4, a6, D, d, rng)
        assert len(ln) == 1
        lam = ln[0]
        va, vb = int(pari.nfeltval(L, lam, pra)), int(pari.nfeltval(L, lam, prb))
        sa, sb = int(pari.nfhilbert(L, lam, lam, pra)), int(pari.nfhilbert(L, lam, lam, prb))
        assert vb % 2 == 1 and sa == sb == -1
        info[name] = (va % 2, vb % 2, sa, sb)
    s2 = []
    for name, D in CLASSES.items():
        ln = local_image(pari, L, a4, a6, D, 2, rng)
        assert len(ln) == 1
        s2.append(int(pari.nfhilbert(L, ln[0], ln[0], pr2)))
    assert s2 == [1] * 4
    xi, _ = kummer_class(pari, d, Lpol)
    nuE = int(pari.nfeltval(L, xi, prb)) % 2
    FE = pari.bnfinit(pari.rnfequation(L, pari("x") ** 2 - xi), 1)
    assert int(pari.poldegree(FE.nf_get_pol())) == 6 and not FE.bnf_get_cyc() and int(pari.bnfcertify(FE)) == 1
    lamE = local_image(pari, L, a4, a6, 1, d, rng)[0]
    mutant = [int(pari.nfeltval(L, lamE, pra)) % 2, int(pari.nfeltval(L, lamE, prb)) % 2]
    print(f"base, d = {d}: class group of L, narrow too, trivial, L certified; one real and one complex place; 2 is "
          f"one place "
          f"(e, f) = (3, 1); d = w_a w_b with (e, f) = (2, 1), (1, 1); λ at d, (v_a, v_b parity, (λ, λ)_a, (λ, λ)_b): "
          f"{info}; (λ, λ) at 2 in the four classes of D: {s2}; ν(ξ_E) = {nuE}; L(√ξ_E) has class number 1, "
          f"certified; the line of E at d has parity "
          f"{mutant[0]} at w_a and {mutant[1]} at w_b", flush=True)
    return dict(d=d, nuE=nuE, wa=mutant[0])


def exact_control(d):
    pari = J.new_pari()
    q = inert_primes(pari, d, 60)[0]
    en = J.Engine(pari, d, [q])
    S = [2, d, q]
    xi = pari(-1)
    other = next(p for p in (3, 5, 7, 13) if p not in S)
    bad = pari(-other)
    assert unramified_outside(pari, en, S, xi) and not unramified_outside(pari, en, S, bad)
    print(f"exact, d = {d}: F_ξ/L is unramified outside S for ξ = −1, and for every ξ of the sweeps (asserted there); "
          f"control: ξ = {-other} is ramified at {other}", flush=True)


def work(task):
    fam, d, Ts, cert = task
    t0 = time.time()
    pari = J.new_pari()
    en = J.Engine(pari, d, sorted({q for T in Ts for q in T}))
    en.Lnf = pari.nfinit(en.Lpol)
    res = []
    for T in Ts:
        a = analyse(en, T, cert)
        res.append((T, a))
    return fam, d, res, time.time() - t0


def sets_of(fam, d, a):
    pari = J.new_pari()
    if fam == "255":
        return [()]
    k = {"256": 1, "259": 2, "262": 3}[fam[:3]]
    if fam.endswith("r4"):
        qs = inert_primes(pari, d, a.Q4)
        en = J.Engine(pari, d, qs)
        out = []
        for T in itertools.combinations(qs, k):
            if len(en.sel(T, I.sgn(k))) == 4:
                out.append(T)
                if len(out) == a.r4:
                    break
        return out
    qs = inert_primes(pari, d, a.Q256 if fam == "256" else a.Q)
    return [tuple(c) for c in itertools.combinations(qs, k)]


def sweep(a):
    ctx = get_context("spawn")
    tasks = []
    for fam in a.fams:
        for d in a.d:
            if fam == "255" and d not in (43, 163):
                continue
            sets = sets_of(fam, d, a)
            if fam.endswith("r4"):
                print(f"sets {fam}, d = {d}: first {a.r4} sets with r = 4 among inert q ≤ {a.Q4}: {sets}", flush=True)
            if fam == "256":
                pari = J.new_pari()
                en = J.Engine(pari, d, [q for T in sets for q in T])
                sets = [T for T in sets if len(en.sel(T, 1)) >= 2]
            step = 6 if fam == "256" else 1 if fam.endswith("r4") else 12
            for i in range(0, len(sets), step):
                chunk = sets[i:i + step]
                cert = a.cert_secs if (fam != "256" or max(max(T) for T in chunk) <= a.cert_q) else 0
                tasks.append((fam, d, chunk, cert))
    rows, detail = {}, []
    t0 = time.time()
    with ctx.Pool(a.workers) as pool:
        for fam, d, res, dt in pool.imap_unordered(work, tasks):
            agg = rows.setdefault((fam, d), dict(sets=0, r=Counter(), out=Counter(), cyc2=Counter(), certs=Counter(),
                                                 nuE=Counter()))
            for T, r in res:
                if r["r"] >= 2 and a.detail:
                    detail.append((fam, d, T, r))
                agg["sets"] += 1
                agg["r"][r["r"]] += 1
                if r["r"] >= 2:
                    agg["out"].update(r["out"])
                    agg["cyc2"].update(r["cyc2"])
                    agg["certs"].update(r["certs"])
    for fam, d, T, r in sorted(detail, key=lambda x: (x[0], x[1], x[2])):
        fl = " ".join(f"{m}:{'+'.join(map(str, c)) or '1'}{'*' if ce else '?' if ce is None else '-'}"
                      for m, c, ce in r["fields"])
        o = r["out"]
        print(f"  {fam} d={d} T={list(T)} r={r['r']} ν={''.join(map(str, r['nu']))} pairs {o['pairs']} α {o['alpha']} "
              f"symbols all 1 {o['symbols all 1']}, -1 only over d {o['symbols -1 at the two places over d only']}; "
              f"Cl_S(F_ξ) by class mask (* certified, ? timed out, - not tried): {fl}")
    for (fam, d), g in sorted(rows.items()):
        o = g["out"]
        assert o["pairs"] == o["alpha"] + o["no alpha, both nonzero at d"]
        assert o["planes"] == o["planes with a good basis"]
        print(f"sweep {fam}, d = {d}: {g['sets']} sets, r = {dict(sorted(g['r'].items()))}; "
              f"ordered pairs {o['pairs']}: "
              f"α {o['alpha']}, none {o['no alpha, both nonzero at d']} (both nonzero at d, as predicted at all); "
              f"planes {o['planes']}, with a good basis {o['planes with a good basis']}; dim Cl_S(F_ξ)[2] over the "
              f"fields {dict(sorted(g['cyc2'].items()))}; certified {g['certs'][True]} of "
              f"{sum(g['certs'].values())} ({g['certs'][None]} timed out, {g['certs'][False]} not tried); α needs "
              f"Cl_S[2] elements {o['alpha needs class part']}, units {o['alpha needs units']}; "
              f"the place over q in place of w_b mispredicts {o['wrong place q predicts wrongly']}", flush=True)
    print(f"sweep total {time.time() - t0:.0f} s")


def control_step(a):
    pari = J.new_pari()
    for d in a.d:
        en = J.Engine(pari, d, inert_primes(pari, d, a.Q))
        en.Lnf = pari.nfinit(en.Lpol)
        tot, used = Counter(), []
        for k in (1, 2, 3):
            sets = [T for T in itertools.combinations(en.pool, k) if len(en.sel(T, I.sgn(k))) >= 2]
            for T in sets[:2]:
                tot.update(non_selmer(en, T))
                used.append(T)
        print(f"control, d = {d}: sets {used}; pairs with ξ'' in H¹(G_S, V) not Selmer: {tot['pairs']}; all symbols 1 "
              f"and α exists {tot['all symbols 1, α exists']}; some symbol −1 and no α "
              f"{tot['some symbol -1, no α']}", flush=True)
    even_class_control()


def even_class_control():
    pari = J.new_pari()
    for pol in ("t^2 + 21", "t^2 + 14"):
        L = pari.bnfinit(pari(pol), 1)
        Lnf = pari.nfinit(pari(pol))
        cyc = [int(c) for c in L.bnf_get_cyc()]
        basis = space_basis(pari, L, [2])
        els = [combine(pari, L, basis, c) for c in itertools.product((0, 1), repeat=len(basis)) if any(c)]
        bad = tot = 0
        for xi in els:
            rnf = pari.rnfequation(L, pari("x") ** 2 - xi, 1)
            F = pari.bnfinit(rnf[0], 1)
            R = pari.rnfinit(L, pari("x") ** 2 - xi)
            fb = space_basis(pari, F, [2])
            norms = [pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, combine(pari, F, fb, c))))
                     for c in itertools.product((0, 1), repeat=len(fb))]
            for xi2 in els:
                if int(pari.nfhilbert(L, xi, xi2)) != 1:
                    continue
                tot += 1
                bad += not any(same_class(pari, Lnf, n, xi2) for n in norms)
        assert bad
        print(f"control, class group {cyc}: L = {pol}, S = {{2, ∞}}: {tot} pairs of L(S, 2) with every symbol 1, "
              f"of which {bad} have no α", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--steps", nargs="*", default=["base", "exact", "sweep", "control"])
    ap.add_argument("--fams", nargs="*", default=["255", "256", "259", "262"])
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--Q256", type=int, default=2000)
    ap.add_argument("--Q", type=int, default=60)
    ap.add_argument("--Q4", type=int, default=400)
    ap.add_argument("--r4", type=int, default=2)
    ap.add_argument("--cert-secs", dest="cert_secs", type=int, default=20)
    ap.add_argument("--cert-q", dest="cert_q", type=int, default=300)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--no-detail", dest="detail", action="store_false")
    a = ap.parse_args()
    t0 = time.time()
    if "base" in a.steps:
        for d in a.d:
            base_step(d)
    if "exact" in a.steps:
        for d in a.d:
            exact_control(d)
    if "sweep" in a.steps:
        sweep(a)
    if "control" in a.steps:
        control_step(a)
    print(f"total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
