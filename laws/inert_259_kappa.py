"""Law B of (259): c ↦ M_c is affine in the class, from the Cassels–Tate pairing and the CM isogeny of degree d.

Notation of inert_259.py and of proofs/inert-259.md (the proof of Theorem B). A class of the family is c = (n mod 8,
(−n/q1), (−n/q2)) with the coordinates x = (x₁, x₂, x₃, x₄) = ([n ≡ 3 mod 4], [n ≡ ±3 mod 8], [(−n/q1) = −1],
[(−n/q2) = −1]). M_c(i, j) = ⟨ξ_i, ξ_j⟩_D + Σ_{p | n} N_p(i, j) for D in the class (Theorem A). The proof of Theorem B
needs, at each pair, these finite facts and this data:

  hyp     the hypotheses of the two claims: 2 inert in L (V^{G_2} = 0), L has one real place (V^{G_∞} = 0), d ≡ 3 mod 8
          (O_K/2 = F_4, −d ≡ 5 mod 8), q1 and q2 inert in K ((−d/q) = −1), every Selmer class has even valuation at the
          degree-1 prime of L over q1 and q2 (so ψ ∪ ξ = 0 in H²(Q_q, V) for ψ unramified), and D ↦ −dD takes the class
          x to x + (0, 1, 1, 1) (n ↦ −d n).
  fit     one alternating M_c per class with rank(M_c + Σ N_p) = s at all twists of the class (claim: Theorem A).
  claim 1 every entry of M_c is f(n mod 8) + g1(−n/q1) + g2(−n/q2) + const, as a sum of local terms at 2, q1, q2.
  claim 2 every entry is affine in x: f(5u) + f(u) is constant, and g1, g2 are on two points.
  five    the five classes x = 0, e₁, e₂, e₃, e₄ give A, b₁..b₄ of every entry; the other eleven M_c are predicted
          from them, and rank(M_pred + Σ N_p) = s is checked at every twist of those eleven classes.
  law     with the linear part moved into N'_p, rank(M + Σ N'_p) = s at every twist (Law B).
controls: one failing mutant per step (hyp: five changed inputs; claim 1: one class value flipped; claim 2: f(1)
flipped, which stays separable; five: one base matrix flipped; law: M flipped, N_p dropped).

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_259_kappa.py [--d 11 ...] [--workers 3]
       [--nmax 4000]
"""

import argparse
import itertools
import time
from collections import Counter
from multiprocessing import get_context

import inert_258 as I
import inert_259 as P
from inert_256_fit import setup
from sympy import factorint

DS = P.DS
GROUPS = ((0, 1), (2,), (3,))


def kron(a, q):
    return P.kron(a, q)


def coords_of(n, q1, q2):
    return (int(n % 4 == 3), int(n % 8 in (3, 5)), int(kron(-n, q1) < 0), int(kron(-n, q2) < 0))


def two_inert(pol, pari):
    return len(pari.factormod(pol, 2)[0]) == 1 and int(pari.poldegree(pari.factormod(pol, 2)[0][0])) == 3


def one_real(pol, pari):
    return int(pari.poldisc(pol)) < 0


def inert_in_K(d, q):
    return kron(-d, q) == -1


def even_at_deg1(pari, Lnf, x, q):
    pr = next(p for p in pari.idealprimedec(Lnf, q) if int(p[2]) == 1 and int(p[3]) == 1)
    return int(pari.nfeltval(Lnf, x, pr)) % 2 == 0


def class_shift(d, q1, q2, sign=-1):
    """the coordinates of n and of n* = sign·d·n differ by this vector, for 200 integers n coprime to 2 d q1 q2"""
    out = set()
    for n in range(1, 400, 2):
        if n % d and n % q1 and n % q2:
            a = coords_of(n, q1, q2)
            b = coords_of(sign * d * n, q1, q2)
            out.add(tuple(x ^ y for x, y in zip(a, b)))
    return out


def hypotheses(pari, d, Lpol, Lnf, xs, q1, q2, mutant=None):
    """the list of failed hypotheses; mutant names one changed input"""
    pol = pari("t^3 + t") if mutant == "2 split in L" else Lpol
    pol2 = pari("t^3 - 3*t + 1") if mutant == "three real places" else Lpol
    dd = 7 if mutant == "d = 7" else d
    qs = [q for q in (q1, q2)]
    if mutant == "q split in K":
        qs = [next(p for p in (3, 5, 7, 11, 13, 17, 19, 23) if kron(-d, p) == 1), q2]
    xl = list(xs)
    if mutant == "odd valuation":
        xl = [pari("t") * 0 + int(next(p for p in (q1, q2))), *xs[1:]]
    sign = 1 if mutant == "n* = d n" else -1
    bad = []
    if not two_inert(pol, pari):
        bad.append("2")
    if not one_real(pol2, pari):
        bad.append("inf")
    if dd % 8 != 3:
        bad.append("d")
    if not all(inert_in_K(d, q) for q in qs):
        bad.append("q")
    if not all(even_at_deg1(pari, Lnf, x, q) for x in xl for q in (q1, q2)):
        bad.append("val")
    if class_shift(d, q1, q2, sign) != {(0, 1, 1, 1)}:
        bad.append("class")
    return bad


def is_sum(h, groups=GROUPS):
    """h: dict x ↦ bit on {0,1}⁴ is f(x₁, x₂) + g(x₃) + k(x₄): every mixed second difference vanishes"""
    pts = list(h)
    for ga, gb in itertools.combinations(groups, 2):
        for x in pts:
            for ya in pts:
                for yb in pts:
                    xa = list(x)
                    xb = list(x)
                    xab = list(x)
                    for k in ga:
                        xa[k] = ya[k]
                        xab[k] = ya[k]
                    for k in gb:
                        xb[k] = yb[k]
                        xab[k] = yb[k]
                    if (h[x] + h[tuple(xa)] + h[tuple(xb)] + h[tuple(xab)]) % 2:
                        return False
    return True


def affine_form(h):
    """(A, b) from the five base classes"""
    zero = (0, 0, 0, 0)
    base = [zero] + [tuple(int(i == k) for i in range(4)) for k in range(4)]
    return h[zero], tuple(h[e] ^ h[zero] for e in base[1:])


def is_affine(h):
    A, b = affine_form(h)
    return all((A + sum(bi * xi for bi, xi in zip(b, x))) % 2 == v for x, v in h.items())


def rank_law(data, prs, vecs, M, r):
    """the number of twists of data with rank(M + Σ_{p | n} N_p) ≠ s"""
    bad = 0
    for n, s in data.items():
        X = dict(M)
        for p in factorint(n):
            for pr in prs:
                X[pr] ^= vecs[pr][p]
        bad += P.alt_rank(X, r) != s
    return bad


def predicted(Mc_by_x, prs):
    """M_c of every class from the five base classes"""
    out = {}
    for x in itertools.product((0, 1), repeat=4):
        M = {}
        for pr in prs:
            h = {e: Mc_by_x[e][pr] for e in Mc_by_x}
            A = h[(0, 0, 0, 0)]
            M[pr] = (A + sum((h[tuple(int(i == k) for i in range(4))] ^ A) * x[k] for k in range(4))) % 2
        out[x] = M
    return out


def run_pair(pari, pool, d, a4, a6, Lpol, Lnf, L0, ns, q1, q2, r, tag):
    t0 = time.time()
    f = {n: I.fund(q1 * q2 * n) for n in ns}
    got, fb = I.ranks(pool, set(f.values()))
    data = {n: got[f[n]][2] for n in ns}
    assert all(got[f[n]][1] + got[f[n]][2] == r for n in ns)

    def label(n):
        return (n % 8, kron(-n, q1), kron(-n, q2))

    def coord(c):
        return (int(c[0] % 4 == 3), int(c[0] in (3, 5)), int(c[1] < 0), int(c[2] < 0))

    def delta(p):
        return tuple(x ^ y for x, y in zip(coord(label(p)), coord(label(1))))

    res = P.law_family(pari, d, Lpol, Lnf, L0, a4, a6, data, label, coord, delta, [q1, q2], r, P.random.Random(1), -1, [1])
    prs = sorted(res["M"])
    raw = res["raw"]
    Mc = res["Mc"]
    byx = {coord(c): Mc[c] for c in Mc}
    assert len(byx) == 16 and res["multi"] == 0
    hyp = hypotheses(pari, d, Lpol, Lnf, res["xs"], q1, q2)
    hyp_mut = {m: hypotheses(pari, d, Lpol, Lnf, res["xs"], q1, q2, m) for m in
               ("2 split in L", "three real places", "d = 7", "q split in K", "odd valuation", "n* = d n")}
    sep = sum(is_sum({x: byx[x][pr] for x in byx}) for pr in prs)
    aff = sum(is_affine({x: byx[x][pr] for x in byx}) for pr in prs)
    pred = predicted({e: byx[e] for e in (tuple(int(i == k) for i in range(4)) for k in range(4))} | {(0,) * 4: byx[(0,) * 4]},
                     prs)
    five_ok = all(pred[x] == byx[x] for x in byx)
    cls = {}
    for n in data:
        cls.setdefault(coords_of(n, q1, q2), {})[n] = data[n]
    base = {(0, 0, 0, 0)} | {tuple(int(i == k) for i in range(4)) for k in range(4)}
    other = {n: s for x, dd in cls.items() if x not in base for n, s in dd.items()}
    law_other = sum(rank_law({n: s for n, s in cls[x].items()}, prs, raw, pred[x], r) for x in cls if x not in base)
    law_B = P.check_law(data, res["vecs"], res["M"], r)
    m_sep = dict(byx[(1, 1, 1, 1)])
    h = {x: byx[x][prs[0]] for x in byx}
    h1 = dict(h)
    h1[(1, 1, 1, 1)] ^= 1
    h2 = {x: v ^ int(x[:2] == (0, 0)) for x, v in h.items()}
    bb = {e: dict(byx[e]) for e in pred if e in base}
    bb[(1, 0, 0, 0)][prs[0]] ^= 1
    pm = predicted(bb, prs)
    m_five = sum(rank_law(cls[x], prs, raw, pm[x], r) for x in cls if x not in base)
    m_flip = P.check_law(data, res["vecs"], {pr: v ^ 1 for pr, v in res["M"].items()}, r)
    m_drop = sum(P.alt_rank(res["M"], r) != s for s in data.values())
    ctrl = dict(hyp=all(hyp_mut[m] for m in hyp_mut), claim1=not is_sum(h1), claim2=is_sum(h2) and not is_affine(h2),
                five=m_five > 0, law_flip=m_flip > 0, law_drop=m_drop > 0)
    nent = len(prs)
    print(f"  {tag} d = {d}, q = ({q1}, {q2}): r = {r}, {len(data)} twists, hypotheses failed {hyp}; entries separable "
          f"(claim 1) {sep} of {nent}, affine (claim 2) {aff} of {nent}; the other 11 M_c predicted from the five base "
          f"classes: {five_ok}, law at their {len(other)} twists, failures {law_other}; Law B at all {len(data)}, "
          f"failures {law_B}; controls fail: {ctrl}; ellrank direct {fb}; {time.time() - t0:.0f} s", flush=True)
    assert not hyp and sep == aff == nent and five_ok and law_other == 0 and law_B == 0 and all(ctrl.values())
    del m_sep
    return dict(twists=len(data), other=len(other), ent=nent, ctrl=ctrl, fb=fb)


def pair_section(d, workers, nmax, t0, tot):
    I.init(d, 2 * 10 ** 9)
    pari = I._st["pari"]
    pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    Lnf = pari.nfinit(Lpol)
    L0 = pari.bnfinit(Lpol, 1)
    dev, fresh = P.pick_pairs(pari, d, 300)
    nss = {2: P.family_ns(pari, E, d, nmax), 4: P.family_ns(pari, E, d, 2 * nmax)}
    with get_context("spawn").Pool(workers, initializer=I.init, initargs=(d, 7 * 10 ** 8)) as pool:
        for tag, lst in (("dev", dev), ("fresh", fresh)):
            for _, x, y, r, v, c in lst:
                R = run_pair(pari, pool, d, a4, a6, Lpol, Lnf, L0, nss[r], x, y, r, tag)
                tot["pairs"] += 1
                tot["twists"] += R["twists"]
                tot["other"] += R["other"]
                tot["entries"] += R["ent"]
                tot["fb"] += R["fb"]
                for k, v in R["ctrl"].items():
                    tot[k] += v
    print(f"d = {d} pairs done, {time.time() - t0:.0f} s", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--nmax", type=int, default=4000)
    a = ap.parse_args()
    t0 = time.time()
    tot = Counter()
    for d in a.d:
        pair_section(d, a.workers, a.nmax, t0, tot)
    print(f"total: {tot['pairs']} pairs, {tot['entries']} entries, {tot['twists']} twists, of which {tot['other']} in "
          f"the eleven predicted classes; ellrank direct at {tot['fb']}; controls failing at "
          f"{ {k: tot[k] for k in ('hyp', 'claim1', 'claim2', 'five', 'law_flip', 'law_drop')} } of {tot['pairs']} "
          f"pairs; {time.time() - t0:.0f} s")
    assert all(tot[k] == tot["pairs"] for k in ("hyp", "claim1", "claim2", "five", "law_flip", "law_drop"))


if __name__ == "__main__":
    main()
