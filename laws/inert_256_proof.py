"""The finite steps of the proof of (256) at (d, q) = (11, 13), (19, 13), (43, 19), (67, 11), (163, 5), in work/proof_256.md.

Let −m run over the fundamental discriminants with m = q n or 4 q n, n odd and squarefree, every prime of n in the cell of
(255) (split in K, a_p odd, p ∤ dq), D = −m, E^(D) the twist, L = Q(E[2]) = Q(θ), V = E[2], S = {2, d, q}, and 𝒮 the primes at
which P_{d,q} mod p is two sextics. The claim: Sel_2(E^(D)) ≅ (Z/2)², and the Cassels–Tate pairing on it is nondegenerate
exactly where κ + #{p | n : p ∈ 𝒮} is odd, κ = 0 at d = 163 and 1 elsewhere. The steps:

  classes  D is negative, a square at d and a nonsquare unit times q at q: it takes four classes at 2 (m ≡ 3, 7 mod 8,
           m = 4n' with n' ≡ 1, 5 mod 8) and two at q ((−n/q) = ±1): eight classes. Every odd p | n is inert in L.
  selmer   L(S, 2) with square norm, the class group of L certified, and the local images at 2, d and q in all eight
           classes, sampled to their full dimension dim E(Q_v)[2] + [v = 2]: the same 2-dimensional group of classes in
           each. No class of L(S, 2) with square norm is trivial at 2, d, q and ∞, and no u ≠ 1 in ⟨−1, 2, d, q⟩ with
           Q(√u) split there: Ш¹_S(V) = Ш¹_S(Z/2) = 0.
  group    on Γ₀ = (V ⊕ V) ⋊ S₃ the 2-cocycle ξ₁ ∪ ξ₂ equals the transfer of y₁ ∪ y₂, and is no coboundary on Γ₀.
  alpha    ξ₁ is the Selmer class with L(√ξ₁) a subfield of Q[y]/(P_{d,q}), F = L(√ξ₁), and α the discriminant of a
           quadratic factor of P_{d,q} over F: F(√α) ≅ Q[y]/(P_{d,q}), N_{F/L}(α) is a Selmer class other than ξ₁,
           F(√α)/F is unramified outside S, and no prime of the index of P_{d,q} is inert in L.
  base     s of ellrank at the least m of each of the eight classes against the count: κ comes out the same.
  check    s = 2 exactly where κ + count is odd, and the 2-Selmer rank is 2, at every twist of the family with m ≤ X.
controls: ξ₁ ∪ ξ₂ is no coboundary on Γ₀; the Selmer group is not inside L({2, d}, 2), so the proof of (255) with
S = {2, d} does not carry over; another Selmer class as ξ₁ gives a field that is not inside Q[y]/(P_{d,q}); P + 1 has
no quadratic factor over F; the other κ fails at the eight base cases.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_256_proof.py [--pairs 11:13 ...] [--X 500000]
"""

import argparse
import itertools
import random
import time
from collections import Counter

import cypari2

from inert_255_proof import group_step, in_span, loc_sq
from inert_256_fit import (KAPPA, PAIRS, P_DQ, conductor, family, h1_classes, law, pattern, point_classes, ranks,
                           same_class, setup, two_class)


def inert_in_l(pari, Lnf, p):
    return [(int(pr[2]), int(pr[3])) for pr in pari.idealprimedec(Lnf, p)] == [(1, 3)]


def eight_classes(pari, d, q, fam):
    """the least m of the family in each class (class at 2, (−n/q))"""
    out = {}
    for m in sorted(fam):
        out.setdefault((two_class(m), int(pari.kronecker(-fam[m], q))), m)
    return out


def local_image(pari, L, a4, a6, D, v, rng):
    """a basis of the image of E^(D)(Q_v)/2 in ⊕_{w | v} L_w^×/□, E^(D): y² = x³ + a4 D² x + a6 D³, roots Dθ"""
    f = pari(f"x^3 + ({a4 * D * D})*x + ({a6 * D ** 3})")
    roots = sum(1 for pr in pari.idealprimedec(L, v) if int(pr[2]) == 1 and int(pr[3]) == 1)
    want = {0: 0, 1: 1, 3: 2}[roots] + (1 if v == 2 else 0)
    gens = []
    for _ in range(400000):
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
    assert len(gens) == want, (v, D, len(gens), want)
    return gens


def selmer_step(pari, d, q, a4, a6, Lpol, reps):
    L, gens, sel = h1_classes(pari, Lpol, (2, d, q))
    Lnf = pari.nfinit(Lpol)
    cert = int(pari.bnfcertify(L))
    triv = [i for i, u in enumerate(sel) if all(loc_sq(pari, L, u, v) for v in (2, d, q, 0))]
    split = []
    for r in range(1, 5):
        for sub in itertools.combinations((-1, 2, d, q), r):
            u = 1
            for x in sub:
                u *= x
            if u > 0 and all(int(pari.issquare(pari(u) + pari(f"O({v}^10)"))) for v in (2, d, q)):
                split.append(u)
    print(f"selmer, d = {d}, q = {q}: L(S, 2) has rank {len(gens)} (class group {L.bnf_get_cyc()}, certified: "
          f"{bool(cert)}); {len(sel)} nonzero classes with square norm; trivial at 2, {d}, {q} and ∞: {len(triv)}; "
          f"quadratic fields unramified outside S and split at 2, {d}, {q} and ∞: {len(split)}", flush=True)
    assert cert == 1 and len(sel) == 7 and not triv and not split
    rng = random.Random(1)
    groups = {}
    for key, m in sorted(reps.items(), key=str):
        W = {v: local_image(pari, L, a4, a6, -m, v, rng) for v in (2, d, q)}
        S = [i for i, u in enumerate(sel) if loc_sq(pari, L, u, 0) and all(in_span(pari, L, W[v], u, v) for v in W)]
        groups[key] = S
        print(f"  class {key[0][0]} ≡ {key[0][1]} (mod 8), (−n/q) = {key[1]:2d}, m = {m}: local images of dimension "
              f"{len(W[2])}, {len(W[d])}, {len(W[q])} at 2, {d}, {q}; the Selmer group has {len(S)} nonzero classes, "
              f"indices {S}", flush=True)
    first = next(iter(groups.values()))
    assert len(first) == 3 and all(g == first for g in groups.values())
    assert len({u for u in range(len(sel))} - set(first)) == 4
    return L, Lnf, sel, first


def alpha_step(pari, d, q, L, Lnf, sel, selmer):
    """ξ₁, F, α, and the checks of Step 6"""
    P = pari(P_DQ[(d, q)])
    subs = [s[0] for s in pari.nfsubfields(P, 6)]
    emb = {}
    for i in selmer:
        rnf = pari.rnfequation(L, pari("x") ** 2 - sel[i], 1)
        emb[i] = any(pari.nfisisom(pari.polredabs(rnf[0]), s) for s in subs)
    inside = [i for i in selmer if emb[i]]
    assert len(inside) == 1
    i1 = inside[0]
    xi1 = sel[i1]
    rnf = pari.rnfequation(L, pari("x") ** 2 - xi1, 1)
    F = pari.bnfinit(rnf[0], 1)
    Py = pari.subst(P, "x", "y")
    Fw = pari.nfinit(pari.subst(F.nf_get_pol(), "x", "w"))
    fac = pari.nffactor(Fw, Py)
    quad = [pari.lift(f) for f in fac[0] if int(pari.poldegree(f)) == 2]
    degs = sorted(int(pari.poldegree(f)) for f in fac[0])
    assert quad
    f2 = quad[0]
    a1, b0 = pari.polcoeff(f2, 1, "y"), pari.polcoeff(f2, 0, "y")
    alpha = pari.subst(pari.lift(pari.Mod(a1 * a1 - 4 * b0, Fw.nf_get_pol())), "w", "x")
    nm, primes, real, pol = conductor(pari, F, alpha)
    same = bool(pari.nfisisom(pol, P))
    R = pari.rnfinit(L, pari("x") ** 2 - xi1)
    na = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, alpha)))
    which = [i for i in selmer if same_class(pari, Lnf, na, sel[i])]
    disc, fd = pari.poldisc(P), pari.nfdisc(P)
    ramified = [int(p) for p in pari.factor(fd)[0]]
    index = [int(p) for p in pari.factor(disc)[0] if (pari.valuation(disc, p) - pari.valuation(fd, p)) > 0]
    inert = [p for p in index if p % 2 and inert_in_l(pari, Lnf, p)]
    bad = [i for i in selmer if i != i1 and not emb[i]]
    wrong = pari.nffactor(Fw, pari.subst(P + 1, "x", "y"))[0]
    print(f"alpha, d = {d}, q = {q}: ξ₁ is class {i1} of H¹(G_S, V), the only Selmer class with L(√ξ₁) inside Q[y]/(P); "
          f"P over F has factors of degrees {degs}; F(√α)/F has conductor of norm {nm}, primes {primes}, real places "
          f"{real}; Q[y]/(P) ≅ F(√α): {same}; N_{{F/L}}(α) is class {which}; primes ramified in Q[y]/(P): {ramified}; "
          f"primes of the index of P: {index}, inert in L: {inert}", flush=True)
    print(f"control, d = {d}, q = {q}: the other Selmer classes as ξ₁ give fields inside Q[y]/(P): "
          f"{[emb[i] for i in selmer if i != i1]}; P + 1 has {len([f for f in wrong if int(pari.poldegree(f)) == 2])} "
          f"quadratic factors over F", flush=True)
    assert same and which and which[0] != i1 and len(which) == 1 and set(primes) <= {2, d, q}
    assert set(ramified) <= {2, d, q} and not inert and not any(emb[i] for i in selmer if i != i1)
    assert not [f for f in wrong if int(pari.poldegree(f)) == 2]
    return P, i1


def sel_control(pari, d, q, Lpol, sel, selmer):
    """the Selmer group against H¹(G_{2,d}, V): the proof of (255) at S = {2, d} does not apply"""
    Lnf = pari.nfinit(Lpol)
    _, _, small = h1_classes(pari, Lpol, (2, d))
    inside = [i for i in selmer if any(same_class(pari, Lnf, sel[i], u) for u in small)]
    print(f"control, d = {d}, q = {q}: {len(small)} nonzero classes in H¹(G_{{2,{d}}}, V), {len(inside)} of the 3 Selmer "
          f"classes among them", flush=True)
    assert len(inside) < 3


def base_step(pari, d, q, E, P, reps, fam, kappa):
    er = pari.ellrankinit(E)
    ks = []
    assert len(reps) == 8
    for key, m in sorted(reps.items(), key=str):
        n = fam[m]
        k = sum(pattern(pari, P, int(p)) == [6, 6] for p in pari.factor(n)[0])
        r = pari.ellrank([er, pari.ellinit(pari.elltwist(E, -m))])
        r1, r2, s = int(r[0]), int(r[1]), int(r[2])
        t = int(s == 2)
        ks.append((t + k) % 2)
        print(f"base, d = {d}, q = {q}, class {key[0][0]} ≡ {key[0][1]} (mod 8), (−n/q) = {key[1]:2d}: m = {m}, ellrank "
              f"[{r1}, {r2}, {s}], count {k}, t = {t}, κ = t + count = {ks[-1]}", flush=True)
        assert r2 + s == 2 and (r1 == 0 or s == 0)
    assert len(set(ks)) == 1 and ks[0] == kappa
    print(f"control, d = {d}, q = {q}: with κ = {1 - kappa} the eight base cases fail at {sum(k != 1 - kappa for k in ks)}",
          flush=True)
    assert all(k != 1 - kappa for k in ks)


def arithmetic(pari, d, q, Lpol, fam, cell):
    """every m: d ∤ m, 8 ∤ m, (−m/d) = 1, q ∥ m; every cell prime inert in L"""
    assert all(m % d and m % 8 and int(pari.kronecker(-m, d)) == 1 and m % q == 0 and (m // q) % q for m in fam)
    Lnf = pari.nfinit(Lpol)
    bad = [p for p in cell if not inert_in_l(pari, Lnf, p)]
    print(f"classes, d = {d}, q = {q}: {len(fam)} twists; −m is a square at {d} and q ∥ m at all; every one of the "
          f"{len(cell)} cell primes to {max(cell)} is inert in L: {not bad}", flush=True)
    assert not bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pairs", nargs="*", default=[f"{d}:{q}" for d, q in PAIRS])
    ap.add_argument("--X", type=int, default=500000)
    ap.add_argument("--workers", type=int, default=4)
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10 ** 9)
    group_step()
    for pair in a.pairs:
        d, q = map(int, pair.split(":"))
        t0 = time.time()
        E, a4, a6, Lpol = setup(pari, d)
        fam, cell = family(pari, E, d, q, a.X)
        arithmetic(pari, d, q, Lpol, fam, cell)
        reps = eight_classes(pari, d, q, fam)
        assert len(reps) == 8
        pari.setrand(1)
        L, Lnf, sel, selmer = selmer_step(pari, d, q, a4, a6, Lpol, reps)
        sel_control(pari, d, q, Lpol, sel, selmer)
        P, i1 = alpha_step(pari, d, q, L, Lnf, sel, selmer)
        base_step(pari, d, q, E, P, reps, fam, KAPPA[d])
        res = ranks(d, list(fam), a.workers)
        tab = law(pari, dict(fam=fam, cell=cell, res=res), P, KAPPA[d])
        bad = sum(v for (kind, inrange, ok), v in tab.items() if not ok)
        by = Counter()
        for m, (r1, r2, s) in res.items():
            by[(two_class(m), s)] += 1
        print(f"check, d = {d}, q = {q}: {len(res)} twists with m ≤ {a.X}, {time.time() - t0:.0f} s; 2-Selmer rank "
              f"r₂ + s = 2 at all; s = 2 exactly where κ + count is odd: {not bad}; s = 2 at "
              f"{sum(v for (c, s), v in by.items() if s == 2)} twists", flush=True)
        assert not bad


if __name__ == "__main__":
    main()
