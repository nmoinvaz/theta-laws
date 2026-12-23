"""Ш¹ of the Selmer sets of (255) to (261): Ш¹_S(V) = Ш¹_S(Z/2) = 0 for every S = {2, d} ∪ T, T any finite set of
primes, at the five d of (190).

Let d = 11, 19, 43, 67, 163, E the curve of conductor d² with CM by O_K, K = Q(√−d), L = Q(E[2]) and V = E[2]. For a
set S of primes, H¹(G_S, V) is the group of classes of L(S, 2) with square norm, and Ш¹_S(V) is the subgroup of
classes trivial at every place of S and at ∞.

  base     L has trivial class group, certified, and W = H¹(G_{2,d}, V) has 3 nonzero classes; none is trivial at 2, d
           and ∞; no Q(√u) with u ≠ 1 in ⟨−1, 2, d⟩ is split at 2, d and ∞ (d ≡ 3 mod 8, so Q(√d) is ramified at
           2). So Ш¹_{2,d}(V) = Ш¹_{2,d}(Z/2) = 0.
  every T  a class of H¹(G_{S ∪ T}, V) trivial at q ∈ T is unramified at q, and V is unramified at q, so by
           inflation and restriction it comes from H¹(G_S, V); a class trivial at every place of S ∪ T and ∞ thus lies
           in Ш¹_S(V). So Ш¹_{2,d,T}(V) = 0 for every T, and the same for Z/2. The script checks the case T = {q}
           directly at every q ≤ 60 other than 2 and d.
  control  the test of local triviality passes the squares of the classes, and with the condition at 2 dropped a
           class of W passes at d = 19, 43 and 163.

usage: cd laws && uv run --with numpy --with sympy --with cypari2 python inert_sha1.py [--Q 60]
"""
import argparse
import itertools
import time

import cypari2

from inert_255_proof import loc_sq
from inert_256_fit import h1_classes, setup

DS = (11, 19, 43, 67, 163)


def h1_of(pari, L, Lpol, S):
    """the nonzero classes of L(S, 2) with square norm, for the certified bnf L"""
    P = [pr for p in S for pr in pari.idealprimedec(L, p)]
    gens = [pari.lift(pari.nfbasistoalg(L, u)) for u in pari.bnfsunit(L, P)[0]]
    gens += [pari.lift(pari.nfbasistoalg(L, u)) for u in L.bnf_get_fu()] + [pari.lift(L.bnf_get_tu()[1])]
    out = []
    for r in range(1, len(gens) + 1):
        for sub in itertools.combinations(gens, r):
            u = pari(1)
            for x in sub:
                u = pari.lift(pari.Mod(u * x, Lpol))
            if int(pari.issquare(pari.norm(pari.Mod(u, Lpol)))):
                out.append(u)
    return out


def trivial(pari, L, classes, places):
    return [u for u in classes if all(loc_sq(pari, L, u, v) for v in places)]


def split_quadratic(pari, primes):
    """u > 0 in ⟨−1, 2, primes⟩, u ≠ 1, with Q(√u) split at every prime of the list"""
    out = []
    for mask in range(1, 1 << len(primes)):
        u = 1
        for i, p in enumerate(primes):
            if mask >> i & 1:
                u *= p
        if all(int(pari.issquare(pari(u) + pari(f"O({p}^12)"))) for p in primes):
            out.append(u)
    return out


def base_step(pari, d):
    E, a4, a6, Lpol = setup(pari, d)
    L, _, W = h1_classes(pari, Lpol, (2, d))
    triv = trivial(pari, L, W, (2, d, 0))
    split = split_quadratic(pari, [2, d])
    sq = trivial(pari, L, [pari.lift(pari.Mod(u * u, Lpol)) for u in W], (2, d, 0))
    loose = trivial(pari, L, W, (d, 0))
    assert len(W) == 3 and not triv and not split and len(sq) == 3
    assert bool(loose) == (d in (19, 43, 163))
    print(f"base, d = {d}: class group of L trivial and certified; W = H¹(G_{{2,{d}}}, V) has {len(W)} nonzero "
          f"classes, trivial at 2, {d} and ∞: {len(triv)}; quadratic fields split at 2, {d} and ∞: {len(split)}; so "
          f"Ш¹_{{2,{d}}}(V) = Ш¹_{{2,{d}}}(Z/2) = 0; controls: squares of the classes pass {len(sq)} of {len(W)}, "
          f"trivial at {d} and ∞ only {len(loose)}", flush=True)
    return L, Lpol


def every_q_step(pari, d, L, Lpol, Q):
    qs = [int(q) for q in pari.primes([3, Q]) if int(q) != d]
    bad = []
    for q in qs:
        H = h1_of(pari, L, Lpol, (2, d, q))
        if trivial(pari, L, H, (2, d, q, 0)) or split_quadratic(pari, [2, d, q]):
            bad.append(q)
    assert not bad
    print(f"every T, d = {d}: Ш¹_{{2,{d},q}}(V) = Ш¹_{{2,{d},q}}(Z/2) = 0 directly at all {len(qs)} odd q ≤ {Q}, "
          f"q ≠ {d}, as the reduction to {{2, {d}}} gives; exceptions {bad}", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--Q", type=int, default=60)
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    t0 = time.time()
    for d in a.d:
        L, Lpol = base_step(pari, d)
        every_q_step(pari, d, L, Lpol, a.Q)
    print(f"total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
