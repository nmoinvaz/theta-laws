"""Law (260): the 2-Selmer group of the twists by −8n at the five d of (190), and its 4-part at d = 19.

For d = 11, 19, 43, 67, 163, K = Q(√−d), E the curve of conductor d² with CM by O_K, L = Q(E[2]), V = E[2]. The family
is D = −8n, n odd and squarefree with every prime inert in L. D is a square at d, as (2/d) = −1, and 2 ∈ S already,
so Sel_2(E^(D)) lies in W = H¹(G_{2,d}, V), cut out by the lines at 2 and d. The claim, proved in proofs/inert-260.md:
Sel_2(E^(D)) is W at d = 19 and 0 at the other four d, for every n. The steps:

  group    for one n in each class mod 8 (a product of cell primes), the classes of W in the image of E^(−2n)(Q_2)/2
           at 2 and of E(Q_d)/2 at d: all 3 at d = 19 in all four classes, none at the other d.
  check    ellrank at every m = 8n ≤ 10^5 of the family: r₂ + s = 2 at d = 19 and 0 at the other d.
  law      at d = 19, the 4-part as in (259), with S = {2, d} and the four classes n mod 8: in each class one value M_c
           with [s = 2] = M_c + #{p | n : p ∈ 𝒮}, the same M in all four, and the law at every twist.
  bsd      at every m = 8n ≤ T, PARI's BSD quotient: at d = 11, 43, 67, 163, L(E^(D), 1) ≠ 0, #Ш odd and
           √(dm) L/Ω = 4 #Ш, Ω the real period of E; at d = 19, the control, L = 0 or #Ш even.
controls: the law at d = 19 with one symbol changed and with κ + 1.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_260.py [--workers 3] [--T 20000]
"""

import argparse
import random
import time
from multiprocessing import get_context

import cypari2
import numpy as np

import inert_258 as I
from inert_255_proof import in_span
from inert_256_fit import cell_prime_table, h1_classes, local_image, setup
from inert_259 import additive, check_law, class_constancy, family_ns, kron, law_family
from inert_sha import sieve

DS = (11, 19, 43, 67, 163)


def group_step(pari):
    rows, d2s19 = {}, None
    for d in DS:
        E, a4, a6, Lpol = setup(pari, d)
        L, gens, W = h1_classes(pari, Lpol, (2, d))
        rng = random.Random(1)
        ld = local_image(pari, L, a4, a6, 1, d, rng)
        _, cell = cell_prime_table(pari, E, d, 200)
        cl = sorted(cell)
        prods = sorted({1} | set(cl) | {x * y for x in cl for y in cl if x < y})
        out, ds = [], []
        for res in (1, 3, 5, 7):
            n = next(k for k in prods if k % 8 == res)
            D = -2 * n
            assert kron(D, d) == 1
            l2 = local_image(pari, L, a4, a6, D, 2, rng)
            out.append(sum(1 for u in W if in_span(pari, L, l2, u, 2) and in_span(pari, L, ld, u, d)))
            ds.append(D)
        rows[d] = out
        if d == 19:
            d2s19 = ds
        print(f"group, d = {d}: D = −8n is a square at d; W has {len(W)} nonzero classes, of which in the lines at 2 "
              f"and d, for n ≡ 1, 3, 5, 7 (mod 8): {out}, so Sel_2 has rank {[(c + 1).bit_length() - 1 for c in out]}",
              flush=True)
    assert rows[19] == [3, 3, 3, 3] and all(v == [0, 0, 0, 0] for d, v in rows.items() if d != 19)
    return d2s19


def check_step(pari, workers):
    data19 = None
    for d in DS:
        E, a4, a6, Lpol = setup(pari, d)
        ns = family_ns(pari, E, d, 12500)
        with get_context("spawn").Pool(workers, initializer=I.init, initargs=(d, 7 * 10 ** 8)) as pool:
            got, fb = I.ranks(pool, [8 * n for n in ns if 8 * n <= 10 ** 5])
        ranks = {r1 + s for m, (r0, r1, s) in got.items()}
        print(f"check, d = {d}: {len(got)} twists m = 8n ≤ 10^5, r₂ + s takes the values {sorted(ranks)}; "
              f"ellrank fallbacks {fb} of {len(got)}", flush=True)
        assert ranks == ({2} if d == 19 else {0})
        if d == 19:
            data19 = {n: got[8 * n][2] for n in ns if 8 * n <= 10 ** 5}
    return data19


def law_step(pari, data19, d2s19):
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
    print(f"law, d = 19: {len(data19)} twists, s hist {hist}, s constant on {ncon} of {ncl} classes (n mod 8), "
          f"additive with one κ: {add_r[0]}; classes with one M_c {res['nclasses'] - res['multi']} of "
          f"{res['nclasses']}, entries affine {res['nok']} of {res['nent']}, M = {list(res['M'].values())}, "
          f"options {res['options']}; law failures {bad}; controls: one symbol changed fails at {cbad}, κ + 1 fails at "
          f"{kbad}", flush=True)
    assert bad == 0 and cbad > 0 and kbad > 0 and res["multi"] == 0 and res["nok"] == res["nent"]


def bsd_step(pari, T, workers):
    for d in DS:
        ni, s, _, fd, _ = sieve(pari, d, T)
        idx = np.arange(len(fd))
        ms = [int(m) for m in idx[fd & (idx % 8 == 0) & (ni == 1) & (s == 0)]]
        res = I.bsd_map(d, ms, workers)
        odd = sum(res[m][0] % 2 == 1 and res[m][1] == 2 for m in ms)
        even = sum(res[m][0] % 2 == 0 for m in ms)
        lz = sum(res[m][0] == 0 for m in ms)
        print(f"bsd, d = {d}: {len(ms)} twists m = 8n ≤ {T}: L ≠ 0, #Ш odd and √(dm) L/Ω = 4 #Ш at {odd}; L = 0 or "
              f"#Ш even at {even}, L = 0 at {lz}", flush=True)
        assert ms and (even == len(ms) if d == 19 else odd == len(ms))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--T", type=int, default=20000)
    a = ap.parse_args()
    t0 = time.time()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.setrand(1)
    d2s19 = group_step(pari)
    data19 = check_step(pari, a.workers)
    law_step(pari, data19, d2s19)
    bsd_step(pari, a.T, a.workers)
    print(f"total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
