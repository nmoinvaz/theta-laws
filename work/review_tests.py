"""Numeric tests of kappa_256.md claims 1 and 2 at three pairs (d, q) of (256), run with task 13's code.

T1 locality (claim 1): b_2 depends on alpha through its class at the primes over 2, b_3 through the primes over q,
   b_1 through 2, d and the real places. All 2016 pairs of the 64 solutions.
T4 isogeny (claim 2): E^(D) and E^(-dD) are Q-isogenous of degree d, so t and the 2-Selmer dimension agree.
usage: PYTHONPATH=laws python work/review_tests.py d q [d q ...]
"""
import itertools
import sys
import time

import cypari2

sys.path.insert(0, "/home/sprite/w15/work/ref")
import inert_256_kappa as K  # noqa: E402
import inert_256_q as Q  # noqa: E402
from inert_256_fit import eight_classes, family  # noqa: E402


def local_flags(pari, F, x, prs2, prsd, prsq):
    f2 = all(int(pari.nfislocalpower(F, pr, x, 2)) for pr in prs2)
    fd = all(int(pari.nfislocalpower(F, pr, x, 2)) for pr in prsd)
    fq = all(int(pari.nfislocalpower(F, pr, x, 2)) for pr in prsq)
    sg = pari.nfeltsign(F, x)
    finf = all(int(s) == 0 for s in sg)
    return f2, fd, fq, finf


def locality(pari, d, q, X=60000):
    D = Q.fixed_field(pari, d)
    fam = family(pari, D["E"], d, q, X)[0]
    res = Q.ranks(d, sorted(fam), 2)
    reps = eight_classes(pari, d, q, fam)
    base = K.classes_by_coords(pari, q, reps, fam)
    pari.setrand(1)
    Lq, sel, G, W, f = Q.selmer_step(pari, d, q, D, reps)
    D["L"] = Lq
    i2 = [i for i in G if i not in f["xe"]][0]
    sols, kernel, prs = Q.norm_solutions(pari, D, d, q, sel[i2], even=False)
    F = D["F"]
    prs2, prsd, prsq = (pari.idealprimedec(F, p) for p in (2, d, q))
    bs = [K.affine_fit(K.kappa_vector(pari, D, a, base, res, fam)) for a in sols]
    fl = [local_flags(pari, F, a, prs2, prsd, prsq) for a in sols]
    stat = {k: [0, 0] for k in ("b2|2", "b3|q", "b1|2dinf", "b1|dinf", "b2|q", "b3|2")}
    for i, j in itertools.combinations(range(len(sols)), 2):
        r = pari.nfeltdiv(F, sols[i], sols[j])
        f2, fd, fq, finf = local_flags(pari, F, r, prs2, prsd, prsq)
        bi, bj = bs[i][1], bs[j][1]
        for k, cond, idx in (("b2|2", f2, 1), ("b3|q", fq, 2), ("b1|2dinf", f2 and fd and finf, 0),
                             ("b1|dinf", fd and finf, 0), ("b2|q", fq, 1), ("b3|2", f2, 2)):
            if cond:
                stat[k][0] += 1
                stat[k][1] += bi[idx] != bj[idx]
    return stat


def isogeny(pari, d, q, X=60000, N=60):
    D = Q.fixed_field(pari, d)
    fam = family(pari, D["E"], d, q, X)[0]
    E = D["E"]
    same = tot = bigger = 0
    for m in sorted(fam)[:N]:
        r1 = pari.ellrank(pari.ellinit(pari.elltwist(E, -m)))
        r2 = pari.ellrank(pari.ellinit(pari.elltwist(E, d * m)))
        tot += 1
        sel1, sel2 = int(r1[1]) + int(r1[2]), int(r2[1]) + int(r2[2])
        bigger += sel1 != sel2
        same += (int(r1[2]) == int(r2[2])) and sel1 == sel2
    return tot, same, bigger


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:]]
    for d, q in zip(args[::2], args[1::2]):
        t0 = time.time()
        pari = cypari2.Pari()
        pari.allocatemem(2 * 10 ** 9)
        print(f"d = {d}, q = {q}: locality (pairs with the condition, violations):", locality(pari, d, q), flush=True)
        print(f"d = {d}, q = {q}: isogeny (twists, s and Selmer dimension equal, Selmer dimension differs):",
              isogeny(pari, d, q), f"{time.time() - t0:.0f} s", flush=True)
