"""Stretch: is b_2 + b_3 + [alpha < 0] equal, up to a constant of the pair, to the nonsquare flag of alpha at one prime of F
over d, for all 64 solutions?  usage: PYTHONPATH=laws python work/stretch_c.py d q [d q ...]"""
import sys

import cypari2

sys.path.insert(0, "/home/sprite/w15/work/ref")
import inert_256_kappa as K  # noqa: E402
import inert_256_q as Q  # noqa: E402
from inert_256_fit import eight_classes, family  # noqa: E402


def one(pari, d, q):
    D = Q.fixed_field(pari, d)
    X = max(60000, 1500 * q)
    while True:
        fam = family(pari, D["E"], d, q, X)[0]
        reps = eight_classes(pari, d, q, fam)
        if len(reps) == 8:
            break
        X *= 2
    res = Q.ranks(d, sorted(fam), 2)
    base = K.classes_by_coords(pari, q, reps, fam)
    pari.setrand(1)
    Lq, sel, G, W, f = Q.selmer_step(pari, d, q, D, reps)
    D["L"] = Lq
    i2 = [i for i in G if i not in f["xe"]][0]
    sols, kernel, prs = Q.norm_solutions(pari, D, d, q, sel[i2], even=False)
    F = D["F"]
    prsd = pari.idealprimedec(F, d)
    deg1 = [pr for pr in pari.idealprimedec(F, q) if int(pr[3]) == 1]
    rows = []
    for a in sols:
        A, b, ok = K.affine_fit(K.kappa_vector(pari, D, a, base, res, fam))
        neg = int({int(x) < 0 for x in pari.nfeltsign(F, a)}.pop())
        odd = {int(pari.nfeltval(F, a, pr)) % 2 for pr in deg1}
        assert odd == {b[2]}
        ns = [1 - int(pari.nfislocalpower(F, pr, a, 2)) for pr in prsd]
        rows.append((b[1] ^ b[2] ^ neg, ns, b))
    out = []
    n = len(prsd)
    for mask in range(1, 2 ** n):
        idx = [k for k in range(n) if mask >> k & 1]
        vals = {r[0] ^ (sum(r[1][k] for k in idx) % 2) for r in rows}
        if len(vals) == 1:
            out.append(([(int(prsd[k][2]), int(prsd[k][3])) for k in idx], vals.pop()))
    return out


def main():
    a = [int(x) for x in sys.argv[1:]]
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pairs = list(zip(a[::2], a[1::2]))
    if not pairs:
        from inert_257 import inert_primes
        for d in Q.DS:
            D = Q.fixed_field(pari, d)
            pairs += [(d, q) for q in inert_primes(pari, d, 200) if Q.rank2(pari, D, d, q)]
    import os
    for d, q in pairs[int(os.environ.get('START', 0)):]:
        print(f"d = {d}, q = {q}: subsets of the primes of F over d (as lists of (e, f)) on which "
              f"b2 + b3 + [alpha < 0] + (number of nonsquare flags) is constant, with the constant: {one(pari, d, q)}",
              flush=True)


if __name__ == "__main__":
    main()
