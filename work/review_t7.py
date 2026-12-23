"""T7: a_2 + a_q + a_d + a_inf = 0 with a_2 = b_2, a_q = b_3 (data) and a_inf = [alpha < 0 at the real places of F]
(derived in review_kappa.md): a_d = b_2 + b_3 + a_inf must depend on alpha only through its class at the primes over d (up to a constant).
usage: PYTHONPATH=laws python work/review_t7.py d q [d q ...]
"""
import itertools
import sys

import cypari2

sys.path.insert(0, "/home/sprite/w15/work/ref")
import inert_256_kappa as K  # noqa: E402
import inert_256_q as Q  # noqa: E402
from inert_256_fit import eight_classes, family  # noqa: E402


def run(pari, d, q, X=60000):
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
    prsd = pari.idealprimedec(F, d)
    bs = [K.affine_fit(K.kappa_vector(pari, D, a, base, res, fam))[1] for a in sols]
    sg = []
    for a in sols:
        s = {int(x) < 0 for x in pari.nfeltsign(F, a)}
        assert len(s) == 1
        sg.append(int(s.pop()))
    cls = [tuple(int(pari.nfislocalpower(F, pr, a, 2)) for pr in prsd) for a in sols]
    out = {"a_d = b2+b3+sgn": [0, 0], "b2+b3": [0, 0], "b2+sgn": [0, 0], "b3+sgn": [0, 0]}
    for i, j in itertools.combinations(range(len(sols)), 2):
        r = pari.nfeltdiv(F, sols[i], sols[j])
        if not all(int(pari.nfislocalpower(F, pr, r, 2)) for pr in prsd):
            continue
        for k, fn in (("a_d = b2+b3+sgn", lambda t: bs[t][1] ^ bs[t][2] ^ sg[t]), ("b2+b3", lambda t: bs[t][1] ^ bs[t][2]),
                      ("b2+sgn", lambda t: bs[t][1] ^ sg[t]), ("b3+sgn", lambda t: bs[t][2] ^ sg[t])):
            out[k][0] += 1
            out[k][1] += fn(i) != fn(j)
    return len(prsd), len(set(cls)), out, sorted(set((b, s) for b, s in zip(bs, sg)))[:0]


if __name__ == "__main__":
    a = [int(x) for x in sys.argv[1:]]
    for d, q in zip(a[::2], a[1::2]):
        pari = cypari2.Pari()
        pari.allocatemem(2 * 10 ** 9)
        print(f"d = {d}, q = {q}: primes of F over d, local classes over d among the 64, [pairs, violations] =",
              run(pari, d, q)[:3], flush=True)
