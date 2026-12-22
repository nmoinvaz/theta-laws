import sys
from collections import defaultdict
import cypari2
sys.path.insert(0, "/home/sprite/w15/work/ref")
import inert_256_kappa as K  # noqa: E402
import inert_256_q as Q  # noqa: E402
from inert_256_fit import eight_classes, family  # noqa: E402

d, q = int(sys.argv[1]), int(sys.argv[2])
pari = cypari2.Pari(); pari.allocatemem(2 * 10 ** 9)
D = Q.fixed_field(pari, d)
fam = family(pari, D["E"], d, q, 60000)[0]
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
print("real signs of F:", len(pari.nfeltsign(F, 1)), "primes over d:", [(int(p[2]), int(p[3])) for p in prsd])
tab = defaultdict(list)
b0 = None
for a in sols:
    A, b, ok = K.affine_fit(K.kappa_vector(pari, D, a, base, res, fam))
    sg = {int(x) for x in pari.nfeltsign(F, a)}.pop()
    dc = tuple(int(pari.nfislocalpower(F, pr, a, 2)) for pr in prsd)
    tab[(b, sg)].append(dc)
for k in sorted(tab):
    print(k, len(tab[k]), sorted(set(tab[k])))
