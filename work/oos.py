import sys
sys.path.insert(0, "/home/sprite/w20/work")
from kload import loadk
from feat2 import Lsetup, root_mod, leg, pari
from feat import pe_levels
from collections import defaultdict
d, split = int(sys.argv[1]), int(sys.argv[2])
ks = loadk(d); qs = sorted(ks)
pol, gens = Lsetup(d)
lv = pe_levels(d, qs)
def key(q):
    r = root_mod(pol, q)
    return (tuple(leg(int(pari.lift(pari.subst(g, "t", pari.Mod(r, q)))), q) for g in gens), q % 8, lv[q])
K = {q: key(q) for q in qs}
tr = defaultdict(list)
for q in qs:
    if q <= split: tr[K[q]].append(ks[q])
ok = n = 0
for q in qs:
    if q > split:
        v = tr.get(K[q])
        if v and 2 * sum(v) != len(v):
            ok += (sum(v) * 2 > len(v)) == bool(ks[q]); n += 1
print(d, "train q<=", split, "test q>", split, "predicted", n, "correct", ok, "of", sum(q > split for q in qs))
