import sys
sys.path.insert(0, "/home/sprite/w20/work")
from rayF import *
from lin import loadk
from collections import defaultdict
d, a, b, qmax, k = map(int, sys.argv[1:6])
pari = cypari2.Pari(); pari.allocatemem(10**9)
cyc, ev, feats, ks = main(d, a, b, qmax, k=k)
qs = sorted(ks)
print(d, a, b, k, cyc, len(qs))
# feats[q] = 4 lists (sorted by degree): deg1, deg1, deg2, deg2 coords mod k at even cyc
def canon(q):
    f = feats[q]
    t1 = (tuple(f[0]), tuple(f[1]), tuple(f[2]), tuple(f[3]))
    t2 = (tuple(f[1]), tuple(f[0]), tuple(f[3]), tuple(f[2]))
    return min(t1, t2)
for name, key in (("deg1 pair", lambda q: tuple(sorted((tuple(feats[q][0]), tuple(feats[q][1]))))),
                  ("all 4 canon", canon)):
    cl = defaultdict(set)
    for q in qs: cl[key(q)].add(ks[q])
    print(name, "classes", len(cl), "conflicts", sum(len(s) > 1 for s in cl.values()), flush=True)
