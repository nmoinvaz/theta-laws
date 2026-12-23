import sys
sys.path.insert(0, "/home/sprite/w20/work")
from lin import *
from collections import defaultdict
d, qmax = int(sys.argv[1]), int(sys.argv[2])
ks = loadk(d, qmax); qs = sorted(ks); bnf = Lbnf(d)
print(d, len(qs))
for a, b in ((3, 1), (4, 1), (5, 1), (3, 2), (6, 1)):
    for k in (4, 8, 1000):
        cyc, rb = ray_bits(bnf, qs, a, b, d, k=k)
        for tag, key in (("q1", lambda q: tuple(rb[q][0])), ("q1,q2", lambda q: (tuple(rb[q][0]), tuple(rb[q][1])))):
            cl = defaultdict(set)
            for q in qs: cl[key(q)].add(ks[q])
            print(a, b, "mod", k, cyc, tag, "classes", len(cl), "conflicts", sum(len(s) > 1 for s in cl.values()), flush=True)
