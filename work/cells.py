import sys, itertools
sys.path.insert(0, "/home/sprite/w20/work")
from combo import *
from collections import defaultdict
d, qmax = int(sys.argv[1]), int(sys.argv[2])
qs, ks, G = build(d, qmax)
def conflicts(keyf):
    cl = defaultdict(set)
    for q in qs: cl[keyf(q)].add(ks[q])
    return len(cl), sum(len(s) > 1 for s in cl.values())
print(d, len(qs))
for name, f in [("q8", lambda q: q % 8), ("L5", lambda q: tuple(G["Lq"][q])), ("L5+q8", lambda q: (tuple(G["Lq"][q]), q % 8)),
                ("L5+q8+lev", lambda q: (tuple(G["Lq"][q]), q % 8, tuple(G["lev"][q]))),
                ("L5+q16", lambda q: (tuple(G["Lq"][q]), q % 16)),
                ("L5+q8+Q4", lambda q: (tuple(G["Lq"][q]), q % 8, tuple(G["Lq4"][q]))),
                ("symF4", lambda q: tuple(G["symF"][q][:14])),
                ("symF4all+q8", lambda q: (tuple(G["symF"][q]), q % 8))]:
    print(name, conflicts(f))
