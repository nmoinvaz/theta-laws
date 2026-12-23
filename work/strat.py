import sys, json, itertools
sys.path.insert(0, "/home/sprite/w20/work")
from combo import *
from collections import defaultdict
d, qmax = int(sys.argv[1]), int(sys.argv[2])
qs, ks, G = build(d, qmax)
cells = defaultdict(list)
for q in qs: cells[tuple(G["Lq"][q])].append(q)
for key, qq in sorted(cells.items()):
    y = [ks[q] for q in qq]
    out = [key, len(qq), sum(y)]
    for name, names in (("F28", ["symF"]), ("F28+lev", ["symF", "lev"]), ("lev+q8", ["lev", "q8"]), ("F28+lev+q16", ["symF", "lev", "q16"])):
        rows = [[x for n in names for x in G[n][q]] + [1] for q in qq]
        out.append((name, len(rows[0]), f2_consistent(rows, y)))
    print(out, flush=True)
