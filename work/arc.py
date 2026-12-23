import sys, json
sys.path.insert(0, "/home/sprite/w20/work")
from combo import *
from lin import ray_bits, Lbnf
d, qmax, a, b, j = map(int, sys.argv[1:6])
qs, ks, G = build(d, qmax)
y = [ks[q] for q in qs]
bnf = Lbnf(d)
cyc, rb = ray_bits(bnf, qs, a, b, d, k=10**9)
print(d, len(qs), "cyc", cyc, flush=True)
M = 2 ** j
idx = [i for i, c in enumerate(cyc) if c % M == 0]
def arcfeats(c):
    out = []
    for i in idx:
        for s in range(M):
            v = (c[i] + s) % M
            out += [(v >> t) & 1 for t in range(j)]
    return out
for tag, fn in (("arc q1", lambda q: arcfeats(rb[q][0])), ("arc q1,q2", lambda q: arcfeats(rb[q][0]) + arcfeats(rb[q][1])),
                ("arc q1 + lev,q8,Lq", lambda q: arcfeats(rb[q][0]) + G["lev"][q] + G["q8"][q] + G["Lq"][q])):
    rows = [fn(q) + [1] for q in qs]
    print(tag, len(rows[0]), f2_consistent(rows, y), flush=True)
