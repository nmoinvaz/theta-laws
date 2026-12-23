import sys
sys.path.insert(0, "/home/sprite/w20/work")
from combo import *
from collections import defaultdict
d, qmax = int(sys.argv[1]), int(sys.argv[2])
qs, ks, G = build(d, qmax)
def key(q): return (tuple(G["symF"][q]), tuple(G["Lq"][q]), tuple(G["lev"][q]), q % 8, tuple(G["Lq4"][q]))
cl = defaultdict(list)
for q in qs: cl[key(q)].append(q)
bad = [(k, v) for k, v in cl.items() if len({ks[q] for q in v}) > 1]
print(len(qs), "distinct", len(cl), "conflict groups", len(bad))
for k, v in bad[:6]: print([(q, ks[q]) for q in v], k[1], k[2])
