import sys, json, itertools, random
sys.path.insert(0, "/home/sprite/w20/laws"); sys.path.insert(0, "/home/sprite/w20/work")
import cypari2
from k3 import setup, f2_consistent
from kload import loadk
from collections import defaultdict
d, a, b, qmax, k = map(int, sys.argv[1:6])
pari = cypari2.Pari(); pari.allocatemem(10**9)
K3, gens = setup(pari, d)
bnr = pari.bnrinit(K3, pari(2) ** a * pari(d) ** b, 1)
cyc = [int(c) for c in bnr[4][1]]
ks = loadk(d, qmax); qs = sorted(ks); y = [ks[q] for q in qs]
print(d, "cyc", cyc, len(qs), flush=True)
cl = {}
for q in qs:
    prs = sorted(pari.idealprimedec(K3, q), key=lambda p: int(p[3]))
    # P1 = the one above frak q_1: identify via residue/ramification: distinguish by lying over the degree-1 prime of L is hard; use symmetric tuple
    cl[q] = [tuple(int(x) % k for x in pari.bnrisprincipal(bnr, p, 0)) for p in prs]
json.dump({"cyc": cyc, "qs": qs, "cl": [cl[q] for q in qs]}, open(f"/home/sprite/w20/work/k3ray_{d}_{a}{b}_{k}.json", "w"))
rng = random.Random(1)
def conf(keys, yy):
    c = defaultdict(set)
    for kk, v in zip(keys, yy): c[kk].add(v)
    return len(c), sum(len(s) > 1 for s in c.values())
keysets = {"sorted multiset of 3": [tuple(sorted(cl[q])) for q in qs],
           "sum of three": [tuple(sum(c[i] for c in cl[q]) % k for i in range(len(cyc))) for q in qs]}
for nm, keys in keysets.items():
    c, bb = conf(keys, y)
    nb = []
    for _ in range(100):
        yy = y[:]; rng.shuffle(yy); nb.append(conf(keys, yy)[1])
    print(nm, "classes", c, "conflicts", bb, "null", sum(nb) / len(nb), flush=True)
