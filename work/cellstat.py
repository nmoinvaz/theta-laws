import sys
sys.path.insert(0, "/home/sprite/w20/work")
from kload import loadk
from feat2 import Lsetup, root_mod, leg, pari
from feat import pe_levels
from collections import defaultdict
d, qmax = int(sys.argv[1]), int(sys.argv[2])
ks = loadk(d, qmax); qs = sorted(ks)
pol, gens = Lsetup(d)
lv = pe_levels(d, qs)
cells = defaultdict(lambda: [0, 0])
for q in qs:
    r = root_mod(pol, q)
    bits = tuple(leg(int(pari.lift(pari.subst(g, "t", pari.Mod(r, q)))), q) for g in gens)
    key = (bits, q % 8, lv[q])
    cells[key][0] += ks[q]; cells[key][1] += 1
print(d, len(qs))
for k, (a, n) in sorted(cells.items()): print(k, a, n)
