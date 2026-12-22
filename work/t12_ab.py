import sys
import cypari2
sys.path.insert(0, "/home/sprite/w12/laws")
from inert_190_level import classes, AUX
from inert_190_proof import sublattice
from inert_weighted import unit_form, isotropic, gram
d = int(sys.argv[1]); q = AUX[d]
pari = cypari2.Pari(); pari.allocatemem(10**9)
seen = {}
for G in classes(pari, d):
    if int(pari.matdet(gram(pari, G))) % q == 0:
        continue
    mu = unit_form(G, d)
    G0 = sublattice(pari, G, mu, d, q)
    GK = [[x // q for x in r] for r in G0]
    det = int(pari.matdet(gram(pari, GK)))
    f = {int(p): int(e) for p, e in zip(*pari.factor(det))}
    detG = int(pari.matdet(gram(pari, G)))
    key = (f.get(2, 0), f.get(d, 0), detG)
    seen[key] = seen.get(key, 0) + 1
print(d, q, sorted(seen.items()))
