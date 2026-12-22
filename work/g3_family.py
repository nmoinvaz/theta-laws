"""goal 3: rank of Sel_2(E^(-q1 q2 n)) constant over n: 12 pairs of inert q per d, n = 1, the cell primes below 60 and two products"""
import sys, itertools
sys.path.insert(0, '/home/sprite/w9/laws')
import cypari2
from inert_256_fit import cell_prime_table
from inert_weighted import CURVES


def fund(m):
    return m if m % 4 == 3 else 4 * m


pari = cypari2.Pari(); pari.allocatemem(10**9)
for d in (11, 19, 43, 67, 163):
    E = pari.ellinit(CURVES[d]); er = pari.ellrankinit(E)
    _, cell = cell_prime_table(pari, E, d, 80)
    cell = sorted(cell)
    qs = [int(q) for q in pari("primes([3,200])") if int(q) != d and int(pari.kronecker(-d, int(q))) == -1]
    pairs = list(itertools.islice(itertools.combinations(qs, 2), 0, 400, 29))
    tot = bad = 0
    ranks = {}
    for x, y in pairs:
        ns = [1] + [p for p in cell if p not in (x, y)][:10] + [cell[0] * cell[2], cell[1] * cell[3]]
        ns = [n for n in ns if x * y * n % 8 != 0]
        vals = set()
        for n in ns:
            m = fund(x * y * n) if x * y * n % 4 != 3 else x * y * n
            if not int(pari.isfundamental(-m)):
                continue
            r = pari.ellrank([er, pari.ellinit(pari.elltwist(E, -m))])
            vals.add(int(r[1]) + int(r[2]))
            tot += 1
        bad += len(vals) > 1
        ranks[(x, y)] = sorted(vals)
    print(f"d = {d}: {len(pairs)} pairs, {tot} twists, pairs with more than one rank over n: {bad}; ranks {sorted({v[0] for v in ranks.values()})}", flush=True)
