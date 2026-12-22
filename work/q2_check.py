"""q = 2: Sel_2 of E^(-8n), finite check; usage q2_check.py [X]"""
import sys, random
sys.path.insert(0, '/home/sprite/w11/laws')
import cypari2
from inert_255_proof import in_span
from inert_256_fit import h1_classes, local_image, setup, cell_prime_table
from inert_weighted import CURVES

DS = (11, 19, 43, 67, 163)
pari = cypari2.Pari(); pari.allocatemem(10**9)
for d in DS:
    E, a4, a6, Lpol = setup(pari, d)
    L, gens, W = h1_classes(pari, Lpol, (2, d))
    rng = random.Random(1)
    ld = local_image(pari, L, a4, a6, 1, d, rng)
    out = []
    _, cell = cell_prime_table(pari, E, d, 200)
    cl = sorted(cell)
    prods = sorted({1} | set(cl) | {x * y for x in cl for y in cl if x < y})
    reps = {r: next(n for n in prods if n % 8 == r) for r in (1, 3, 5, 7)}
    for r, n in reps.items():
        D = -2 * n
        assert int(pari.kronecker(D, d)) == 1
        l2 = local_image(pari, L, a4, a6, D, 2, rng)
        A = [i for i, u in enumerate(W) if in_span(pari, L, l2, u, 2) and in_span(pari, L, ld, u, d)]
        out.append((n, len(l2), A))
    print(d, out, flush=True)
