"""q = 2, d = 19: m = 8n, ranks and s over n <= NMAX; additivity and fit.  usage q2_law.py [NMAX]"""
import sys, json, itertools
sys.path.insert(0, '/home/sprite/w11/laws'); sys.path.insert(0, '/home/sprite/w11/work')
from multiprocessing import get_context
import numpy as np
import cypari2
from sympy import factorint
import inert_258 as I
from inert_256_fit import cell_prime_table, setup, f2_space, norm_square_basis, h1_classes, local_image, same_class, combine
from inert_cassels import f2_solve, f2_rank, symbols
from inert_255_proof import in_span
from s259_an import solve

d = 19
def main():
    global d
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12500
    pari = cypari2.Pari(); pari.allocatemem(2 * 10**9); pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    ps, cell = cell_prime_table(pari, E, d, NMAX)
    ok = np.ones(NMAX + 1, dtype=bool); ok[0] = False; ok[::2] = False; ok[d::d] = False
    for p in ps:
        if p in cell:
            ok[p * p::p * p] = False
        else:
            ok[p::p] = False
    ns = [int(n) for n in np.flatnonzero(ok)]
    print("family size", len(ns), "m <= 1e5:", sum(1 for n in ns if 8 * n <= 10**5), flush=True)
    with get_context("spawn").Pool(3, initializer=I.init, initargs=(d, 7 * 10**8)) as pool:
        r, fb = I.ranks(pool, [8 * n for n in ns])
    print("fallbacks", fb, flush=True)
    data = {n: r[8 * n] for n in ns}
    rk = {(v[1] + v[2]) for v in data.values()}
    print("Selmer ranks", rk, "s hist", {k: sum(1 for v in data.values() if v[2] == k) for k in (0, 2, 4)}, flush=True)
    json.dump({str(n): v for n, v in data.items()}, open('/home/sprite/w11/work/s259/q2_d19.json', 'w'))


if __name__ == '__main__':
    main()
