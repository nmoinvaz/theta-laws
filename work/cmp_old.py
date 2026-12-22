import sys, io, contextlib, time
sys.path.insert(0, "/home/sprite/w13/laws")
import cypari2
import inert_256_q as Q
from inert_256_fit import P_DQ, KAPPA, field_for, pattern, family, cell_prime_table, PAIRS
from inert_256_proof import *
from inert_257 import inert_primes

def main():
    pari = cypari2.Pari(); pari.allocatemem(2 * 10 ** 9)
    first15 = {11: [13, 19, 29], 19: [13, 31, 53], 43: [19, 37, 71], 67: [11, 41, 79], 163: [5, 11, 23]}
    for d in first15:
        D = Q.fixed_field(pari, d)
        _, cellbig = cell_prime_table(pari, D["E"], d, 20000)
        cells = sorted(cellbig)
        for q in first15[d]:
            t0 = time.time()
            fam, _ = family(pari, D["E"], d, q, 500000)
            res = Q.ranks(d, sorted(fam), 4)
            reps = Q.eight_classes(pari, d, q, fam)
            pari.setrand(1)
            Lq, sel, G, W, f = Q.selmer_step(pari, d, q, D, reps)
            D["L"] = Lq
            A = Q.alpha_step(pari, d, q, D, sel, G, fam, res, reps, cells)
            if (d, q) in P_DQ:
                P = pari(P_DQ[(d, q)]); kP = KAPPA[d]
            else:
                with contextlib.redirect_stdout(io.StringIO()):
                    got = field_for(pari, d, q, 300000, 4)
                P, kP = got["P"], got["kappa"]
            diff = []
            for p in cells:
                if p in (q,) or p % 2 == 0: continue
                sP = pattern(pari, P, p) == [6, 6]
                sA = Q.symbol(pari, D, A["alpha"], p)[0] == 1
                if sP != sA: diff.append(p)
            print(d, q, "kappa P", kP, "kappa alpha", A["kappa"], "cells", len(cells), "diff", len(diff), diff[:5], f"{time.time()-t0:.0f}s", flush=True)

if __name__ == "__main__":
    main()
