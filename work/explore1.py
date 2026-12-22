"""exploration: kappa_c(alpha) over the eight classes for every solution of the norm condition"""
import itertools, sys, math
from collections import Counter
sys.path.insert(0, "/home/sprite/w13/laws")
import cypari2
from inert_256_q import *
from inert_256_q import fixed_field, selmer_class, symbol, rank2, cell_prime_table, family, ranks, eight_classes
from inert_257 import inert_primes

def all_solutions(pari, D, d, q, xi2, valcond):
    F = D["F"]
    pari.setrand(1)
    basis = f2_space(pari, F, sorted((2, d, q)))
    els = norm_square_basis(pari, F, basis)
    prs = pari.idealprimedec(F, q)
    deg1 = [pr for pr in prs if int(pr[3]) == 1]
    sols = []
    for c in itertools.product((0, 1), repeat=len(els)):
        if not any(c):
            continue
        al = combine(pari, F, els, c)
        if valcond and any(int(pari.nfeltval(F, al, pr)) % 2 for pr in deg1):
            continue
        nrm = pari.lift(pari.rnfeltnorm(D["R"], pari.rnfeltabstorel(D["R"], al)))
        if same_class(pari, D["Lnf"], nrm, xi2):
            sols.append((c, al))
    return sols, len(els)

def main():
    d = int(sys.argv[1]); qs_want = [int(x) for x in sys.argv[2:]]
    pari = cypari2.Pari(); pari.allocatemem(3 * 10 ** 9)
    D = fixed_field(pari, d)
    qs = [q for q in inert_primes(pari, d, 200) if rank2(pari, D, d, q)]
    qs = [q for q in qs if q in qs_want]
    cells = sorted(cell_prime_table(pari, D["E"], d, 100000)[1])
    for q in qs:
        fam, _ = family(pari, D["E"], d, q, 100000)
        res = ranks(d, sorted(fam), 4)
        classes = eight_classes(pari, d, q, fam)
        xi2 = selmer_class(pari, D, d, q)
        sols, ne = all_solutions(pari, D, d, q, xi2, False)
        print(f"d={d} q={q}: {ne} generators with square norm, {len(sols)} solutions w/o valuation condition", flush=True)
        cache = {}
        def sy(al, p):
            k = (id(al), p)
            return symbol(pari, D["F"], al, p)
        out = []
        for c, al in sols:
            kc = {}
            for key, m in sorted(classes.items(), key=str):
                n = fam[m]
                k = sum(symbol(pari, D["F"], al, int(p)) for p in pari.factor(n)[0])
                kc[key] = ((res[m][2] == 2) + k) % 2
            out.append((c, kc))
        for c, kc in out:
            vals = tuple(kc[k] for k in sorted(kc, key=str))
            print(c, vals, "const" if len(set(vals)) == 1 else "")

if __name__ == '__main__':
    main()
