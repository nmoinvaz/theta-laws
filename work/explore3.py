import sys, itertools
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import *

def main():
    pari = cypari2.Pari(); pari.allocatemem(4*10**9)
    for pair in sys.argv[1:]:
        d, q = map(int, pair.split(":")); pari.setrand(1)
        D = derive(pari, d, q, 60000, 300000, 4)
        F, els, rows, ys, ms, fam = D["F"], D["els"], D["rows"], D["ys"], D["ms"], D["fam"]
        E, a4, a6, Lpol = setup(pari, d)
        L, gens, sel = h1_classes(pari, Lpol, (2, d, q))
        Lnf = pari.nfinit(Lpol)
        i1 = D["i1"]
        xi1 = sel[i1]
        R = pari.rnfinit(L, pari("x")**2 - xi1)
        rnf = pari.rnfequation(L, pari("x") ** 2 - xi1, 1)
        ps = [fam[m] for m in ms]
        A = [[1] + r for r in rows]
        ker = f2_kernel([list(c) for c in zip(*A)])
        st = pari(P_DQ[(d, q)])
        for chi in CHIS:
            rhs = [(y + (0 if int(pari.kronecker(chi, p)) == 1 else 1)) % 2 for y, p in zip(ys, ps)]
            x0 = f2_solve(A, rhs)
            for k in itertools.product((0, 1), repeat=len(ker)):
                x = x0[:]
                for ki, kv in zip(k, ker):
                    if ki: x = [a ^ b for a, b in zip(x, kv)]
                alpha = pari.lift(pari.Mod(chi * combine(pari, F, els, x[1:]), F.nf_get_pol()))
                na = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, pari.Mod(alpha, rnf[0]))))
                cl = [i for i, s in enumerate(sel) if same_class(pari, Lnf, na, s)]
                nm, pr, real, pol = conductor(pari, F, alpha)
                print(chi, k, "N class", cl, "cond", nm, pr, real, "SAME" if pari.nfisisom(pol, st) else "", flush=True)

if __name__ == '__main__':
    main()
