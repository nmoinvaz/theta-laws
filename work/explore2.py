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
        ps = [fam[m] for m in ms]
        A = [[1] + r for r in rows]
        cols = [list(c) for c in zip(*A)]
        ker = f2_kernel(cols)
        print("kernel dim", len(ker), flush=True)
        st = pari(P_DQ[(d, q)])
        for chi in CHIS:
            rhs = [(y + (0 if int(pari.kronecker(chi, p)) == 1 else 1)) % 2 for y, p in zip(ys, ps)]
            x0 = f2_solve(A, rhs)
            for k in itertools.product((0, 1), repeat=len(ker)):
                x = x0[:]
                for ki, kv in zip(k, ker):
                    if ki: x = [a ^ b for a, b in zip(x, kv)]
                alpha = pari.lift(pari.Mod(chi * combine(pari, F, els, x[1:]), F.nf_get_pol()))
                nm, pr, real, pol = conductor(pari, F, alpha)
                print(chi, k, "kappa", x[0], "cond", nm, pr, real, "SAME" if pari.nfisisom(pol, st) else "", flush=True)

if __name__ == '__main__':
    main()
