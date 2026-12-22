import sys, pickle
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import *

def main():
    pari = cypari2.Pari(); pari.allocatemem(3*10**9)
    d, q = 19, 13
    D = derive(pari, d, q, 60000, 300000, 4)
    F, els, rows, ys, ms, fam = D["F"], D["els"], D["rows"], D["ys"], D["ms"], D["fam"]
    ps = [fam[m] for m in ms]
    A = [[1] + r for r in rows]
    x = f2_solve(A, ys)
    print(len(ms), x)
    rhs = [(y + (0 if int(pari.kronecker(1, p)) == 1 else 1)) % 2 for y, p in zip(ys, ps)]
    print(rhs == ys)
    x2 = f2_solve(A, rhs)
    print(x2)
    st = pari(P_DQ[(d, q)])
    for xx in (x, x2):
        beta = combine(pari, F, els, xx[1:])
        nm, pr, real, pol = conductor(pari, F, beta)
        print(nm, bool(pari.nfisisom(pol, st)))
if __name__ == "__main__":
    main()
