import sys, pickle
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import *

def main():
    pari = cypari2.Pari(); pari.allocatemem(3*10**9)
    d, q = 19, 13
    D = derive(pari, d, q, 60000, 60000, 4)
    F, els, rows, ys, ms, fam = D["F"], D["els"], D["rows"], D["ys"], D["ms"], D["fam"]
    A = [[1] + r for r in rows]
    x = f2_solve(A, ys)
    x7, els7, Fs, bs = pickle.load(open(f"/home/sprite/w7/work/fit_{d}_{q}.pkl","rb"))
    print("mine", x, "w7", x7, len(ms))
    beta = combine(pari, F, els, x[1:])
    print(str(beta) == bs, beta, bs)
    nm, pr, real, pol = conductor(pari, F, beta)
    st = pari(P_DQ[(d, q)])
    print("w7 beta: conductor", nm, pr, real, "same as stored:", bool(pari.nfisisom(pol, st)), pol)
    print("stored polredabs", pari.polredabs(st), "disc", pari.factor(pari.nfdisc(st)), pari.factor(pari.nfdisc(pol)))
    rows7 = pickle.load(open("/home/sprite/w7/work/fam_19_13_60000.pkl","rb"))
    p7 = sorted(r[1][0] for r in rows7 if len(r[1]) == 1 and r[1][0] not in (2,13,19))
    print(len(p7), p7 == sorted(fam[m] for m in ms), set(p7) ^ set(fam[m] for m in ms))
if __name__ == "__main__":
    main()
