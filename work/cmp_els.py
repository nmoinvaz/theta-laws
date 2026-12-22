import sys, pickle
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import *

def main():
    pari = cypari2.Pari(); pari.allocatemem(2*10**9)
    d, q = 19, 13
    E, a4, a6, Lpol = setup(pari, d)
    L, gens, sel = h1_classes(pari, Lpol, (2, d, q))
    Lp, sel7 = pickle.load(open(f"/home/sprite/w7/work/sel_{d}_{q}.pkl","rb"))
    print("sel same", [str(a)==str(b) for a,b in zip(sel,sel7)], str(Lp)==str(Lpol))
    x, els7, Fs, bs = pickle.load(open(f"/home/sprite/w7/work/fit_{d}_{q}.pkl","rb"))
    xi1 = sel[3]
    rnf = pari.rnfequation(L, pari("x") ** 2 - xi1, 1)
    F = pari.bnfinit(rnf[0], 1)
    print(str(rnf[0]) == Fs)
    for order in (sorted((2,d,q)), (2,d,q)):
        basis = f2_space(pari, F, order)
        els = norm_square_basis(pari, F, basis)
        print(order, len(els), [str(e) for e in els] == els7, [i for i,(a,b) in enumerate(zip(els,els7)) if str(a)==b])
if __name__ == "__main__":
    main()
