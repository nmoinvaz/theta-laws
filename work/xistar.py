import sys, itertools
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import h1_classes, setup, same_class

def main():
    pari = cypari2.Pari(); pari.allocatemem(10**9); pari.setrand(1)
    for d in (11, 19, 43, 67, 163):
        E, a4, a6, Lpol = setup(pari, d)
        Lnf = pari.nfinit(Lpol)
        L, gens, small = h1_classes(pari, Lpol, (2, d))
        fp = pari.lift(pari.Mod(3 * pari("t")**2 + a4, Lpol))
        cands = {"f'": fp, "d f'": d * fp, "2 f'": 2*fp, "2d f'": 2*d*fp}
        print(d, "cell classes", [str(u)[:40] for u in small])
        for name, c in cands.items():
            print("   ", name, [i for i, u in enumerate(small) if same_class(pari, Lnf, c, u)], "norm square:", bool(pari.issquare(pari.norm(pari.Mod(c, Lpol)))))
if __name__ == "__main__":
    main()
