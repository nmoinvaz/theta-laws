import sys
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import h1_classes, setup, same_class
from inert_weighted import CURVES

def main():
    pari = cypari2.Pari(); pari.allocatemem(10**9); pari.setrand(1)
    J = {11: 1, 19: 2, 43: 1, 67: 1, 163: 0}
    for d in (11, 19, 43, 67, 163):
        E, a4, a6, Lpol = setup(pari, d)
        Lnf = pari.nfinit(Lpol)
        L, gens, small = h1_classes(pari, Lpol, (2, d))
        P = pari.ellrank(pari.ellinit(CURVES[d]))[3][0]
        x, y = P
        b2 = pari.ellinit(CURVES[d])[5]
        X = 36 * x + 3 * b2
        u = pari.lift(pari.Mod(pari.denominator(X) * (X - pari("t")), Lpol))
        N = pari.norm(pari.Mod(u, Lpol))
        cl = [i for i, s in enumerate(small) if same_class(pari, Lnf, u, s)]
        print(d, "class of P_E among the 3 classes of H^1(G_{2,d},V):", cl, "expected position", J[d], "norm square:", bool(pari.issquare(N)))
if __name__ == "__main__":
    main()
