import sys
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import h1_classes, setup
from inert_255_proof import loc_sq

def main():
    pari = cypari2.Pari(); pari.allocatemem(10**9); pari.setrand(1)
    J = {11: 1, 19: 2, 43: 1, 67: 1, 163: 0}
    for d in (11, 19, 43, 67, 163):
        E, a4, a6, Lpol = setup(pari, d)
        L, gens, small = h1_classes(pari, Lpol, (2, d))
        print(d, "j_d =", J[d], "trivial at 2:", [bool(loc_sq(pari, L, u, 2)) for u in small], "trivial at d:", [bool(loc_sq(pari, L, u, d)) for u in small])
if __name__ == "__main__":
    main()
