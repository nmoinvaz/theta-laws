import sys
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import *

def main():
    pari = cypari2.Pari(); pari.allocatemem(3 * 10**9)
    P = pari(P_DQ[(11, 13)])
    nf1, nf2 = pari.nfinit(P), pari.nfinit(P)
    cp = [int(p) for p in pari.primes(300)]
    print(sum(splitting(pari, nf1, p) == splitting(pari, nf2, p) for p in cp), len(cp))
    print(splitting(pari, nf1, 3), splitting(pari, nf2, 3))
if __name__ == "__main__":
    main()
