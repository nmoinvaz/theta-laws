import sys
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import *

def main():
    pari = cypari2.Pari(); pari.allocatemem(3 * 10**9)
    d, q = 19, 53
    D = derive(pari, d, q, 300000, 4)
    added, rank_big, nbig = extend(pari, d, q, D)
    print("added", added, rank_big, nbig)
    A, x0, ker, cand = coset(pari, D)
    pols = list(cand.values())
    ref = pols[0]
    nfr = pari.nfinit(ref["pol"])
    cp = sorted(D["cell"])[:300]
    for v in pols[1:]:
        nfv = pari.nfinit(v["pol"])
        diff = [p for p in cp if splitting(pari, nfv, p) != splitting(pari, nfr, p)]
        print(v["nm"], v["primes"], "differs from ref at", diff[:10], len(diff))
        for p in diff[:2]:
            print("   p =", p, "ref", splitting(pari, nfr, p), "cand", splitting(pari, nfv, p), "in data", p in set(D["rp"]), "symbols", symbols(pari, D["F"], D["els"], p) is not None)
if __name__ == "__main__":
    main()
