import sys
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import *

def main():
    pari = cypari2.Pari(); pari.allocatemem(3 * 10**9)
    d, q = 19, 53
    D = derive(pari, d, q, 300000, 4)
    extend(pari, d, q, D)
    A, x0, ker, cand = coset(pari, D)
    kappa = list(cand.values())[0]["kappa"]
    Lnf = pari.nfinit(setup(pari, d)[3])
    for v in cand.values():
        tabv = law(pari, D, v["pol"], kappa, strict=False)
        v["fails"] = sum(n for (kind, inr, ok), n in tabv.items() if not ok)
        v["bad_index"] = index_inert(pari, Lnf, v["pol"])
    good = [v for v in cand.values() if v["fails"] == 0 and not v["bad_index"]]
    P = min(good, key=lambda v: (v["nm"], len(v["primes"]), str(v["real"]), str(v["pol"])))["pol"]
    nfP = pari.nfinit(P)
    cp = sorted(D["cell"])[:300]
    for v in good:
        nfv = pari.nfinit(v["pol"])
        diff = [p for p in cp if splitting(pari, nfv, p) != splitting(pari, nfP, p)]
        print(v["nm"], str(v["pol"]) == str(P), len(diff), diff[:6])
    print(cp[:12], len(cp))
if __name__ == "__main__":
    main()
