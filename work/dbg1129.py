import sys
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import *

def main():
    pari = cypari2.Pari(); pari.allocatemem(3 * 10**9)
    d, q = 11, 29
    D0 = derive(pari, d, q, 60000, 300000, 4)
    full = f2_rank([[1] + r for r in D0["rows"]])
    print("full rank", full, "n rows", len(D0["rows"]))
    for fit in (60000, 120000, 240000, 300000):
        D = restrict(D0, fit)
        print(fit, len(D["ms"]), f2_rank([[1] + r for r in D["rows"]]))
    D = restrict(D0, 300000); D["fit"] = 300000
    A, x0, ker, cand = coset(pari, D)
    print("kernel", len(ker), "cands", len(cand))
    pols = list(cand.values())
    ref = pols[0]["pol"]
    cp = sorted(D0["cell"])[:300]
    for v in pols:
        diff = [p for p in cp if pattern(pari, v["pol"], p) != pattern(pari, ref, p)]
        print(v["nm"], v["primes"], "differs at", diff[:8], len(diff))
    # the first-300 cell primes and the fit bounds
    print("cell primes[:300] max", cp[-1], "fit max prime", max(D0["fam"][m] for m in D["ms"]))
    for p in diff[:3]:
        print(p, [(m) for m in D0["fam"] if D0["fam"][m] == p])
if __name__ == "__main__":
    main()
