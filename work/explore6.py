import sys, json
from collections import Counter, defaultdict
sys.path.insert(0, "/home/sprite/w13/laws")
import cypari2
import inert_256_q as Q

def main():
    pari = cypari2.Pari(); pari.allocatemem(10**9)
    dat = json.load(open("/home/sprite/w13/work/kappa_q_1500.json"))
    for d in Q.DS:
        E = pari.ellinit(Q.CURVES[d])
        P = pari.ellrank(E)[3][0]
        xP = P[0]
        xn = pari.ellxn(E, 4)
        num, den = xn[0], xn[1]
        G16 = pari.numerator(num - xP * den) if False else (num - xP * den) * pari.denominator(xP)
        G16 = pari.subst(G16, "x", pari("x"))
        d4 = pari.elldivpol(E, 4)
        qs = dat[str(d)]["qs"]; kap = dat[str(d)]["kap"]
        tab16 = defaultdict(Counter); tab4 = defaultdict(Counter)
        for q in qs:
            if int(pari.denominator(xP)) % q == 0 or q <= 7:
                continue
            f = pari.factormod(G16, q)
            pat = tuple(sorted(int(pari.poldegree(g)) for g in f[0] for _ in range(int(f[1][list(f[0]).index(g)]) if False else 1)))
            tab16[pat][kap[str(q)]] += 1
            f4 = pari.factormod(d4, q)
            pat4 = tuple(sorted(int(pari.poldegree(g)) for g in f4[0]))
            tab4[pat4][kap[str(q)]] += 1
        print(f"d={d}: degree {int(pari.poldegree(G16))} polynomial of x(R), 4R=+-P_E; pattern mod q -> counts of kappa=0/1")
        for pat, c in sorted(tab16.items()):
            print("   ", pat, dict(c))
        print(f"   4-division polynomial patterns:", {k: dict(v) for k, v in sorted(tab4.items())})

if __name__ == "__main__":
    main()
