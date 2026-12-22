import sys, ast
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_weighted import CURVES

def main():
    pari = cypari2.Pari(); pari.allocatemem(10**9)
    rows = [ast.literal_eval(l) for l in open('whichq1.txt') if l.startswith('{')]
    gen = {}
    for d in (11, 19, 43, 67, 163):
        E = pari.ellinit(CURVES[d])
        r = pari.ellrank(E)
        print(d, "ellrank", r[0], r[1], r[2], "gen", r[3], "torsion", pari.elltors(E)[0])
        gen[d] = r[3][0]
    bad = 0
    for r in rows:
        d, q = r['d'], r['q']
        E = pari.ellinit(CURVES[d])
        Eq = pari.ellinit(CURVES[d], q)
        P = gen[d]
        Pq = pari.Mod(P[0], q), pari.Mod(P[1], q)
        Pq = pari([pari.Mod(P[0], q), pari.Mod(P[1], q)])
        N = q + 1
        assert int(pari.ellcard(Eq)) == N
        z = pari.ellmul(Eq, Pq, N // 2)
        inhalf = (len(z) == 1)
        qual = r['dims'][0] == 3
        if inhalf != qual: bad += 1
        print(d, q, "P in 2E(F_q):", inhalf, "qualifies:", qual, "" if inhalf == qual else "MISMATCH")
    print("mismatches", bad, "of", len(rows))

if __name__ == "__main__":
    main()
