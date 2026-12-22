"""family m = q n (or 4 q n), n squarefree with all primes split in K and a_p odd. usage: python fam.py d q X"""
import sys, pickle
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
d, q, X = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
CUR = {11: [0,-1,1,-7,10], 19: [0,0,1,-38,90], 43: [0,0,1,-860,9707], 67: [0,0,1,-7370,243528], 163: [0,0,1,-2174420,1234136692]}
E = pari.ellinit(CUR[d]); er = pari.ellrankinit(E)
def good(p):
    return p % 2 == 1 and p != d and p != q and int(pari.kronecker(-d, p)) == 1 and int(pari.ellap(E, p)) % 2 == 1
rows = []
for n in range(1, X // q + 1):
    if n % 2 == 0 or not int(pari.issquarefree(n)): continue
    fa = [int(p) for p in pari.factor(n)[0]]
    if any(not good(p) for p in fa): continue
    for m in (q * n, 4 * q * n):
        if m > X or not int(pari.isfundamental(-m)): continue
        r = pari.ellrank([er, pari.ellinit(pari.elltwist(E, -m))])
        rows.append((m, fa, int(r[0]), int(r[1]), int(r[2])))
pickle.dump(rows, open(f"fam_{d}_{q}_{X}.pkl", "wb"))
import collections
c = collections.Counter((r[3] + r[4], r[4]) for r in rows)
print(d, q, X, len(rows), dict(c))
