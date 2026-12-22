import sys, pickle, collections
import cypari2
pari = cypari2.Pari()
d, q, X = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); P = pari(sys.argv[4])
rows = pickle.load(open(f"fam_{d}_{q}_{X}.pkl", "rb"))
tab = collections.Counter(); pats = collections.Counter()
def pat(p):
    return tuple(sorted(int(pari.poldegree(f)) for f in pari.factormod(P, p)[0]))
for m, fa, r1, r2, s in rows:
    k = 0
    for p in fa:
        pt = pat(p); pats[pt] += 1
        k += pt == (6, 6)
    c2 = ("m", m % 8) if m % 2 else ("4n", (m//4) % 8)
    tab[(c2, (int(s == 2) + k) % 2)] += 1
print("patterns of P mod p over primes of n:", dict(pats))
print("(class at 2, y + k mod 2):", dict(sorted(tab.items(), key=str)))
