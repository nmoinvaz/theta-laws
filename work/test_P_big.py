import sys, pickle, collections
import cypari2
pari = cypari2.Pari()
P = pari(sys.argv[1]); rows = pickle.load(open("fam_163_5_300000.pkl", "rb"))
def pat(p): return tuple(sorted(int(pari.poldegree(f)) for f in pari.factormod(P, p)[0]))
c = collections.Counter(); ncomp = 0
for m, fa, r1, r2, s in rows:
    k = sum(pat(p) == (6, 6) for p in fa)
    ok = (int(s == 2) + k) % 2 == 0
    kind = "prime" if len(fa) == 1 else "composite"
    fit = (m <= 60000)
    c[(kind, "in fit range" if fit else "held out", ok)] += 1
for k, v in sorted(c.items(), key=str): print(k, v)
