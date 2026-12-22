"""stretch: joint distribution of (class at 2, I, s, 2-Selmer rank C, ellrank s) over twists -m at d.
usage: python explore.py d X [lo]"""
import sys, collections, pickle
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
d = int(sys.argv[1]); X = int(sys.argv[2]); lo = int(sys.argv[3]) if len(sys.argv) > 3 else 3
CUR = {11: [0,-1,1,-7,10], 19: [0,0,1,-38,90], 43: [0,0,1,-860,9707], 67: [0,0,1,-7370,243528], 163: [0,0,1,-2174420,1234136692]}
E = pari.ellinit(CUR[d]); er = pari.ellrankinit(E)
apc = {}
def ap(p):
    if p not in apc: apc[p] = int(pari.ellap(E, p))
    return apc[p]
res = []
for m in range(lo, X):
    if m % d == 0 or m % 8 == 0: continue
    if not int(pari.isfundamental(-m)): continue
    n = m if m % 2 else m // 4
    I = 0; s = 0
    for p in pari.factor(n)[0]:
        p = int(p)
        if int(pari.kronecker(-d, p)) == -1: I += 1
        elif ap(p) % 2 == 0: s += 1
    cl = ("m", m % 8) if m % 2 else ("4n", (m // 4) % 8)
    r = pari.ellrank([er, pari.ellinit(pari.elltwist(E, -m))])
    res.append((m, cl, I, s, int(r[0]), int(r[1]), int(r[2])))
pickle.dump(res, open(f"explore_{d}_{lo}_{X}.pkl", "wb"))
tab = collections.defaultdict(collections.Counter)
for m, cl, I, s, r1, r2, ss in res:
    tab[(cl, I, s)][(r2 + ss, ss)] += 1
for k in sorted(tab, key=str):
    print(d, k, dict(tab[k]))
