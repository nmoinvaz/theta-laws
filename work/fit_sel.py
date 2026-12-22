"""Selmer classes of the family: usage python fit_sel.py d q X"""
import sys, pickle, itertools, collections
import cypari2
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
d, q, X = map(int, sys.argv[1:4])
CUR = {11: [0,-1,1,-7,10], 19: [0,0,1,-38,90], 43: [0,0,1,-860,9707], 67: [0,0,1,-7370,243528], 163: [0,0,1,-2174420,1234136692]}
E = pari.ellinit(CUR[d]); a4 = -27*int(E[9]); a6 = -54*int(E[10])
Lpol = pari(f"t^3 + ({a4})*t + ({a6})"); Lnf = pari.nfinit(Lpol); Lb = pari.bnfinit(Lpol, 1)
print("L disc", pari.nfdisc(Lpol), "cl", Lb.bnf_get_cyc(), "q in L:", [(int(p[2]), int(p[3])) for p in pari.idealprimedec(Lnf, q)])
S = [pr for p in (2, d, q) for pr in pari.idealprimedec(Lb, p)]
gens = [pari.lift(pari.nfbasistoalg(Lb, u)) for u in pari.bnfsunit(Lb, S)[0]] + [pari.lift(pari.nfbasistoalg(Lb, u)) for u in Lb.bnf_get_fu()] + [pari.lift(Lb.bnf_get_tu()[1])]
mul = lambda u, v: pari.lift(pari.Mod(u*v, Lpol))
issq = lambda u: len(pari.nffactor(Lnf, pari("y")**2 - u)[0]) == 2
sel = []
for r in range(1, len(gens)+1):
    for sub in itertools.combinations(gens, r):
        u = pari(1)
        for g in sub: u = mul(u, g)
        if pari.issquare(pari.norm(pari.Mod(u, Lpol))): sel.append(u)
print("rank L(S,2)", len(gens), "H^1(G_S,V) classes (nonzero)", len(sel))
rows = pickle.load(open(f"fam_{d}_{q}_{X}.pkl", "rb"))
er = pari.ellrankinit(E)
seen = collections.Counter()
for m, fa, r1, r2, s in rows:
    if r1 != 2: continue
    D = -m
    Et = pari.ellinit([0,0,0,a4*D*D, a6*D**3])
    r = pari.ellrank(Et)
    cl = []
    for Pt in r[3]:
        x = Pt[0]
        u = pari.lift(pari.Mod(pari.denominator(x)*(x - D*pari("t")), Lpol))
        idx = [i for i, sv in enumerate(sel) if issq(mul(u, sv))]
        cl.append(idx[0] if idx else None)
    c2 = ("m", m % 8) if m % 2 else ("4n", (m//4) % 8)
    seen[(c2, tuple(sorted(cl, key=str)))] += 1
    if sum(seen.values()) >= 40: break
for k, v in sorted(seen.items(), key=str): print(k, v)
pickle.dump((Lpol, sel), open(f"sel_{d}_{q}.pkl", "wb"))
