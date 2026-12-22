import cypari2
pari = cypari2.Pari()
CUR = {43: [0,0,1,-860,9707], 163: [0,0,1,-2174420,1234136692]}
for d,c in CUR.items():
    E = pari.ellinit(c)
    print(d, "cond", pari.ellglobalred(E)[0], "d^2", d*d, "tors", pari.elltors(E)[0], "j", E.j)
    a4=-27*int(E[9]); a6=-54*int(E[10])
    f = pari(f"x^3+({a4})*x+({a6})")
    print("  nfdisc", pari.nfdisc(f), "irreducible", pari.polisirreducible(f), "decomp 2:", pari.idealprimedec(pari.nfinit(f),2), )
    print("  decomp d:", [(int(p[2]),int(p[3])) for p in pari.idealprimedec(pari.nfinit(f),d)], "2:", [(int(p[2]),int(p[3])) for p in pari.idealprimedec(pari.nfinit(f),2)])
