import cypari2
pari = cypari2.Pari()
CUR = {43: [0,0,1,-860,9707], 163: [0,0,1,-2174420,1234136692]}
PD = {43: "x^12 - 4*x^11 + 4*x^10 + 4*x^9 + 4*x^8 - 98*x^7 + 320*x^6 - 570*x^5 + 662*x^4 - 452*x^3 + 270*x^2 - 368*x + 262",
      163: "x^12 - 20*x^10 + 196*x^8 - 2224*x^6 - 3312*x^4 - 688*x^2 + 400"}
for d in (43, 163):
    E = pari.ellinit(CUR[d]); P = pari(PD[d]); least = {}
    for m in range(3, 400):
        if m % d == 0 or not int(pari.isfundamental(-m)) or m % 8 == 0: continue
        n = m if m % 2 else m // 4
        ok = all(int(pari.kronecker(-d, int(p))) == 1 and int(pari.ellap(E, int(p))) % 2 == 1 for p in pari.factor(n)[0])
        if not ok: continue
        key = ("m", m % 8) if m % 2 else ("4n", (m//4) % 8)
        cnt = sum(sorted(int(pari.poldegree(f)) for f in pari.factormod(P, int(p))[0]) == [6,6] for p in pari.factor(n)[0])
        least.setdefault(key, (m, cnt))
    print(d, sorted(least.items(), key=str))
