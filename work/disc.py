import cypari2
pari = cypari2.Pari()
for d, c in {11:[0,-1,1,-7,10],19:[0,0,1,-38,90],43:[0,0,1,-860,9707],67:[0,0,1,-7370,243528],163:[0,0,1,-2174420,1234136692]}.items():
    E = pari.ellinit(c)
    print(d, pari.ellglobalred(E)[0], E.disc, [int(pari.ellap(E, p)) for p in (3,5,11,13)], pari.ellrootno(E), pari.omega if False else '')
E = pari.ellinit([0,0,1,-860,9707]); print(E.omega(), E.omega()[1]/E.omega()[0])
