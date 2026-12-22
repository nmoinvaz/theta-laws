import pickle, cypari2
pari = cypari2.Pari(); pari.allocatemem(10**9)
W='/home/sprite/w7/work/'
for d,q in [(11,13),(19,13),(43,19),(67,11),(163,5)]:
    Lpol, sel = pickle.load(open(f"{W}sel_{d}_{q}.pkl","rb"))
    x, els, Fs, bs = pickle.load(open(f"{W}fit_{d}_{q}.pkl","rb"))
    Lb = pari.bnfinit(Lpol,1)
    print(d,q,Lpol,[str(s) for s in sel])
    for i,s in enumerate(sel):
        eq = pari.rnfequation(Lb, pari("x")**2 - s, 1)
        print("  ",i,str(eq[0])==Fs)
