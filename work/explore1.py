import pickle, sys, cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
W='/home/sprite/w7/work/'
I1={(11,13):1,(19,13):3,(43,19):3,(67,11):1,(163,5):0}
CUR = {11: [0,-1,1,-7,10], 19: [0,0,1,-38,90], 43: [0,0,1,-860,9707], 67: [0,0,1,-7370,243528], 163: [0,0,1,-2174420,1234136692]}
for (d,q),i1 in I1.items():
    X={11:60000,19:60000,43:100000,67:60000,163:60000}[d]
    Lpol, sel = pickle.load(open(f"{W}sel_{d}_{q}.pkl","rb"))
    Lnf=pari.nfinit(Lpol)
    mul = lambda u, v: pari.lift(pari.Mod(u*v, Lpol))
    issq = lambda u: len(pari.nffactor(Lnf, pari("y")**2 - u)[0]) == 2
    E=pari.ellinit(CUR[d]); a4=-27*int(E[9]); a6=-54*int(E[10])
    rows=pickle.load(open(f"{W}fam_{d}_{q}_{X}.pkl","rb"))
    print(d,q,"i1",i1)
    k=0
    for m,fa,r1,r2,s in rows:
        if r1==0: continue
        D=-m
        Et=pari.ellinit([0,0,0,a4*D*D,a6*D**3]); r=pari.ellrank(Et)
        cl=[]
        for Pt in r[3]:
            x=Pt[0]; u=pari.lift(pari.Mod(pari.denominator(x)*(x-D*pari("t")),Lpol))
            cl.append([i for i,sv in enumerate(sel) if issq(mul(u,sv))])
        print("  m",m,"class2",("m",m%8) if m%2 else ("4n",m//4%8),"r1",r1,"classes",cl)
        k+=1
        if k>=8: break
