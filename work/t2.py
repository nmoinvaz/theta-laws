import sys, random
sys.path.insert(0, "/home/sprite/w25/laws")
import inert_262 as Q
import inert_259_kappa as K
import inert_local2 as LL
en = Q.engine(19, 60)
pari = en.pari
pari.setrand(1)
T=(13,)
g = LL.group_info(en, T)
G=g["G"]; r=g["r"]
xs=[en.element(m,T) for m in G]
tab=K.class_table(pari,en.L,en.Lpol,xs,(2,)+tuple(T))
L,Lpol=en.L,en.Lpol
w=pari.idealprimedec(L,2)[0]
theta=pari.Mod(pari("t"),Lpol)
for cm in tab:
    xi=tab[cm][0]
    print(cm,"triv at 2:",tab[cm][1][0], "val xi", pari.nfeltval(L,xi,w))
    for D in (-1,-19):
        rng=random.Random(1)
        rnd=lambda: pari.lift(sum(rng.randint(-6,6)*theta**i for i in range(3)))
        best=-99; cnt=0
        for _ in range(20000):
            a,b,t=rnd(),rnd(),rnd()
            if t==0: continue
            nm=pari.lift(pari.Mod(a*a-xi*b*b-D*t*t,Lpol))
            if nm==0: print("zero"); break
            v=int(pari.nfeltval(L,nm,w))-2*int(pari.nfeltval(L,t,w))
            best=max(best,v)
            cnt+= v>=9
        print("  D",D,"best",best,"count>=9",cnt)
