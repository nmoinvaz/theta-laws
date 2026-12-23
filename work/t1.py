import sys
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
for cm,(xi,*rest) in tab.items():
    print(cm, rest[0][:3] if rest else None)
for cm in tab:
    xi=tab[cm][0]
    pol=pari("x")**2-xi
    Tn=pari.rnfisnorminit(en.Lpol,pol,2)
    for D in (-1,-19,3,7,-13):
        res=pari.rnfisnorm(Tn,D)
        print(cm, D, res[1])
