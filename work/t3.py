import sys, time
sys.path.insert(0, "/home/sprite/w25/work")
import exp_b1 as X
import inert_262 as Q, inert_259_kappa as K, inert_local2 as LL
en = Q.engine(19, 60); pari = en.pari; pari.setrand(1)
T=(13,); g=LL.group_info(en,T)
xs=[en.element(m,T) for m in g["G"]]
tab=K.class_table(pari,en.L,en.Lpol,xs,(2,)+tuple(T))
w=pari.idealprimedec(en.L,2)[0]
for cm in tab:
    xi=tab[cm][0]
    eq=pari.rnfequation(en.L,pari("x")**2-xi,1)
    R=pari.rnfinit(en.L,pari("x")**2-xi)
    fld=dict(R=R)
    for D in (-1,-19):
        t0=time.time()
        z=X.find_zD(en,fld,xi,D,seed=1)
        zr=pari.rnfeltabstorel(R,z)
        nm=pari.lift(pari.rnfeltnorm(R,zr))
        print(cm,D,"v(N z - D)=",pari.nfeltval(en.L,nm-D,w), f"{time.time()-t0:.1f}s")
