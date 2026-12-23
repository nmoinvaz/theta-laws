import sys
sys.path.insert(0, "/home/sprite/w25/laws"); sys.path.insert(0,"/home/sprite/w25/work")
import exp3 as X3
import inert_262 as Q, inert_259_kappa as K, inert_local2 as LL
from inert_257 import kummer_class
from inert_256_fit import same_class
d=43; q=71
en=Q.engine(d,100); pari=en.pari; pari.setrand(1)
xiE,PE=kummer_class(pari,d,en.Lpol)
print("PE",PE,"xiE",xiE)
T=(q,); g=LL.group_info(en,T); G=g["G"]
xs=[en.element(m,T) for m in G]
tab=K.class_table(pari,en.L,en.Lpol,xs,(2,)+tuple(T))
e=[cm for cm in tab if same_class(pari,en.Lnf,tab[cm][0],xiE)][0]
fld=LL.det_field(en,T,tab,e,{}); F=fld["F"]
prs=pari.idealprimedec(F,q); print([(int(p[2]),int(p[3])) for p in prs])
hv=X3.halves(pari,d,PE,q,en.E,1)
print(hv["halves"], hv["rX"], hv["A4"])
R=fld["R"]; xi=tab[e][0]
for h in hv["halves"]:
  for p in prs:
    mp=pari.nfmodprinit(F,p)
    t_abs=pari.lift(pari.rnfeltreltoabs(R,pari(f"Mod(t, x^2 - ({xi}))")))
    tb=pari.nfmodpr(F,t_abs,mp)
    print("deg",p[3],"tbar",tb,"f(tb)",tb**3+hv["A4"]*tb-0, "XP-t", (int(hv["X"].numerator())*pari(1)/int(hv["den"]) if False else None))
    print("   (XR-t)^2-f'(t)=", (h["X"]-tb)**2-(3*tb**2+hv["A4"]))
