import sys
sys.path.insert(0, "/home/sprite/w25/laws"); sys.path.insert(0,"/home/sprite/w25/work")
import exp3 as X3
import inert_262 as Q, inert_259_kappa as K, inert_local2 as LL
from inert_257 import kummer_class
from inert_256_fit import same_class
d=19; q=13
en=Q.engine(d,60); pari=en.pari; pari.setrand(1)
xiE,PE=kummer_class(pari,d,en.Lpol)
print("PE",PE, "xiE", xiE)
T=(q,); g=LL.group_info(en,T); G=g["G"]
xs=[en.element(m,T) for m in G]
tab=K.class_table(pari,en.L,en.Lpol,xs,(2,)+tuple(T))
e=[cm for cm in tab if same_class(pari,en.Lnf,tab[cm][0],xiE)][0]
print("tab xi", tab[e][0], "same as xiE?", tab[e][0]==xiE)
hv=X3.halves(pari,d,PE,q,en.E)
print(hv)
