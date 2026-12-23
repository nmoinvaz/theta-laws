import sys
sys.path.insert(0, "/home/sprite/w25/laws")
import inert_262 as Q, inert_local2 as LL, inert_259_kappa as K
from inert_256_fit import same_class
from inert_257 import kummer_class
from collections import Counter
for d in Q.DS:
    en=Q.engine(d,400); pari=en.pari; pari.setrand(1)
    xiE,PE=kummer_class(pari,d,en.Lpol)
    for k in (2,3):
        sets,extra=Q.pick_sets(en,k,60,0) if k==3 else (LL.pick_pairs259(en),[])
        cnt=Counter()
        for T in sets:
            g=LL.group_info(en,T)
            G=g["G"]; r=g["r"]
            xs=[en.element(m,T) for m in G]
            tab=K.class_table(pari,en.L,en.Lpol,xs,(2,)+tuple(T))
            has=[cm for cm in tab if same_class(pari,en.Lnf,tab[cm][0],xiE)]
            cnt[(r,g["v"],g["a"],len(has))]+=1
        print(d,k,dict(cnt),flush=True)
