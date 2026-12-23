import sys, itertools
sys.path.insert(0, "/home/sprite/w25/laws")
import inert_base as B
import inert_262 as Q, inert_259_kappa as K, inert_local2 as LL
from inert_256_fit import same_class
from inert_257 import kummer_class
from collections import Counter
for d in (43, 163):
    en = Q.engine(d, 150); pari = en.pari; pari.setrand(1)
    xiE, PE = kummer_class(pari, d, en.Lpol)
    qs = [q for q in en.pool if q <= 150 and len(en.sel((q,), 1)) >= 2]
    for q in qs[:6]:
        T=(q,); g=LL.group_info(en,T); G=g["G"]
        xs=[en.element(m,T) for m in G]
        tab=K.class_table(pari,en.L,en.Lpol,xs,(2,)+T)
        engm={cm:Q.eng_mask(G,cm) for cm in Q.class_masks(2)}
        e=[cm for cm in tab if same_class(pari,en.Lnf,tab[cm][0],xiE)][0]
        fld=LL.det_field(en,T,tab,e,{}); F=fld["F"]; xi=tab[e][0]; triv2=bool(tab[e][1][0])
        sol=None
        for x in (cm for cm in tab if cm!=e):
            sol=Q.norm_solutions(en,T,fld,engm[x])
            if sol is not None: break
        part,kern=sol
        d1,d2,info=B.align_data(en,fld,tab,e,xiE,PE,q)
        prd=pari.idealprimedec(F,d)
        print(d,q,"primes over d (e,f):",[(int(p[2]),int(p[3])) for p in prd], "xi trivial at d:", tab[e][1][0] if False else None)
        zc={}
        rows=[]
        for c in range(1<<len(kern)):
            bits=part
            for i,kv in enumerate(kern):
                if c>>i&1: bits^=kv
            al=Q.alpha_of(pari,fld,bits)
            a2=B.ell2(en,fld,xi,triv2,al,-d,zc)
            ai=B.ell_inf(pari,F,al)
            aq=B.sym_pair(pari,F,al,-d,d1,d2,0,0)
            ad=a2^ai^aq
            sy=[int(pari.nfhilbert(F,-d,al,p)==-1) for p in prd]
            rows.append((ad,sy))
        # which linear combos of sy equal ad (+const) for all alpha
        res=[]
        for sub in itertools.product((0,1),repeat=len(prd)):
            vals={ad^sum(s*y for s,y in zip(sub,sy))%2 for ad,sy in rows}
            if len(vals)==1: res.append((sub,list(vals)[0]))
        print("   combos:",res)
