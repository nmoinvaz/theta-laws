import sys
sys.path.insert(0, "/home/sprite/w25/laws")
import inert_262 as Q, inert_local2 as LL
for d in Q.DS:
    en=Q.engine(d,400); pari=en.pari
    for k,qmax in ((2,60),(3,60)):
        s=Q.sgn(k)
        sets,extra=Q.pick_sets(en,k,qmax,0) if k==3 else (LL.pick_pairs259(en),[])
        cnt={}
        for T in sets:
            g=LL.group_info(en,T) if k==3 else LL.group_info(en,T)
            key=(g["r"],g["v"])
            cnt[key]=cnt.get(key,0)+1
        print(d,k,cnt,flush=True)
