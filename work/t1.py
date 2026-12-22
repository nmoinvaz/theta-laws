import sys, time
sys.path.insert(0,'/home/sprite/w9/laws')
import cypari2
from inert_weighted import CURVES
pari=cypari2.Pari(); pari.allocatemem(10**9)
for d in (163, 11):
    E=pari.ellinit(CURVES[d]); er=pari.ellrankinit(E)
    for q in (4999, 4987, 3):
        if int(pari.kronecker(-d,q))!=-1: continue
        m = q if q%4==3 else 4*q
        t=time.time(); r=pari.ellrank([er,pari.ellinit(pari.elltwist(E,-m))]); print(d,q,m,r[:3],time.time()-t, flush=True)
print(CURVES[11], pari.ellrank(pari.ellinit(CURVES[11]))[:4])
