import sys, time, cypari2
sys.path.insert(0,"/home/sprite/w20/laws")
from inert_weighted import CURVES
pari=cypari2.Pari(); pari.allocatemem(1500*10**6)
d=11; E=pari.ellinit(CURVES[d])
for q in [8291, 8297,8311,8317]:
    for m in [q if q%4==3 else 4*q]:
        T=pari.ellinit(pari.elltwist(E,-m)); t=time.time()
        try:
            print(q, pari.ellrank(T)[:3], time.time()-t, flush=True)
        except Exception as e: print(q,"err",str(e)[:80], time.time()-t, flush=True)
