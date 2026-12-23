import sys, time
sys.path.insert(0, "/home/sprite/w22/laws")
import cypari2
import inert_261 as J, inert_262 as I
from inert_257 import inert_primes
d = int(sys.argv[1]); q=int(sys.argv[2])
pari = J.new_pari(); pari.allocatemem(10**9)
en = J.Engine(pari, d, [q]); T=(q,)
G = en.sel(T, 1)
for c in range(1,4):
    m=0
    for i,g in enumerate(G):
        if c>>i&1: m^=g
    xi=en.element(m,T)
    t=time.time()
    rnf=pari.rnfequation(en.L, pari("x")**2-xi,1)
    F=pari.bnfinit(rnf[0],1)
    t1=time.time()-t
    t=time.time()
    r=pari("(F)->alarm(60, bnfcertify(F))")(F)
    r=str(r)[:50]
    print(q, m, "disc", pari.nfdisc(rnf[0]) if False else "", "bnfinit", round(t1,2), "certify", r, round(time.time()-t,1), flush=True)
