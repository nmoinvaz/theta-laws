import sys, time
sys.path.insert(0, "/home/sprite/w22/laws")
import inert_261 as J, inert_262 as I
from inert_257 import inert_primes
d = int(sys.argv[1])
pari = J.new_pari(); pari.allocatemem(10**9)
qs = inert_primes(pari, d, 2000)
en = J.Engine(pari, d, qs)
t0=time.time()
xi,P = I.P.kummer_class(pari, d, en.Lpol) if hasattr(I.P,'kummer_class') else (None,None)
good=[]
for q in qs:
    G = en.sel((q,), 1)
    if len(G)==2: good.append(q)
    else: assert len(G)==0
print(d, len(qs), "inert; r=2 at", len(good), good[:12], time.time()-t0)
q=good[-1]; T=(q,)
G=en.sel(T,1)
cls=[]
for c in range(1,4):
    m=0
    for i,g in enumerate(G):
        if c>>i&1: m^=g
    cls.append(m)
cache={}
for e in cls:
    t1=time.time()
    xi=en.element(e,T)
    fld=I.field(en,T,{e:(xi,)},e,cache)
    F=fld["F"]
    su=pari.bnfsunit(F,[pr for p in [2,d,q] for pr in pari.idealprimedec(F,p)])
    print(q, e, "dimF(S,2)", len(fld["basis"]), "ClS", [int(c) for c in su[4][1]], "cyc F", [int(c) for c in F.bnf_get_cyc()], round(time.time()-t1,1), flush=True)
