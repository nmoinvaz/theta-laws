import sys, itertools
sys.path.insert(0, "/home/sprite/w19/laws")
import inert_261 as J
from inert_257 import inert_primes
from collections import Counter
d=int(sys.argv[1]); k=int(sys.argv[2]); Q=int(sys.argv[3])
pari=J.new_pari()
en=J.Engine(pari,d,inert_primes(pari,d,Q))
s=1 if k%2 else -1
tot=Counter()
for T in itertools.combinations([q for q in en.pool if q<=Q],k):
    G=en.sel(T,s)
    r=len(G)
    if r<2: continue
    # all planes
    def lam(x): return tuple(en.at(x,T,q)[2] for q in T)
    classes={}
    for c in range(1,1<<r):
        x=0
        for i,g in enumerate(G):
            if c>>i&1: x^=g
        classes[c]=lam(x)
    forced_planes=0; planes=0
    for a,b in itertools.combinations(range(1,1<<r),2):
        c3=a^b
        if c3<b: continue  # unique plane rep: a<b<c3
        if not (a<b<c3): continue
        planes+=1
        pl=(a,b,c3)
        best=min(sum(1 for t in range(k) if classes[e][t] and classes[x][t]) for e in pl for x in pl if e!=x)
        forced_planes+= best>0
    tot[(r,planes,forced_planes)]+=1
print(d,k,dict(tot))
