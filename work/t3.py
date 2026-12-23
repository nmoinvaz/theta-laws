import sys, time, itertools
sys.path.insert(0, "/home/sprite/w19/laws")
import inert_261 as J
from inert_257 import inert_primes
from collections import Counter
d = int(sys.argv[1]); Q = int(sys.argv[2])
t=time.time()
pari = J.new_pari()
en = J.Engine(pari, d, inert_primes(pari, d, Q))
Z = [q for q in en.pool if en.law((q,),1)['v']==0]
print(d, "pool", len(en.pool), "Z", len(Z), Z[:30], time.time()-t, flush=True)
cnt=Counter(); r4=[]
for T in itertools.combinations(en.pool,3):
    L=en.law(T,1); cnt[(L['dim'],L['v'])]+=1
    if L['dim']==4: r4.append(T)
print(cnt, "r4 triples:", len(r4), sorted(r4, key=lambda T:T[0]*T[1]*T[2])[:8], time.time()-t)
