import sys, time, itertools
sys.path.insert(0, "/home/sprite/w19/laws")
import inert_261 as J
from inert_257 import inert_primes
d = int(sys.argv[1]); Q = int(sys.argv[2])
t=time.time()
pari = J.new_pari()
en = J.Engine(pari, d, inert_primes(pari, d, Q))
en.Q = Q
print("engine", time.time()-t, en.pool)
from collections import Counter
cnt = Counter()
for T in itertools.combinations(en.pool, 3):
    L = en.law(T, 1)
    cnt[(L['dim'], L['v'])] += 1
print(cnt, time.time()-t)
