import sys, time
sys.path.insert(0, "/home/sprite/w22/laws")
import inert_261 as J
from inert_257 import inert_primes
d = int(sys.argv[1]); n = int(sys.argv[2])
pari = J.new_pari()
t0 = time.time()
qs = inert_primes(pari, d, 2000)
print(len(qs), "inert q <= 2000")
en = J.Engine(pari, d, qs[:n])
print("engine", n, time.time() - t0)
