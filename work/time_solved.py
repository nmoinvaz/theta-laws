import sys, time
sys.path.insert(0, "/home/sprite/w10/laws")
import cypari2
from inert_190_proof import solved
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
t = time.time(); out = solved(pari, 19, 3); print("solved", time.time()-t, {k: len(v) for k, v in out.items()}, flush=True)
print(repr({k: [(G, tuple(int(x) for x in mu), tuple(int(x) for x in v), str(c)) for G, mu, v, c in rows] for k, rows in out.items()}))
