import sys, time
sys.path.insert(0, '/home/sprite/w6/laws')
import cypari2
import inert_190_proof as P
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
d = int(sys.argv[1]); ps = tuple(int(x) for x in sys.argv[2:])
t = time.time()
print(P.weight2_symbols(pari, d, ps), time.time()-t, P.peak_mb())
