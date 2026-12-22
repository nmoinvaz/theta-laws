import sys, time, resource, cypari2
sys.path.insert(0, '/home/sprite/w6/laws')
from inert_weighted import CURVES
d = int(sys.argv[1])
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
E = pari.ellinit(CURVES[d])
t = time.time()
full = pari.mfinit([2*d*d, 2], 4)
dim = int(pari.mfdim(full))
print(f"mfinit([{2*d*d},2],4): dim {dim}, {time.time()-t:.1f}s, maxrss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f} MB", flush=True)
W = pari.matid(dim); used = []
for p in (p for p in range(3, 200) if pari.isprime(p) and p != d):
    t = time.time()
    ap = pari.ellap(E, p)
    W = W * pari.matker((pari.mfheckemat(full, p) - ap) * W)
    used.append(p)
    print(p, 'dim', len(W), f"{time.time()-t:.1f}s maxrss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f} MB", flush=True)
    if p >= 13 and len(W) == 2:
        break
