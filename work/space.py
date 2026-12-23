import os, sys, time, math
sys.path.insert(0, os.path.join(os.path.expanduser('~/w27'), 'laws'))
import cypari2
from inert_weighted import CURVES, kohnen, legendre, on_class
pari = cypari2.Pari(); pari.allocatemem(1500*10**6)
d = int(sys.argv[1]); top = int(sys.argv[2])
t0 = time.time()
E = pari.ellinit(CURVES[d])
mf = pari.mfinit([4*d*d, pari("3/2")], 1)
dim = int(pari.mfdim(mf)); print('dim S', dim, time.time()-t0, flush=True)
K = pari.matid(dim)
for p in [p for p in (3,5,7,11,13,17,19,23) if p != d]:
    K = K * pari.matker((pari.mfheckemat(mf, p*p) - pari.ellap(E, p)) * K)
    print(p, len(K), flush=True)
V = pari.mfcoefs(mf, top) * K
print('dim V', len(K), time.time()-t0, flush=True)
def kernel_dim(cond):
    off = [m for m in range(1, top+1) if cond(m)]
    return len(pari.matker(pari.matrix(len(off), len(K), [V[m, j] for m in off for j in range(len(K))])))
cls = lambda m: legendre(-m, d)
print('plus, no class condition:', kernel_dim(lambda m: m % 4 in (1, 2)))
print('plus, (-m/d)!=-1 (d|m allowed):', kernel_dim(lambda m: m % 4 in (1, 2) or cls(m) == -1))
print('plus, (-m/d)==1 only:', kernel_dim(lambda m: m % 4 in (1, 2) or cls(m) != 1))
print('plus, (-m/d)==-1 only:', kernel_dim(lambda m: m % 4 in (1, 2) or cls(m) != -1))
print('no plus, (-m/d)!=-1:', kernel_dim(lambda m: cls(m) == -1))
print('time', time.time()-t0)
