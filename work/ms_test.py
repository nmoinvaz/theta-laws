import sys, time, resource, cypari2
sys.path.insert(0, '/home/sprite/w6/laws')
from inert_weighted import CURVES
d = int(sys.argv[1]); ps = [int(x) for x in sys.argv[2:]]
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
E = pari.ellinit(CURVES[d])
t = time.time()
M = pari.msinit(2*d*d, 2, 1)
print('msinit', time.time()-t, 'dim', pari.msdim(M), resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024, 'MB', flush=True)
t = time.time()
Mc = pari.mscuspidal(M)
Ms = Mc[0]
print('mscuspidal', time.time()-t, 'dim', len(Ms), flush=True)
W = None
for p in ps:
    t = time.time()
    T = pari.mshecke(M, p)
    Tc = pari.matsolve(Ms, T*Ms) if False else None
    ap = int(pari.ellap(E, p))
    print(p, 'mshecke', time.time()-t, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024, 'MB', flush=True)
    A = T - ap
    ker = pari.matker(A)
    print('  kernel dim on full ms+', len(ker), flush=True)
