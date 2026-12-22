import sys, time, resource, cypari2
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
for d in map(int, sys.argv[1:]):
    N = 4*d*d
    t = time.time()
    mf = pari.mfinit([N, pari("3/2")], 1)
    t1 = time.time()-t
    dim = int(pari.mfdim(mf))
    t = time.time()
    T = pari.mfheckemat(mf, 9)
    t2 = time.time()-t
    print(f"N={N} dim={dim} mfinit={t1:.1f}s heckemat9={t2:.1f}s maxrss={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f}MB", flush=True)
