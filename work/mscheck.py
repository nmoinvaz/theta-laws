import sys, time
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
for d in (11, 19):
    N = 2*d*d
    t = time.time()
    M = pari.msinit(N, 2, 1)
    S = pari.mscuspidal(M)
    mf = pari.mfinit([N, 2], 1)
    print(d, "msdim", int(pari.msdim(M)), "cusp", int(pari.msdim(S)), "mfdim S_2", int(pari.mfdim(mf)))
    for p in (3, 5):
        T = pari.mshecke(M, p, S)
        den = pari.denominator(T)
        cp1 = pari.charpoly(T)
        cp2 = pari.charpoly(pari.mfheckemat(mf, p))
        print("  p", p, "den", den, "charpoly equal", bool(cp1 == cp2))
    print("  control T3 vs T5:", bool(pari.charpoly(pari.mshecke(M, 3, S)) == pari.charpoly(pari.mfheckemat(mf, 5))), time.time()-t)
