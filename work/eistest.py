import time, sys
import cypari2
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
for d in (11, 43, 67):
    N = 2*d*d
    t = time.time()
    mf = pari.mfinit([N, 2], 3)
    n = int(pari.mfdim(mf))
    T3 = pari.mfheckemat(mf, 3)
    print(d, N, "Eis dim", n, "det T3 =", pari.matdet(T3), "charpoly(0)", pari.subst(pari.charpoly(T3), "x", 0), time.time() - t, flush=True)
