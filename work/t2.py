import sys, time, itertools
sys.path.insert(0, "/home/sprite/w19/laws")
import inert_261 as J
from inert_257 import inert_primes
from inert_256_fit import f2_space, norm_square_basis
d = int(sys.argv[1]); Q = int(sys.argv[2])
pari = J.new_pari()
en = J.Engine(pari, d, inert_primes(pari, d, Q))
n=0
for T in itertools.combinations(en.pool, 3):
    L = en.law(T, 1)
    if L['dim']<2: continue
    sel = en.sel(T,1)
    x = en.element(sel[0], T)
    t=time.time()
    rnf = pari.rnfequation(en.L, pari("x")**2 - x, 1)
    F = pari.bnfinit(rnf[0], 1)
    S=[2,d]+list(T)
    b = f2_space(pari, F, S)
    els = norm_square_basis(pari, F, b)
    print(T, L['dim'], L['v'], "F cyc", F.bnf_get_cyc(), "basis", len(b), "els", len(els), time.time()-t, flush=True)
    n+=1
    if n>=4: break
