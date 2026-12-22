import sys, time
import cypari2
sys.path.insert(0, "/home/sprite/w12/laws")
from inert_190_level import Weil, psi_of, make_A
from inert_weighted import unit_form, isotropic
d, q = 163, 7
G = [[610, -292, -300], [-292, 640, -316], [-300, -316, 1024]]
pari = cypari2.Pari()
t = time.time()
mu, v = unit_form(G, d), isotropic(G, q)
W = Weil(pari, d, q, G, mu, v)
print("setup", time.time() - t, W.a2, W.exps, flush=True)
N = 4 * d * d
for c, dl in ((N, 3), (N, 5), (2 * N, 7), (-N, 7)):
    t = time.time()
    ps, ok, info = psi_of(W, make_A(c, dl))
    print(c, dl, abs(ps - 1), ok, time.time() - t, flush=True)
