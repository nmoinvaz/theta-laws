"""v_d = psi on Lambda_d for psi an odd character mod d, and for a random odd function: eigen property under Gamma0(4d^2)"""
import cmath, math, random, sys
import cypari2
import numpy as np
sys.path.insert(0, "/home/sprite/w12/work"); sys.path.insert(0, "/home/sprite/w12/laws")
from t12_weil import Setup, make_A
from inert_190_level import proof_rows
from inert_weighted import legendre
d = int(sys.argv[1]); q = {11: 7, 19: 3, 43: 7}[d]
pari = cypari2.Pari()
G, mu, v = proof_rows(pari, d, q)[0]
S = Setup(pari, d, q, G, mu, v)
g = int(pari.znprimroot(d)); dlog = {pow(g, k, d): k for k in range(d - 1)}
def char(j):
    return lambda k: cmath.exp(2j * math.pi * j * dlog[int(k) % d] / (d - 1))
rnd = {k: 0 for k in range(d)}
for k in range(1, (d + 1) // 2):
    z = cmath.exp(2j * math.pi * random.random()); rnd[k] = z; rnd[d - k] = -z
N = 4 * d * d
for c, dl in ((N, 3), (N, 5), (2 * N, 7), (-N, 13)):
    A = make_A(c, dl)
    out = []
    for j in (1, 3, d - 1 - 1 if (d - 2) % 2 else d - 2):
        if j % 2 == 0: continue
        chi = char(j)
        cq, c2, cd, info = S.run(A, chi=chi)
        out.append((j, round(abs(cd / (chi(dl) * legendre(dl, d)) - 1), 9), round(info["d_spread"], 9)))
    cq, c2, cd, info = S.run(A, chi=lambda k: rnd[int(k) % d])
    print(f"A={A}: [odd character j, |lambda_d/(chi_j(delta)(delta/d)) - 1|, spread] = {out}; random odd psi: spread = {info['d_spread']:.3f}")
