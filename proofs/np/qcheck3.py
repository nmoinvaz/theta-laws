"""Q_np = Etilde(tau_np) (2 pi i)^k prod_{a<=k} t_Lambda(a/p) / sqrt(p), Lambda = Z + Z tau_np, tau_np = (b' + i)/(2 n^2
p^2).
The period step at np: Q_np is a Gaussian rational and Q_np == 1 mod P, P | conj(pi_p), i -> -b' mod p.
Control: i -> +b' (other prime).  usage: python qcheck3.py n p dps"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "katz"))
import mpmath as mp
from eis_val import eis_c, sigma_chi, Etilde
from wp import t_lattice
from qcheck import gauss_rat
from base import bs

n, p, dps = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
mp.mp.dps = dps
k = (p - 1) // 2
for b in bs((n * p) ** 2):
    if b % (n * n) != bs(n * n)[0] % (n * n) and False:
        continue
    tau = mp.mpc(b, 1) / (2 * (n * p) ** 2)
    N = int((dps + 5) * 2.31 / (2 * mp.pi / (2 * (n * p) ** 2))) + 10
    E = Etilde(tau, eis_c(p), sigma_chi(N, p, k))
    prod_t = mp.mpf(1)
    for a in range(1, k + 1):
        prod_t *= t_lattice(mp.mpf(a) / p, tau)
    Q = E * (2j * mp.pi) ** k * prod_t / mp.sqrt(p)
    fr, fi, err = gauss_rat(Q, dps)
    good = err < mp.mpf(10) ** -(dps // 2)
    res = []
    for sgn in (-1, 1):
        r = sgn * b % p
        if fr.denominator % p == 0 or fi.denominator % p == 0:
            res.append(None)
            continue
        res.append((fr.numerator * pow(fr.denominator, -1, p) + fi.numerator * pow(fi.denominator, -1, p) * r) % p == 1)
    print(
        f"n={n} p={p} b={b}: Q rational={good}  Q = ({fr}) + ({fi})i   Q==1 mod P (i->-b): {res[0]};  control "
        f"(i->+b): {res[1]}",
        flush=True,
    )
