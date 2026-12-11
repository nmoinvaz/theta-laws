"""Sign mechanism: Q_p = Ẽ(τ_p)·(2πi)^k·∏_{a=1}^{k} t_Λ(a/p) / √p  (k = (p-1)/2, Λ = Z + Zτ_p, t = −2℘/℘') is a
Gaussian rational (weight 0, Galois-equivariant up to (c/p), checked by PSLQ/continued fractions), and the claim is
   Q_p ≡ 1 (mod 𝔓),  𝔓 | π̄_p, i.e.  i ↦ −b mod p.
Control: i ↦ +b (the other prime).  usage: python qcheck.py p1 p2 ..."""

import os
import sys
from fractions import Fraction
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from eis_val import eis_c, sigma_chi, Etilde
from wp import t_lattice


def bfor(p):
    return next(b for b in range(0, 2 * p * p, 2) if (b * b + 1) % (p * p) == 0)


def Qval(p, b, dps):
    mp.mp.dps = dps
    k = (p - 1) // 2
    tau = mp.mpc(b, 1) / (2 * p * p)
    N = int((dps + 5) * 2.31 / (2 * mp.pi / (2 * p * p))) + 10
    E = Etilde(tau, eis_c(p), sigma_chi(N, p, k))
    prod_t = mp.mpf(1)
    for a in range(1, k + 1):
        prod_t *= t_lattice(mp.mpf(a) / p, tau)
    return E * (2j * mp.pi) ** k * prod_t / mp.sqrt(p)


def gauss_rat(q, dps):
    d = 10 ** (dps // 2 - 8)
    fr = Fraction(str(mp.nstr(q.real, dps - 5))).limit_denominator(d)
    fi = Fraction(str(mp.nstr(q.imag, dps - 5))).limit_denominator(d)
    err = max(abs(mp.mpf(fr.numerator) / fr.denominator - q.real), abs(mp.mpf(fi.numerator) / fi.denominator - q.imag))
    err = (
        err if max(fr.denominator, fi.denominator) < 10 ** (dps // 2 - 25) else mp.mpf(1)
    )  # reconstruction must be well inside the bound
    return fr, fi, err


if __name__ == "__main__":
    ok = ctl = tot = 0
    for p in map(int, sys.argv[1:]):
        b = bfor(p)
        dps = 60 + 4 * p
        q = Qval(p, b, dps)
        fr, fi, err = gauss_rat(q, dps)
        good = err < mp.mpf(10) ** -(dps // 2)
        res = []
        for sgn in (-1, 1):  # i ↦ −b (canonical prime), i ↦ +b (control)
            r = sgn * b % p
            if fr.denominator % p == 0 or fi.denominator % p == 0:
                res.append(None)
                continue
            v = (fr.numerator * pow(fr.denominator, -1, p) + fi.numerator * pow(fi.denominator, -1, p) * r) % p
            res.append(v == 1)
        print(
            f"p={p:3d} b={b:5d} rational={good} Q=({fr}) + ({fi})i  denominators prime to p: {res[0] is not None}  "
            f"Q≡1 at i=−b: {res[0]}  at i=+b (control): {res[1]}",
            flush=True,
        )
        tot += 1
        ok += bool(good and res[0])
        ctl += bool(res[1])
    print(f"Q_p ≡ 1 mod 𝔓 at {ok} of {tot}; control (other prime) {ctl} of {tot}")
