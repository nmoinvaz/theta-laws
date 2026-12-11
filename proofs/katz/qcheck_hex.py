"""Hexagonal analog of qcheck.py: τ = (b + √−3)/(2p²) (b odd, b² ≡ −3 mod 4p²) and τ + ½, p ≡ 1 mod 12.
Q_p = Ẽ(τ)(2πi)^k ∏_{a≤k} t_Λ(a/p)/√p ∈ Q(√−3) (Galois argument as before), claim Q_p ≡ 1 mod 𝔓, 𝔓 | q̄: √−3 ↦ −b mod p.
Control: √−3 ↦ +b.   usage: python qcheck_hex.py p1 p2 ..."""

import os
import sys
from fractions import Fraction
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from eis_val import eis_c, sigma_chi, Etilde
from wp import t_lattice


def bhex(p):
    return next(b for b in range(1, 4 * p * p, 2) if (b * b + 3) % (4 * p * p) == 0)


def Qhex(p, bb, dps):
    mp.mp.dps = dps
    k = (p - 1) // 2
    s3 = mp.sqrt(3)
    tau = mp.mpc(bb, s3) / (2 * p * p)
    N = int((dps + 5) * 2.31 / (2 * mp.pi * s3 / (2 * p * p))) + 10
    E = Etilde(tau, eis_c(p), sigma_chi(N, p, k))
    pt = mp.mpf(1)
    for a in range(1, k + 1):
        pt *= t_lattice(mp.mpf(a) / p, tau)
    return E * (2j * mp.pi) ** k * pt / mp.sqrt(p)


def rat2(q, dps):
    d = 10 ** (dps // 2 - 25)
    s3 = mp.sqrt(3)
    fr = Fraction(str(mp.nstr(q.real, dps - 5))).limit_denominator(d)
    fi = Fraction(str(mp.nstr(q.imag / s3, dps - 5))).limit_denominator(d)
    err = max(
        abs(mp.mpf(fr.numerator) / fr.denominator - q.real), abs(mp.mpf(fi.numerator) / fi.denominator * s3 - q.imag)
    )
    ok = err < mp.mpf(10) ** -(dps // 2) and max(fr.denominator, fi.denominator) < d
    return fr, fi, ok


if __name__ == "__main__":
    ok = ctl = tot = 0
    for p in map(int, sys.argv[1:]):
        b = bhex(p)
        for tag, bb in (("τ", b), ("τ+½", b + p * p)):
            dps = 60 + 4 * p
            q = Qhex(p, bb, dps)
            fr, fi, good = rat2(q, dps)
            res = []
            for sgn in (-1, 1):
                r = sgn * b % p
                if fr.denominator % p == 0 or fi.denominator % p == 0:
                    res.append(None)
                    continue
                v = (fr.numerator * pow(fr.denominator, -1, p) + fi.numerator * pow(fi.denominator, -1, p) * r) % p
                res.append(v == 1)
            print(
                f"p={p:3d} {tag:4s} b={bb:6d} rational={good} Q=({fr}) + ({fi})√−3  "
                f"Q≡1 at √−3=−b: {res[0]}  at +b (control): {res[1]}",
                flush=True,
            )
            tot += 1
            ok += bool(good and res[0])
            ctl += bool(res[1])
    print(f"Q_p ≡ 1 mod 𝔓 at {ok} of {tot}; control (other prime) {ctl} of {tot}")
