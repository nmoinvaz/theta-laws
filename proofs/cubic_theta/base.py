"""Shared setup for the theta side of (15) and (21): the CM point z_R, the characters, eta values."""

import math
import os
import sys
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "laws"))
from common import isprime  # noqa
from hexagon import primary, mul  # noqa

mp.mp.dps = 40
OM = mp.e ** (2j * mp.pi / 3)


def setup(p):
    """a+bw = primary of norm p (pi1 = -(a+b w)); w1 = w mod pi1; b odd, 3|b, b = 2 w2 + 1 mod p^2."""
    a, b_ = primary(p)
    c, d = -a, -b_  # pi1 = c + d w
    s, t = c * c - d * d, 2 * c * d - d * d  # pi1^2 = s + t w
    w2 = (-s * pow(t, -1, p * p)) % (p * p)
    w1 = (-c * pow(d, -1, p)) % p  # w = w1 mod pi1
    b0 = (2 * w2 + 1) % (p * p)
    b = next(x for x in range(b0, b0 + 6 * p * p + 1, p * p) if x % 2 == 1 and x % 3 == 0)
    return dict(p=p, a=a, b_=b_, pi1=(c, d), w1=w1, w2=w2, b=b)


def chi_exp(m, p, w1):
    """j with (m/pibar1)_3 = w^(-j) as in c1.py: m^((p-1)/3) = w1^j mod p"""
    return [1, w1, w1 * w1 % p].index(pow(m % p, (p - 1) // 3, p))


def a_eta(m):
    return (-1) ** ((m + 1) // 6)


def eta_twist(z, p, w1, kind=1, terms=None, mmax=None):
    """Σ over m ≡ −1 mod 6 of χ(m)^kind (−1)^((m+1)/6) e^(2πi m² z/24); kind 1 is χ = (·/π̄_1)_3, −1 its
    conjugate, 0 none"""
    z = mp.mpmathify(z)
    if mmax is None:
        mmax = int(math.sqrt(24 * mp.mp.dps * 2.31 / (2 * math.pi * float(z.imag)))) + 10
    tot = mp.mpc(0)
    for n in range(-(mmax // 6) - 1, mmax // 6 + 2):
        m = 6 * n - 1
        if kind == 0:
            ch = 1
        else:
            if m % p == 0:
                continue
            ch = OM ** (-chi_exp(m, p, w1) * kind)
        tot += ch * a_eta(m) * mp.e ** (2j * mp.pi * m * m * z / 24)
    return tot


def eta_dk(z, k, mmax=None):
    """D^k eta(z) with D = (1/2 pi i) d/dz, i.e. sum a(m) (m^2/24)^k q^(m^2/24)"""
    z = mp.mpmathify(z)
    if mmax is None:
        mmax = int(math.sqrt(24 * mp.mp.dps * 2.31 / (2 * math.pi * float(z.imag)))) + 10
    tot = mp.mpc(0)
    for n in range(-(mmax // 6) - 1, mmax // 6 + 2):
        m = 6 * n - 1
        tot += a_eta(m) * (mp.mpf(m * m) / 24) ** k * mp.e ** (2j * mp.pi * m * m * z / 24)
    return tot


def dpow(vals, w, k, z):
    """partial^k of a weight-w form from D^i values vals[0..k]:
    partial_k^n = sum_m (-1)^(n-m) C(n,m) (w+n-1)!/(w+m-1)! Y^(n-m) D^m, Y = 1/(4 pi Im z)   [GMR Cor 2.4 proof]"""
    Y = 1 / (4 * mp.pi * z.imag)
    tot = mp.mpc(0)
    for m in range(k + 1):
        tot += (-1) ** (k - m) * mp.binomial(k, m) * mp.rf(w + m, k - m) * Y ** (k - m) * vals[m]
    return tot
