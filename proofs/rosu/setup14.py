"""Shared helpers for chk14.py and chk21.py: the point b, the ideal A, Rosu's sums R and the pass counters."""

import cmath
import math

from base import primary
from th import theta
from t3 import kA


def ck(z):  # exponent of omega, or None if not a cube root of unity
    e = cmath.phase(z) / (2 * math.pi / 3)
    return round(e) % 3 if abs(abs(z) - 1) < 1e-6 and abs(e - round(e)) < 1e-6 else None


def pick_b(p):
    a, b_ = primary(p)
    c, d = -a, -b_
    s, t = c * c - d * d, 2 * c * d - d * d
    w2 = (-s * pow(t, -1, p * p)) % (p * p)
    w1 = (-c * pow(d, -1, p)) % p
    b0 = (2 * w2 + 1) % (p * p)
    b = next(x for x in range(b0, b0 + 6 * p * p + 1, p * p) if x % 2 == 1 and x % 3 == 0)
    b -= 6 * p * p * round(b / (6 * p * p))
    if ((b * b + 3) // (12 * p * p)) % p == 0:
        b += 6 * p * p
    return a, b_, w1, b


def nA(p, b, three):
    a_ = (b * b + 3) // ((12 if three else 4) * p * p)
    kk = kA(p, b, three)
    m = kk[1]
    n = (kk[0] - m * ((1 - b) // 2)) // a_
    assert n * a_ + m * ((1 - b) // 2) == kk[0]
    return a_, m, n


def Rsum(p, tab, u, v, E, rs=None):
    th0 = theta(p, 0, u, v, E)
    ks = range(1, p) if rs is None else rs
    return sum(tab[k] * theta(p, next(x for x in range(k, 6 * p, p) if x % 6 == 1), u, v, E) / th0 for k in ks)


C = {}


def cnt(name, ok, n=1):
    c = C.setdefault(name, [0, 0])
    c[0] += int(ok)
    c[1] += n
