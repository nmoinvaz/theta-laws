# Lemma 4.13 check: R(tau)=sum chi(r) f_r(3 tau)  vs  R_p = sum chi(r) f_r(tau), tau=tau_R=(-b+i sqrt3)/2
import math
from base import W, primary, primes
from th import theta
import cmath


def setup(p):
    a, b_ = primary(p)
    c, d = -a, -b_
    s, t = c * c - d * d, 2 * c * d - d * d
    w2 = (-s * pow(t, -1, p * p)) % (p * p)
    w1 = (-c * pow(d, -1, p)) % p
    b0 = (2 * w2 + 1) % (p * p)
    b = next(x for x in range(b0, b0 + 6 * p * p + 1, p * p) if x % 2 == 1 and x % 3 == 0)
    return a, b_, w1, b


def chi_table(p, w1):
    """(k/pibar_1)_3 = W^{-j}, k^{(p-1)/3} = w1^j"""
    tab = {}
    for k in range(1, p):
        j = [1, w1, w1 * w1 % p].index(pow(k, (p - 1) // 3, p))
        tab[k] = W ** (-j)
    return tab


def Rsum(p, tab, u, v, E):
    th0 = theta(p, 0, u, v, E)
    tot = 0
    for k in range(1, p):
        r = next(x for x in range(k, 6 * p, p) if x % 6 == 1)
        tot += tab[k] * theta(p, r, u, v, E) / th0
    return tot


if __name__ == "__main__":
    for p in primes(400):
        a, b_, w1, b = setup(p)
        tab = chi_table(p, w1)
        Rp = Rsum(p, tab, -b, 1, 1)  # f_r(tau)
        Rs = Rsum(p, tab, -3 * b, 3, 1)  # f_r(3 tau): z = (-3b + 3 i sqrt3)/2
        q = Rs / Rp if abs(Rp) > 1e-9 else None
        print(
            p,
            a,
            "|Rp|",
            round(abs(Rp), 4),
            "ratio",
            None if q is None else (round(abs(q), 5), round(cmath.phase(q) / (2 * math.pi / 3), 4)),
        )
