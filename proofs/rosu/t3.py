import cmath
from base import primary, primes
from t2 import Rsum, chi_table, setup
from hexagon import mul
import math


def to_zw(z):  # complex -> (x,y) with z=x+y w
    y = z.imag / (math.sqrt(3) / 2)
    x = z.real + y / 2
    return round(x), round(y)


def gen_A(p, b, extra3):
    """A with N(A)=a, A*sqrt(-3)^extra3 * pi^2 = (tau_b): returns a, k_A (x,y) with k_A = 1 mod 3, n, m"""
    return None


def zw_div(num, den):
    """exact division in Z[w]: num/den as (x,y) or None"""
    n = den[0] ** 2 - den[0] * den[1] + den[1] ** 2
    conj = (den[0] - den[1], -den[1])
    q = mul(num, conj)
    if q[0] % n or q[1] % n:
        return None
    return (q[0] // n, q[1] // n)


def pi_sq(p):
    a, b_ = primary(p)
    pi = (-a, -b_)
    return pi, mul(pi, pi)


def kA(p, b, three):
    """tau_b = (-b+sqrt(-3))/2 = x + y w with x=(1-b)/2, y=1.  Divide by pi^2 (and sqrt(-3) if three), normalise to 1
    mod 3."""
    pi, pi2 = pi_sq(p)
    tau = ((1 - b) // 2, 1)
    q = zw_div(tau, pi2)
    assert q is not None
    if three:
        q = zw_div(q, (1, 2))  # sqrt(-3) = 1 + 2 w
        assert q is not None
    units = [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]
    for u in units:
        z = mul(u, q)
        if (z[0] - 1) % 3 == 0 and z[1] % 3 == 0:
            return z
    raise ValueError


def normN(z):
    return z[0] ** 2 - z[0] * z[1] + z[1] ** 2


if __name__ == "__main__":
    for p in primes(400):
        a, b_, w1, b = setup(p)
        tab = chi_table(p, w1)
        Rp = Rsum(p, tab, -b, 1, 1)
        Rs = Rsum(p, tab, -3 * b, 3, 1)
        if abs(Rp) < 1e-9:
            continue
        k = round(cmath.phase(Rs / Rp) / (2 * math.pi / 3)) % 3
        A = (b * b + 3) // (12 * p * p)
        kk = kA(p, b, True)
        assert normN(kk) == A
        # k_A = n*A + m*tau, tau = (1-b)/2 + w
        m = kk[1]
        n = (kk[0] - m * ((1 - b) // 2)) // A
        assert n * A + m * ((1 - b) // 2) == kk[0]
        res = []
        for e in (1, -1):
            res.append(((tab[n % p] ** e) if n % p else None))

        def ck(z):
            return round(cmath.phase(z) / (2 * math.pi / 3)) % 3

        print(
            p,
            "k",
            k,
            "m%3",
            m % 3,
            "n%3",
            n % 3,
            "chi(n_a) exp",
            ck(res[0]),
            "chi(3) exp",
            ck(tab[3 % p]),
            "a%9",
            a % 9,
        )
