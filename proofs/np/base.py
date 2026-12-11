"""Shared helpers for the checks of (16) at np (imports ../../laws)."""

import os
import sys
import itertools

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
import numpy as np
from common import isprime, jacobi, squarefree
from square import ggcd, primary, sl


def pgood(p):
    return isprime(p) and p % 4 == 1


def allowed_n(n):
    """n = 1 or odd squarefree with every prime = 1 mod 4"""
    if n == 1:
        return True
    if n % 2 == 0 or not squarefree(n):
        return False
    return all(q % 4 == 1 for q in range(3, n + 1) if n % q == 0 and isprime(q))


def _sqrts_prime_power(q, e):
    """both x mod q^e with x^2 = -1 (q = 1 mod 4), Newton lift from a root mod q"""
    r = next(x for x in range(2, q) if (x * x + 1) % q == 0)
    mod = q
    for _ in range(e - 1):
        mod *= q
        r = (r - (r * r + 1) * pow(2 * r, -1, mod)) % mod
    return [r % q**e, (-r) % q**e]


def factor(M):
    f, x, q = {}, M, 2
    while x > 1:
        while x % q == 0:
            f[q] = f.get(q, 0) + 1
            x //= q
        q += 1
    return f


def bs(M):
    """all even b mod 2M with b^2 = -1 mod M (M odd, primes = 1 mod 4), by CRT"""
    roots = [(q**e, _sqrts_prime_power(q, e)) for q, e in factor(M).items()]
    out = []
    for combo in itertools.product(*[r for _, r in roots]):
        b, mod = 0, 1
        for (m_, _), c in zip(roots, combo):
            b += mod * ((c - b) * pow(mod, -1, m_) % m_)
            mod *= m_
        b %= M
        out.append(b if b % 2 == 0 else b + M)
    return sorted(out)


def piof(b, n):
    """primary divisor of b - i of norm n (n=1 -> (1,0))"""
    return primary(ggcd((b, -1), (n, 0))) if n > 1 else (1, 0)


def gmul(a, c):
    return (a[0] * c[0] - a[1] * c[1], a[0] * c[1] + a[1] * c[0])


def gconj(a):
    return (a[0], -a[1])


def gred(a, r, mod):
    return (a[0] + r * a[1]) % mod  # alpha(i -> r) mod `mod`


def Pprod(pi_, N):
    """P_N = prod_{a=1}^{(N-1)/2} sl(a varpi / pi_N), numerically (pi_ primary of norm N)"""
    return np.exp(Plog(pi_, N))


def Plog(pi_, N):
    """log of P_N as a complex number (sum of principal logs; exp of it is P_N exactly)"""
    if N == 1:
        return 0j
    z = np.arange(1, (N - 1) // 2 + 1, dtype=float)
    w = z * complex(pi_[0], -pi_[1]) / N  # a / pi = a conj(pi) / N
    return complex(np.sum(np.log(sl(w).astype(complex))))


def legendre_at(alpha, r, p):
    v = gred(alpha, r, p) % p
    return 0 if v == 0 else (1 if pow(v, (p - 1) // 2, p) == 1 else -1)


def sym2(alpha, n, b):
    """(alpha / pi_n)_2 as a Jacobi symbol with i -> b mod n (pi_n | b - i)"""
    return jacobi(gred(alpha, b, n) % n, n)
