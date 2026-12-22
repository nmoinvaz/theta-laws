"""Shared setup for the phase proofs over Q(i): the point, the primes over n, the Fricke form, characters, thetas.

n is odd and squarefree with every prime ≡ 1 mod 4, b is even with b² ≡ −1 mod n², π_p = x + yi is primary with
π_p | b − i, and β = b or b + n². z_β = (β + i)/(2n²) is τ_n or τ_n + ½.
"""

import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from common import isprime, legendre  # noqa: E402, F401
from square import TH3, TH4, ggcd, primary  # noqa: E402, F401


def crt(rs, ms):
    x, mod = 0, 1
    for r, m in zip(rs, ms):
        t = ((r - x) * pow(mod, -1, m)) % m
        x, mod = x + mod * t, mod * m
    return x % mod


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gconj(a):
    return (a[0], -a[1])


def point(ps):
    """n, the even b with b² ≡ −1 mod n² from the least roots mod p², and the primary π_p | b − i"""
    n = math.prod(ps)
    rs = []
    for p in ps:
        r = next(r for r in range(p) if (r * r + 1) % p == 0)
        rs.append((r - (r * r + 1) * pow(2 * r, -1, p * p)) % (p * p))
    b = crt(rs, [p * p for p in ps])
    b = b if b % 2 == 0 else b + n * n
    return n, b, [primary(ggcd((b, -1), (p, 0))) for p in ps]


def form(n, beta):
    """(e, f) with n²e² + 4βef + 4mf² = 1, m = (β² + 1)/n²: g = n²e + 2βf has g² + 4f² = n²"""
    m = (beta * beta + 1) // (n * n)
    for f in range(1, n):
        g2 = n * n - 4 * f * f
        if g2 < 0:
            break
        g = math.isqrt(g2)
        if g * g != g2:
            continue
        for sg in (1, -1):
            if (sg * g - 2 * beta * f) % (n * n) == 0:
                e = (sg * g - 2 * beta * f) // (n * n)
                if n * n * e * e + 4 * beta * e * f + 4 * m * f * f == 1:
                    return e, f
    raise ValueError((n, beta))


def generator(p):
    fs = [q for q in range(2, p) if (p - 1) % q == 0 and isprime(q)]
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fs))


def index_table(p, g=None):
    """ind[x] with g^ind[x] ≡ x mod p, −1 at x = 0"""
    g = g or generator(p)
    ind = np.full(p, -1, dtype=np.int64)
    x = 1
    for j in range(p - 1):
        ind[x] = j
        x = x * g % p
    return ind


def quartic_index(p, r):
    """j(x) with x^((p−1)/4) ≡ r^j mod p, so that (x/π)₄ = i^j when r ≡ i mod π; −1 at x = 0"""
    pw = {pow(r, j, p): j for j in range(4)}
    return np.array([pw[pow(x, (p - 1) // 4, p)] if x else -1 for x in range(p)], dtype=np.int64)


def char_values(n, ps, parts):
    """φ(x) for x mod n, φ = ∏ φ_p with φ_p(x) = e(a_p·idx_p(x)/L_p); parts = [(idx_p, a_p, L_p)]"""
    x = np.arange(n)
    v = np.ones(n, dtype=complex)
    for p, (idx, a, L) in zip(ps, parts):
        j = idx[x % p]
        v = v * np.where(j >= 0, np.exp(2j * np.pi * ((a * j) % L) / L), 0)
    return v


def theta(n, beta, chi, K=None):
    """ϑ_φ(z_β) = Σ_(k ∈ Z) φ(k) e(k² z_β), z_β = (β + i)/(2n²); chi = φ mod n"""
    K = K or 7 * n
    k = np.arange(1, K + 1, dtype=np.int64)
    m2 = 2 * n * n
    ph = (k * k % m2) * (beta % m2) % m2
    t = np.exp(2j * np.pi * ph / m2) * np.exp(-np.pi * k.astype(float) ** 2 / (n * n))
    return chi[0] + np.sum((chi[k % n] + chi[(-k) % n]) * t)


def theta_at(chi, n, tau):
    """Σ_k φ(k) e(k²τ) at any τ in the upper half plane"""
    K = int(math.sqrt(46 / (2 * math.pi * tau.imag))) + 3
    k = np.arange(-K, K + 1)
    return np.sum(chi[k % n] * np.exp(2j * np.pi * (k * k) * tau))


def gauss(n, chi):
    return complex(np.sum(chi * np.exp(2j * np.pi * np.arange(n) / n)))


def close(a, b, tol=1e-8):
    return abs(a - b) <= tol * max(1.0, abs(b))

