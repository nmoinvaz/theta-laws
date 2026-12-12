"""The hexagonal lattice Z + Zω: Eisenstein primes, the function f = −2℘/℘′, theta sums at √−3, multipliers."""

import cmath
import math

import mpmath as mp
import numpy as np

from common import jacobi, prod

W = cmath.exp(2j * math.pi / 3)
S3 = math.sqrt(3)
QN = cmath.exp(2j * math.pi * W)
NS = np.arange(-14, 15)
C0 = 1 / 12 - 2 * sum(QN ** n / (1 - QN ** n) ** 2 for n in range(1, 15))
KAP = (-1j * 3 ** 4.5 * math.gamma(1 / 3) ** 18 / (2 ** 12 * math.pi ** 6)) ** (1 / 6)  # κ'⁶ = −i·3^(9/2)Γ(⅓)¹⁸/(2¹²π⁶)
NEAR = np.array([0, 1, -1, W, -W, 1 + W, -1 - W, 1 - W, -1 + W])
T3 = float(mp.jtheta(3, 0, mp.exp(-mp.pi * mp.sqrt(3))))         # θ₃(√−3)
T4 = float(mp.jtheta(4, 0, mp.exp(-mp.pi * mp.sqrt(3))))         # θ₄(√−3)


def reduce(z):
    """z moved to the hexagon of points nearest 0 in Z + Zω"""
    z = np.asarray(z, dtype=complex)
    z = z - np.rint(z.imag / W.imag) * W
    z = z - np.rint(z.real)
    cand = z[..., None] - NEAR
    return np.take_along_axis(cand, np.argmin(np.abs(cand), axis=-1)[..., None], axis=-1)[..., 0]


def f(z):
    """−2℘/℘′ for Z + Zω, from the q-series with q = e^(2πiω)"""
    u = np.exp(2j * np.pi * reduce(z))[..., None]
    qu = QN ** NS * u
    P = (2j * np.pi) ** 2 * (C0 + np.sum(qu / (1 - qu) ** 2, axis=-1))
    D = (2j * np.pi) ** 3 * np.sum(qu * (1 + qu) / (1 - qu) ** 3, axis=-1)
    return -2 * P / D


def primary(p):
    """(a, b) with a + bω of norm p, a ≡ 2 and b ≡ 0 mod 3"""
    for b in range(-2 * math.isqrt(p) - 3, 2 * math.isqrt(p) + 4):
        d = 4 * p - 3 * b * b
        if b % 3 == 0 and d >= 0 and math.isqrt(d) ** 2 == d:
            for a in ((b + math.isqrt(d)) // 2, (b - math.isqrt(d)) // 2):
                if a * a - a * b + b * b == p and a % 3 == 2:
                    return a, b


def coords(z):
    """(x, y) with z = x + yω"""
    return round(z.real + z.imag / S3), round(2 * z.imag / S3)


def mul(u, v):
    """(a + bω)(c + dω) as integer pairs"""
    return u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1]


def sign4(z):
    """the sign ε = ±1 with ε·z ≡ ω^k or ω^k (1 + 2ω) mod 4 for some k, for z = (a, b) = a + bω prime to 2"""
    for _ in range(3):
        if (z[0] % 4, z[1] % 4) in ((1, 0), (1, 2)):
            return 1
        if (z[0] % 4, z[1] % 4) in ((3, 0), (3, 2)):
            return -1
        z = mul(z, (0, 1))
    raise ValueError("not prime to 2")


def divides(q, z):
    """whether q | z in Z[ω], exactly"""
    n = q[0] * q[0] - q[0] * q[1] + q[1] * q[1]
    w = mul(z, (q[0] - q[1], -q[1]))
    return w[0] % n == 0 and w[1] % n == 0


def prime_over(p, b):
    """the prime q ≡ 1 mod 3 of norm p with q² | (b − √−3)/2"""
    a, b_ = primary(p)
    v, vbar = (-a, -b_), (-a + b_, b_)
    q = v if divides(mul(v, v), ((b - 1) // 2, -1)) else vbar
    assert divides(mul(q, q), ((b - 1) // 2, -1))
    return q[0] + q[1] * W


def star(q):
    """the associate of q that is ≡ 1 mod 2√−3: x + yω with x odd, y even, x + y ≡ 1 mod 3"""
    for u in (1, -1, W, -W, W * W, -W * W):
        x, y = coords(u * q)
        if x % 2 and y % 2 == 0 and (x + y) % 3 == 1:
            return u * q
    raise ValueError(q)


def shimura(c, d):
    """Shimura's (c/d) for odd d: the Jacobi symbol (c/|d|), negated when c < 0 and d < 0"""
    r = jacobi(c, abs(d)) if c else (1 if abs(d) == 1 else 0)
    return -r if c < 0 and d < 0 else r


def multiplier(qs):
    """(c/d)·ε_d⁻¹·√(cτ₀ + d) for the γ ∈ Γ0(4) with cτ₀ + d = q*², τ₀ = (1 + √−3)/2: c = t(2s − t), d = s(s − 2t)"""
    s, t = coords(qs)
    c, d = t * (2 * s - t), s * (s - 2 * t)
    assert c % 4 == 0 and d % 4 == 1
    return shimura(c, d) * cmath.sqrt(c * (1 + 1j * S3) / 2 + d)


def multiplier_half(qs):
    """(c/d)·√(cz₁ + d) for the γ' ∈ Γ0(4) with cz₁ + d = q*², z₁ = √−3/2: c = 4at₁, d = a² − 3t₁², q* = a + t₁√−3"""
    s, t = coords(qs)
    a, t1 = s - t // 2, t // 2
    c, d = 4 * a * t1, a * a - 3 * t1 * t1
    assert d % 4 == 1
    return shimura(c, d) * cmath.sqrt(c * 1j * S3 / 2 + d)


def theta(n, b, chi=True, half=False):
    """Σ_k χ(k)·e^(2πik²τ) at τ = (b + √−3)/(2n²), χ = (·/n) or 1, times (−1)^k for τ + ½"""
    m = 2 * n * n
    k = np.arange(1, 7 * n + 1, dtype=np.int64)
    ch = np.array([jacobi(j, n) for j in range(n)])[k % n] if chi else np.ones(len(k))
    x = k * k % m
    b1, b0 = divmod(b % m, 1 << 20)                                     # split so k²·b mod m fits in int64
    ph = ((x * b1 % m) * (1 << 20) + x * b0) % m
    t = ch * (-1.0) ** (k * half) * np.exp(1j * np.pi * ph / (n * n)) * np.exp(-np.pi * S3 * k.astype(float) ** 2
                                                                             / (n * n))
    return complex(2 * np.sum(t) + (0 if chi else 1))


def half_product(n, qn):
    """Q_n = ∏_{k=1}^{(n−1)/2} κ'·f(k/q_n)"""
    return prod(KAP * f(np.arange(1, (n - 1) // 2 + 1) / qn))


def omega_mod(q, p):
    """ω mod q, for q = x + yω of norm p"""
    x, y = coords(q)
    return (-x * pow(y, -1, p)) % p
