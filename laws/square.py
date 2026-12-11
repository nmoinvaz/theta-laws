"""The square lattice Z + Zi: Gaussian primes, quartic symbols, the lemniscatic sine, Tunnell's counts, theta sums."""

import math

import mpmath as mp
import numpy as np

from common import isprime, legendre, jacobi, squarefree

VARPI = 2.6220575542921198104648395898911194136827549514316       # ϖ = Γ(1/4)²/(2√(2π))
Q = math.exp(-math.pi)
NS = np.arange(-8, 9)
TH3 = float(mp.jtheta(3, 0, mp.exp(-mp.pi)))                       # θ₃(i) = Σ e^(−πk²)
TH4 = float(mp.jtheta(4, 0, mp.exp(-mp.pi)))                       # θ₄(i) = Σ (−1)^k e^(−πk²)


def sl(w):
    """sl(ϖw) for an array of complex w, as θ₁/θ₃ with nome e^(−π) after moving w into the unit square"""
    x, y = np.round(w.real), np.round(w.imag)
    v = np.pi * (w - x - 1j * y)[:, None]
    t1 = np.sum((-1.0) ** NS * Q ** ((NS + 0.5) ** 2) * np.sin((2 * NS + 1) * v), axis=1)
    t3 = np.sum(Q ** (NS * NS.astype(float)) * np.exp(2j * NS * v), axis=1)
    return (1 - 2 * ((x + y) % 2)) * t1 / t3


def ggcd(a, b):
    """gcd of Gaussian integers given as pairs"""
    while b != (0, 0):
        n = b[0] ** 2 + b[1] ** 2
        q = (round((a[0] * b[0] + a[1] * b[1]) / n), round((a[1] * b[0] - a[0] * b[1]) / n))
        a, b = b, (a[0] - (q[0] * b[0] - q[1] * b[1]), a[1] - (q[0] * b[1] + q[1] * b[0]))
    return a


def primary(z):
    """the associate x + iy ≡ 1 mod 2 + 2i: x odd, y even, x + y ≡ 1 mod 4"""
    x, y = z
    for _ in range(4):
        if x % 2 == 1 and y % 2 == 0 and (x + y) % 4 == 1:
            return x, y
        x, y = -y, x
    raise ValueError(z)


def represent(n, a, c):
    """#{(x, y, z): a x² + y² + c z² = n}"""
    total = 0
    for x in range(-math.isqrt(n // a), math.isqrt(n // a) + 1):
        for z in range(-math.isqrt(n // c), math.isqrt(n // c) + 1):
            r = n - a * x * x - c * z * z
            if r >= 0 and math.isqrt(r) ** 2 == r:
                total += 1 if r == 0 else 2
    return total


def tunnell(n):
    """A − 2B and C − 2D: A, B, C, D count n = 2x² + y² + 8z², 2x² + y² + 32z², 4x² + y² + 8z², 4x² + y² + 32z²"""
    return represent(n, 2, 8) - 2 * represent(n, 2, 32), represent(n, 4, 8) - 2 * represent(n, 4, 32)


def cases(nmax, primes):
    """(n, b, π_n): n odd, squarefree, all primes ≡ 1 mod 4, prime or not as asked; b even with b² ≡ −1 mod n²;
    π_n the primary divisor of b − i of norm n. One b per prime, every b at composite n."""
    for n in range(5, nmax, 4):
        if isprime(n) != primes or not squarefree(n):
            continue
        if not all(q % 4 == 1 for q in range(3, n + 1) if n % q == 0 and isprime(q)):
            continue
        for b in (b for b in range(0, 2 * n * n, 2) if (b * b + 1) % (n * n) == 0):
            yield n, b, primary(ggcd((b, -1), (n, 0)))
            if primes:
                break


def theta(n, re2):
    """Σ_k (k/n) e^(2πik²τ) at τ = (re2 + i)/(2n²); re2 = b gives θ(τ_n), re2 = b + n² gives θ(τ_n + ½)"""
    m2 = 2 * n * n
    k = np.arange(1, 8 * n + 1, dtype=np.int64)
    ch = np.array([jacobi(j, n) for j in range(n)])
    ph = (k * k % m2) * (re2 % m2) % m2
    return 2 * np.sum(ch[k % n] * np.exp(2j * np.pi * ph / m2) * np.exp(-np.pi * k.astype(float) ** 2 / (n * n)))


def theta0(n, b):
    """Σ_k e^(πik²(b + i)/n²), the plain theta at τ_n"""
    k = np.arange(1, 8 * n + 1, dtype=np.int64)
    m2 = 2 * n * n
    ph = (k * k % m2) * (b % m2) % m2
    return 1 + 2 * np.sum(np.exp(2j * np.pi * ph / m2) * np.exp(-np.pi * k.astype(float) ** 2 / (n * n)))


def parts(n, pi_):
    """for each prime q | n: q, the primary π_q | π_n, i mod π_q, and β_q = i^k ≡ ((q − 1)/2)! mod π_q as k"""
    out = []
    for q in (q for q in range(5, n + 1, 4) if n % q == 0 and isprime(q)):
        g = primary(ggcd(pi_, (q, 0)))
        iq = (-g[0] * pow(g[1], -1, q)) % q
        out.append((q, g, iq, 1 if math.factorial((q - 1) // 2) % q == iq else 3))
    return out


def quartic(z, pi_, n):
    """(z/π_n)₄ as k with the symbol i^k, for z an integer polynomial in i given as a function of i"""
    k = 0
    for q, _, iq, _ in parts(n, pi_):
        e = pow(z(iq) % q, (q - 1) // 4, q)
        k += {1: 0, iq: 1, q - 1: 2, q - iq: 3}[e]
    return k % 4


def gauss4(n, pi_):
    """G₄(π_n) = Σ_{r mod n} (r/π_n)₄ e^(2πir/n)"""
    r = np.arange(n)
    ex = np.zeros(n, dtype=int)
    for q, _, iq, _ in parts(n, pi_):
        pw = {pow(iq, k, q): k for k in range(4)}
        ex += np.array([pw.get(pow(int(v) % q, (q - 1) // 4, q), 0) for v in r])
    ch = np.where(np.gcd(r, n) == 1, 1j ** (ex % 4), 0)
    return complex(np.sum(ch * np.exp(2j * np.pi * r / n)))


def beta(n, pi_, legendre_factor=True):
    """β_n = ∏ β_q · ∏_{q < q'} (q/q') over the primes of n, as k with β_n = i^k"""
    ps = parts(n, pi_)
    k = sum(x[3] for x in ps)
    if legendre_factor:
        k += sum(2 * (legendre(x[0], y[0]) == -1) for j, x in enumerate(ps) for y in ps[j + 1:])
    return k % 4


def product(n, pi_):
    """P_n = ∏_{a=1}^{(n−1)/2} sl(aϖ/π_n)"""
    return complex(np.prod(sl(np.arange(1, (n - 1) // 2 + 1) / complex(*pi_))))


def unit(v):
    """k with v = i^k, or None if v is not a unit"""
    k = round(math.atan2(v.imag, v.real) / (math.pi / 2)) % 4
    return k if abs(v - 1j ** k) < 1e-8 else None
