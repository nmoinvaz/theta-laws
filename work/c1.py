"""Rosu's sum as a cubic twist of eta: Σ_k (k/π̄₁)₃ θ_r(k)(τ) = c_p (6/π̄₁)₃⁻¹ η_χ(τ/(3p²))."""
import cmath
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "laws"))
from common import isprime  # noqa: E402
from cubic import theta_r  # noqa: E402
from hexagon import W, primary  # noqa: E402


def setup(p):
    a, b_ = primary(p)
    c, d = -a, -b_
    s, t = c * c - d * d, 2 * c * d - d * d
    w2 = (-s * pow(t, -1, p * p)) % (p * p)
    w1 = (-c * pow(d, -1, p)) % p
    b0 = (2 * w2 + 1) % (p * p)
    b = next(x for x in range(b0, b0 + 6 * p * p + 1, p * p) if x % 2 == 1 and x % 3 == 0)
    return b, w1


def chi_bar(m, p, w1):
    """(m/π̄₁)₃ as a power of W"""
    j = [1, w1, w1 * w1 % p].index(pow(m % p, (p - 1) // 3, p))
    return W ** (-j)


def eta_chi(z, p, w1, terms=400):
    tot = 0
    for n in range(-terms, terms + 1):
        m = 6 * n - 1
        if m % p == 0:
            continue
        tot += chi_bar(m, p, w1) * (-1) ** n * cmath.exp(2j * math.pi * m * m * z / 24)
    return tot


for p in [p for p in range(19, 200, 18) if isprime(p)]:
    b, w1 = setup(p)
    tau = (-b + 1j * math.sqrt(3)) / 2
    lhs = 0
    for k in range(1, p):
        r = next(x for x in range(k, 6 * p, p) if x % 6 == 1)
        lhs += chi_bar(k, p, w1) * theta_r(p, r, b)
    cp = -((-1) ** ((p - 1) // 6))
    rhs = cp * eta_chi(tau / (3 * p * p), p, w1, terms=60 * p) / chi_bar(6, p, w1)
    print(p, abs(lhs), abs(lhs - rhs) / abs(lhs), "control (no c_p):", abs(lhs + rhs) / abs(lhs))
