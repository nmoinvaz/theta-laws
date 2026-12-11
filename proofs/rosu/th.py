"""Theta values at z = (u + i*sqrt3*v)/(2E) with exact phases.  README/Rosu conventions:
theta_r(z) = sum_n (-1)^n exp(pi i (n + r/p - mu)^2 z), mu = mu6/6."""

import math

S3 = math.sqrt(3)


def theta(p, r, u, v, E, mu6=1, N=None):
    """sum_n (-1)^n e^{pi i (n+r/p-mu6/6)^2 z}, z=(u+i*S3*v)/(2E); m=6pn+6r-mu6*p, x=m/(6p)"""
    if N is None:
        N = int(math.sqrt(45 * 72 * E / (math.pi * S3 * v)) / 6) + 3
    n0 = -(r // p)
    M = 144 * E * p * p
    tot = 0j
    for n in range(n0 - N, n0 + N + 1):
        m = 6 * p * n + 6 * r - mu6 * p
        ph = (u * m * m) % M
        d = math.pi * S3 * v * m * m / (72 * E * p * p)
        if d > 700:
            continue
        a = math.pi * ph / (72 * E * p * p)
        tot += (-1) ** n * complex(math.cos(a), math.sin(a)) * math.exp(-d)
    return tot
