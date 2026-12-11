"""Step 6 structure: the theta side of (17) as a theta series with periodic coefficients.
 sum_{n=1 mod 16, n mod 16p} chi(n^2+7) theta_{1/2}((n+sqrt(-7))/(2p)) + sqrt(p) theta_{1/2}(p z7)
   = sum_{k odd >= 1} ctil(k mod p) e^(pi i k^2 z/4),  z = z7/p,  z7 = (1+sqrt(-7))/2,
 ctil(k) = g(k^2) for p not| k, ctil(0) = g(0) + sqrt(p),  g(a) = sum_{j mod p} chi((1+16j)^2+7) e^(2 pi i a j/p).
Test: is g(a) = G * (k/p) i.e. proportional to the quadratic character of k (index m = (p-1)/4 Taylor coefficient)? or
to a quartic
character of a?  Prints g(a)/g(1) for squares a, and the order of the ratio as a root of unity."""

import cmath
import math
from base import isprime, jacobi


def chi_table(p, r):
    """quartic characters chi mod p: chi(k) = i^(ind k) with i -> the primitive 4th root; returns the two (chi, chi^-1)
    as dict via a generator"""
    g = next(
        g
        for g in range(2, p)
        if all(pow(g, (p - 1) // q, p) != 1 for q in range(2, p) if (p - 1) % q == 0 and isprime(q))
    )
    ind = {pow(g, e, p): e for e in range(p - 1)}
    return lambda k, s=1: 0 if k % p == 0 else 1j ** (s * ind[k % p])


for p in [5, 13, 17, 29, 37, 41, 53, 61, 73]:
    chi = chi_table(p, None)
    for s in (1, 3):

        def g(a):
            return sum(chi((1 + 16 * j) ** 2 + 7, s) * cmath.exp(2j * math.pi * a * j / p) for j in range(p))

        sq = sorted({k * k % p for k in range(1, p)})
        rat = [g(a) / g(sq[0]) if abs(g(sq[0])) > 1e-9 else None for a in sq]
        if rat[0] is None:
            print(p, s, "g(1) = 0")
            continue
        # test whether rat[a] is a 4th root of unity times |.|=1 and equals (k/p)-type: a = k^2 -> ratio vs
        # legendre(k)/legendre(1)
        roots = [r_ for r_ in rat if abs(abs(r_) - 1) < 1e-8 and min(abs(r_ - 1j**e) for e in range(4)) < 1e-8]
        quad = all(abs(g(k * k % p) / g(1) - jacobi(k, p)) < 1e-8 for k in range(1, p))
        print(
            f"p={p:3d} (p/7)={jacobi(p, 7):+d} s={s}: |g(1)|^2={abs(g(1)) ** 2:9.3f}  ratios are 4th roots of "
            f"unity: {len(roots)}/{len(sq)};  g(k^2)/g(1) = (k/p) for all k: {quad}"
        )
