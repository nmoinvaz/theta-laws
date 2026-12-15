"""Quadratic twists over K = Q(√−3) of y² = x³ + 1 by S-units and products of split primes.

O = Z[ω], ω = (1 + √−3)/2. The Hecke character of y² = x³ + 1 is ψ((β)) = χ₀(β) β with χ₀ a character of order 6 of
(O/12)*, fitted to a_p. A split p has 𝔭 = (p, ω − r) = (λ), λ = A + Bω primary: χ₀(λ) = 1, so a_p = Tr λ. For a
quadratic character ε of (O/24)* with ε(−1) = (−1/𝔫), φ((β)) = χ₀(β) ε(β) (β/𝔫) β is a Hecke character of conductor
𝔣 𝔫, and V = (N𝔣 N𝔫)^(1/4) |L(φ, 1)| / (π |η(ω)|²), by the approximate functional equation with the root number from
two cuts.
"""

import cmath
import itertools
import math

import numpy as np

from common import isprime
from twist import leg, legtab

MOD = 24
SQ3 = math.sqrt(3)
UNITS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]                 # ω^k, k = 0..5


def mul(x, y, m=MOD):
    return (x[0] * y[0] - x[1] * y[1]) % m, (x[0] * y[1] + x[1] * y[0] + x[1] * y[1]) % m


def crt(x8, x3):
    """the residue mod 24 that is x8 mod 8 and x3 mod 3"""
    return (9 * x8 + 16 * x3) % 24


class Eisen:
    def __init__(self):
        import cypari2
        self.pari = pari = cypari2.Pari()
        E = pari.ellinit(pari("[0, 0, 0, 0, 1]"))
        z = (1 + 1j * SQ3) / 2
        q = cmath.exp(2j * math.pi * z)
        e = cmath.exp(2j * math.pi * z / 24)
        for n in range(1, 60):
            e *= 1 - q ** n
        self.eta2 = abs(e) ** 2
        self.units = [(a, b) for a in range(MOD) for b in range(MOD) if math.gcd(a * a + a * b + b * b, 6) == 1]
        t = {}
        for p in range(7, 20000, 6):
            if not isprime(p):
                continue
            A, B = (int(x) for x in pari(f"qfbsolve(Qfb(1, 1, 1), {p})"))
            ap = int(pari.ellap(E, p))
            for k, u in enumerate(UNITS):
                x = (A * u[0] - B * u[1], A * u[1] + B * u[0] + B * u[1])
                if 2 * x[0] + x[1] == ap:                                     # Tr(x) = a_p
                    v = cmath.exp(2j * math.pi * k / 6)
                    key = (A % MOD, B % MOD)
                    assert key not in t or abs(t[key] - v) < 1e-9
                    t[key] = v
                    break
        todo = list(t)
        while todo:
            x = todo.pop()
            for y in list(t):
                z = mul(x, y)
                if z not in t:
                    t[z] = t[x] * t[y]
                    todo.append(z)
                else:
                    assert abs(t[z] - t[x] * t[y]) < 1e-9
        assert len(t) == len(self.units)
        self.chi0 = t
        self.eps = self.quadratic()

    def quadratic(self):
        G = self.units
        sq = {mul(g, g) for g in G}

        def close(S):
            S, todo = set(S), list(S)
            while todo:
                x = todo.pop()
                for s in sq:
                    y = mul(x, s)
                    if y not in S:
                        S.add(y)
                        todo.append(y)
            return S
        gens, span = [], close({(1, 0)})
        for g in G:
            if g not in span:
                gens.append(g)
                span = close(span | {mul(g, x) for x in span})
        out = []
        for vals in itertools.product((1, -1), repeat=len(gens)):
            t, todo = {(1, 0): 1}, [(1, 0)]
            while todo:
                x = todo.pop()
                for g, v in list(zip(gens, vals)) + [(s, 1) for s in sq]:
                    y = mul(x, g)
                    if y not in t:
                        t[y] = t[x] * v
                        todo.append(y)
            assert all(t[mul(x, y)] == t[x] * t[y] for x in G for y in G)
            out.append(t)
        return out

    def conductor(self, t):
        """(N of the conductor at 2, at √−3) of a character t of (O/24)*"""
        def trivial(cond):
            return all(abs(v - 1) < 1e-9 for x, v in t.items() if cond(x))
        three = [lambda x: True, lambda x: (x[0] + 2 * x[1] - 1) % 3 == 0,             # ω ≡ 2 mod √−3
                 lambda x: (x[0] - 1) % 3 == 0 and x[1] % 3 == 0]
        n2 = next(4 ** a for a in range(4) if trivial(
            lambda x, a=a: three[2](x) and (x[0] - 1) % 2 ** a == 0 and x[1] % 2 ** a == 0))
        n3 = next(3 ** c for c in range(3) if trivial(
            lambda x, c=c: (x[0] - 1) % 8 == 0 and x[1] % 8 == 0 and three[c](x)))
        return n2, n3

    def table(self, t):
        """χ₀ε on O/24, extended to β prime to its conductor by the primitive character"""
        n2, n3 = self.conductor(t)
        T = np.zeros((MOD, MOD), dtype=complex)
        for a in range(MOD):
            for b in range(MOD):
                n = a * a + a * b + b * b
                odd, prime3 = n % 2 == 1, n % 3 != 0
                if odd and prime3:
                    T[a, b] = t[a, b]
                elif odd and n3 == 1:
                    T[a, b] = t[crt(a, 1), crt(b, 0)]
                elif prime3 and n2 == 1:
                    T[a, b] = t[crt(1, a), crt(0, b)]
        return T, n2 * n3

    def family(self, u, P):
        """{ε(−1): (T, N𝔣)} for the two ε with ε(λ) = (u/𝔭) at primary λ"""
        out = {}
        for e in self.eps:
            if all(e[A % MOD, B % MOD] == leg(u[0] + u[1] * r, p) for p, (r, A, B) in P.items() if p < 3000):
                t = {x: self.chi0[x] * e[x] for x in self.units}
                out[e[MOD - 1, 0]] = self.table(t)
        assert len(out) == 2, u
        return out

    def primes(self, top):
        out = {}
        for p in range(7, top, 6):
            if not isprime(p):
                continue
            r = min(int(self.pari.lift(x)) for x in self.pari.polrootsmod(self.pari("x^2 - x + 1"), p))
            A, B = (int(x) for x in self.pari(f"qfbsolve(Qfb(1, 1, 1), {p})"))
            if (A + B * r) % p:
                A, B = A + B, -B
            for u in UNITS:
                x = (A * u[0] - B * u[1], A * u[1] + B * u[0] + B * u[1])
                if abs(self.chi0[x[0] % MOD, x[1] % MOD] - 1) < 1e-9:
                    A, B = x
                    break
            out[p] = (r, A, B)
        return out


def values(E, ps, rs, fams, phase=False):
    """V for each family (T, N𝔣) at 𝔫 = Π (p_i, ω − r_i)"""
    Nn = math.prod(ps)
    conds = [c * Nn for T, c in fams]
    Ms = [int(12 * math.sqrt(3 * N)) + 10 for N in conds]
    M = max(Ms)
    As, Bs = [], []
    for b in range(0, int(math.sqrt(4 * M / 3)) + 2):
        disc = 4 * M - 3 * b * b
        if disc < 0:
            break
        a = np.arange(math.floor((-b - math.sqrt(disc)) / 2), math.ceil((-b + math.sqrt(disc)) / 2) + 1)
        As.append(a)
        Bs.append(np.full(len(a), b))
    a, b = np.concatenate(As), np.concatenate(Bs)
    n = a * a + a * b + b * b
    z = (a + b / 2) + 1j * (b * SQ3 / 2)
    ang = np.angle(z)
    keep = (n > 0) & (n <= M) & (ang >= -1e-12) & (ang < math.pi / 3 - 1e-12)  # one β per orbit of the units
    a, b, n, z = a[keep], b[keep], n[keep], z[keep]
    chi = np.ones(len(a))
    for p, r in zip(ps, rs):
        chi = chi * legtab(p)[(a + b * r) % p]
    out = []
    for (T, c), N, Mf in zip(fams, conds, Ms):
        w = chi * T[a % MOD, b % MOD] * z
        sel = n <= Mf
        an = np.bincount(n[sel], weights=w[sel].real, minlength=Mf + 1) + \
            1j * np.bincount(n[sel], weights=w[sel].imag, minlength=Mf + 1)
        an = an[1:]
        k = np.arange(1, len(an) + 1)
        sq = math.sqrt(3 * N)

        def half(x):
            return (np.sum(an / k * np.exp(-2 * np.pi * k * x / sq)),
                    np.sum(np.conj(an) / k * np.exp(-2 * np.pi * k / (x * sq))))
        a1, b1 = half(1.0)
        a2, b2 = half(1.25)
        w_ = (a1 - a2) / (b2 - b1)
        x = N ** 0.25 * (a1 + w_ * b1) / (math.pi * E.eta2)
        out.append((x, w_) if phase else abs(x))
    return out
