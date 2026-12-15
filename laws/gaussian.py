"""Quadratic twists over K = Q(i) of y² = x³ − x by S-units and products of split primes.

O = Z[i]. ψ((β)) = χ₀(β) β, with χ₀(β) = ζ⁻¹ for β ≡ ζ mod (2 + 2i), ζ a unit, is the Hecke character of
y² = x³ − x, of conductor (1 + i)³. A split p has 𝔭 = (p, i − r) = (λ), λ = A + Bi primary: λ ≡ 1 mod (2 + 2i). For a
quadratic character ε of (O/8)* with ε(i) = (i/𝔫), φ((β)) = χ₀(β) ε(β) (β/𝔫) β is a Hecke character, of conductor
(1 + i)^c 𝔫, and V = (2^c N𝔫)^(1/4) |L(φ, 1)| / (π |η(i)|²), by the approximate functional equation with the root
number from two cuts.
"""

import cmath
import itertools
import math

import numpy as np

from common import isprime
from twist import legtab

UNITS = [(1, 0), (0, 1), (-1, 0), (0, -1)]


def mul(x, y, m=8):
    return (x[0] * y[0] - x[1] * y[1]) % m, (x[0] * y[1] + x[1] * y[0]) % m


class Gauss:
    def __init__(self):
        q = cmath.exp(-2 * math.pi)
        e = cmath.exp(-2 * math.pi / 24)
        for n in range(1, 60):
            e *= 1 - q ** n
        self.eta2 = abs(e) ** 2
        self.units = [(a, b) for a in range(8) for b in range(8) if (a + b) % 2]
        self.chi0 = {}
        for a, b in self.units:
            for k, (u, v) in enumerate(UNITS):
                x, y = a - u, b - v
                if (2 * x + 2 * y) % 8 == 0 and (2 * y - 2 * x) % 8 == 0:         # (2 + 2i) | β − ζ
                    self.chi0[a, b] = [1, -1j, -1, 1j][k]
                    break
        assert len(self.chi0) == len(self.units)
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
        """the least c with t trivial on β ≡ 1 mod (1 + i)^c"""
        for c in range(7):
            z = [(complex(a - 1, b) / (1 + 1j) ** c, v) for (a, b), v in t.items()]
            if all(v == 1 for w, v in z if abs(w.real - round(w.real)) < 1e-9 and abs(w.imag - round(w.imag)) < 1e-9):
                return c
        return 6

    def family(self, u, P):
        """(table of χ₀ ε on (O/8)*, c) for the two ε with ε(λ) = (u/𝔭) at primary λ, by ε(i) = ±1"""
        out = {}
        for e in self.eps:
            if all(e[A % 8, B % 8] == leg(u[0] + u[1] * r, p) for p, (r, A, B) in P.items() if p < 3000):
                t = {x: self.chi0[x] * e[x] for x in self.units}
                out[e[0, 1]] = (t, self.conductor(t))
        assert len(out) == 2, u
        return out

    def primes(self, top):
        import cypari2
        pari = cypari2.Pari()
        out = {}
        for p in range(5, top, 4):
            if not isprime(p):
                continue
            r = min(int(pari.lift(x)) for x in pari.polrootsmod(pari("x^2 + 1"), p))
            A, B = (int(x) for x in pari(f"qfbsolve(Qfb(1, 0, 1), {p})"))
            if (A + B * r) % p:
                B = -B
            for u in UNITS:
                x = (A * u[0] - B * u[1], A * u[1] + B * u[0])
                if self.chi0[x[0] % 8, x[1] % 8] == 1:
                    A, B = x
                    break
            out[p] = (r, A, B)
        return out


def leg(x, p):
    x %= p
    return 0 if x == 0 else (1 if pow(x, (p - 1) // 2, p) == 1 else -1)


def values(G, ps, rs, fams, phase=False):
    """V for each family (table, c) at 𝔫 = Π (p_i, i − r_i)"""
    Nn = math.prod(ps)
    conds = [2 ** c * Nn for t, c in fams]
    Ms = [int(12 * math.sqrt(4 * N)) + 10 for N in conds]
    M = max(Ms)
    R = int(math.sqrt(M)) + 1
    a, b = np.meshgrid(np.arange(1, R + 1), np.arange(0, R + 1), indexing="ij")
    a, b = a.ravel(), b.ravel()                                              # one β per orbit of the units
    n = a * a + b * b
    keep = n <= M
    a, b, n = a[keep], b[keep], n[keep]
    chi = np.ones(len(a))
    for p, r in zip(ps, rs):
        chi = chi * legtab(p)[(a + b * r) % p]
    beta = a + 1j * b
    out = []
    for (t, c), N, Mf in zip(fams, conds, Ms):
        T = np.zeros((8, 8), dtype=complex)
        for (x, y), v in t.items():
            T[x, y] = v
        w = chi * T[a % 8, b % 8] * beta
        sel = n <= Mf
        an = np.bincount(n[sel], weights=w[sel].real, minlength=Mf + 1) + \
            1j * np.bincount(n[sel], weights=w[sel].imag, minlength=Mf + 1)
        an = an[1:]
        k = np.arange(1, len(an) + 1)
        sq = math.sqrt(4 * N)

        def half(x):
            return (np.sum(an / k * np.exp(-2 * np.pi * k * x / sq)),
                    np.sum(np.conj(an) / k * np.exp(-2 * np.pi * k / (x * sq))))
        a1, b1 = half(1.0)
        a2, b2 = half(1.25)
        w_ = (a1 - a2) / (b2 - b1)
        x = N ** 0.25 * (a1 + w_ * b1) / (math.pi * G.eta2)
        out.append((x, w_) if phase else abs(x))
    return out
