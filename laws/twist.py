"""Quadratic twists of CM characters over K = Q(√−d), d ≡ 3 mod 4, by products of split primes and by S-units.

O = Z[ω], ω = (1 + √−d)/2. A split p has 𝔭 = (p, ω − r) = (λ), λ = A + Bω with (λ/√−d) = 1. For a quadratic character
χ₂ of (O/8)* and e = 0, 1, χ = χ₂ (·/√−d)^e is taken primitive, of conductor 𝔣, and with 𝔫 = 𝔭₁⋯𝔭_k,
φ_j((β)) = χ(β) (β/𝔫) β^(2j+1) is a Hecke character where χ(−1) = (−1)^(k₃+1), k₃ the number of p_i ≡ 3 mod 4. Then

    X_j = j! N^((2j+1)/4) |L(φ_j, j + 1)| / (π^(j+1) |η(ω)|^(4j+2)),    N = N𝔣 N𝔫,

by the approximate functional equation with the root number from two cuts. For an S-unit u, ε_u is the even χ₂ with
ε_u(λ) = (u/𝔭) at every split 𝔭 = (λ); it is fitted at the split p < 3000.
"""

import cmath
import itertools
import math

import numpy as np

from common import isprime


def leg(x, p):
    x %= p
    return 0 if x == 0 else (1 if pow(x, (p - 1) // 2, p) == 1 else -1)


def v2(n):
    return 99 if n == 0 else (n & -n).bit_length() - 1


def rank2(M):
    rows = [sum(v << j for j, v in enumerate(r)) for r in M]
    rk = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((i for i in range(rk, len(rows)) if rows[i] >> c & 1), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i] >> c & 1:
                rows[i] ^= rows[rk]
        rk += 1
    return rk


def bit(b, name):
    """a named bit of a prime, its complement ~name, or zero"""
    if name.startswith("~"):
        return 1 - bit(b, name[1:])
    return 0 if name == "zero" else b[name]


def redei(bits, c, t, s, borders=(), cross=0):
    """the Rédei matrix R over F₂ of a law.

    R_ij = c_ij ⊕ m_i t_j off the diagonal on the primes, that is [(μ_j/𝔭_i) = −1] with μ_j = (−1)^(t_j) λ_j; a border
    (col, row) adds a row and column with R_(i, k+b) = col_i, R_(k+b, i) = row_i, and R_(k+b, k+b') = cross. Every
    diagonal entry is the sum of the rest of its row, plus s_i on the primes.
    """
    k, q = len(bits), len(borders)
    n = k + q
    R = [[0] * n for _ in range(n)]
    for i in range(k):
        for j in range(k):
            if i != j:
                R[i][j] = c[i][j] ^ (bits[i]["m"] & bit(bits[j], t))
        for b, (col, row) in enumerate(borders):
            R[i][k + b] = bit(bits[i], col)
            R[k + b][i] = bit(bits[i], row)
    for b in range(q):
        for b2 in range(q):
            if b != b2:
                R[k + b][k + b2] = cross
    for x in range(n):
        R[x][x] = (sum(R[x][y] for y in range(n) if y != x) + (bit(bits[x], s) if x < k else 0)) % 2
    return R


def eta2(d):
    z = (1 + 1j * math.sqrt(d)) / 2
    q = cmath.exp(2j * math.pi * z)
    e = cmath.exp(2j * math.pi * z / 24)
    for n in range(1, 60):
        e *= 1 - q ** n
    return abs(e) ** 2


class Field:
    def __init__(self, d):
        self.d, self.c = d, (d + 1) // 4
        self.split2 = d % 8 == 7
        self.eta2 = eta2(d)
        self.units = [(a, b) for a in range(8) for b in range(8) if self.norm(a, b) % 2]
        self.chars = self.quadratic_chars()
        self.legd = np.array([0] + [leg(t, d) for t in range(1, d)], dtype=float)
        if self.split2:
            r = [x for x in range(8) if (x * x - x + self.c) % 8 == 0]
            self.rho = (next(x for x in r if x % 2 == 0), next(x for x in r if x % 2 == 1))   # ω in K_z, K_z̄

    def norm(self, a, b):
        return a * a + a * b + self.c * b * b

    def mul(self, x, y):
        a, b = x
        e, f = y
        return (a * e - self.c * b * f) % 8, (a * f + b * e + b * f) % 8

    def quadratic_chars(self):
        G = self.units
        sq = {self.mul(g, g) for g in G}

        def close(S):
            S, todo = set(S), list(S)
            while todo:
                x = todo.pop()
                for s in sq:
                    y = self.mul(x, s)
                    if y not in S:
                        S.add(y)
                        todo.append(y)
            return S
        gens, span = [], close({(1, 0)})
        for g in G:
            if g not in span:
                gens.append(g)
                span = close(span | {self.mul(g, x) for x in span})
        chars = []
        for vals in itertools.product((1, -1), repeat=len(gens)):
            t, todo = {(1, 0): 1}, [(1, 0)]
            while todo:
                x = todo.pop()
                for g, v in list(zip(gens, vals)) + [(s, 1) for s in sq]:
                    y = self.mul(x, g)
                    if y not in t:
                        t[y] = t[x] * v
                        todo.append(y)
            assert len(t) == len(G) and all(t[self.mul(x, y)] == t[x] * t[y] for x in G for y in G)
            chars.append(t)
        return chars

    def table(self, t):
        """T[a mod 8, b mod 8] of the primitive character of t, and log₂ of the norm of its conductor at 2"""
        T = np.zeros((8, 8))
        if self.split2:
            comp = []
            for r, ro in (self.rho, self.rho[::-1]):
                loc = {(a + b * r) % 8: v for (a, b), v in t.items() if (a + b * ro) % 8 == 1}
                ex = 0 if all(v == 1 for v in loc.values()) else (
                    2 if all(loc[x] == loc[y] for x in loc for y in loc if (x - y) % 4 == 0) else 3)
                comp.append((r, loc, ex))
            for a in range(8):
                for b in range(8):
                    v = 1
                    for r, loc, ex in comp:
                        x = (a + b * r) % 8
                        if ex:
                            v *= loc[x] if x % 2 else 0
                    T[a, b] = v
            return T, comp[0][2] + comp[1][2]
        if all(v == 1 for v in t.values()):
            return np.ones((8, 8)), 0
        ex = next((k for k in (1, 2) if all(v == 1 for (a, b), v in t.items() if a % 2 ** k == 1 and b % 2 ** k == 0)),
                  3)
        for (a, b), v in t.items():
            T[a, b] = v
        return T, 2 * ex

    def primes(self, top):
        import cypari2
        pari = cypari2.Pari()
        out = {}
        for p in range(3, top):
            if p == self.d or not isprime(p) or leg(-self.d, p) != 1:
                continue
            r = min(int(pari.lift(x)) for x in pari.polrootsmod(pari(f"x^2 - x + {self.c}"), p))
            A, B = (int(x) for x in pari(f"qfbsolve(Qfb(1, 1, {self.c}), {p})"))
            if (A + B * r) % p:
                A, B = A + B, -B
            s = leg(A + B * (self.d + 1) // 2, self.d)                       # ω ≡ 1/2 mod √−d
            out[p] = (r, s * A, s * B)
        return out

    def unit_char(self, u, P):
        """the index of ε_u: χ₂(λ) = (u/𝔭) for normalized λ; u = (a, b) means a + bω"""
        hits = [i for i, t in enumerate(self.chars)
                if all(t[A % 8, B % 8] == leg(u[0] + u[1] * r, p) for p, (r, A, B) in P.items() if p < 3000)]
        assert len(hits) == 1, (u, hits)
        return hits[0]

    def family(self, u, P, k3odd):
        """(T, ex₂, e) of ε_u where k₃ is odd and of (·/√−d) ε_u where k₃ is even"""
        t = self.chars[self.unit_char(u, P)]
        even = t[(7, 0)] == 1                                                # χ₂(−1); (−1/√−d) = −1
        e = (0 if even else 1) if k3odd else (1 if even else 0)
        T, ex = self.table(t)
        return T, ex, e


TABS = {}


def legtab(p):
    if p not in TABS:
        t = np.zeros(p)
        x = np.arange(1, p)
        t[(x * x) % p] = 1
        TABS[p] = np.where(t == 1, 1.0, -1.0) * (np.arange(p) != 0)
    return TABS[p]


def values(F, ps, rs, fams, j=0, phase=False):
    """X_j for each family (T, ex₂, e) at 𝔫 = Π (p_i, ω − r_i); with phase, (X_j as a complex number, the root
    number)"""
    d, c = F.d, F.c
    sd = math.sqrt(d)
    Nn = math.prod(ps)
    conds = [2 ** ex * d ** e * Nn for T, ex, e in fams]
    Ms = [int((12 + 3 * j) * math.sqrt(d * N)) + 10 for N in conds]
    M = max(Ms)
    As, Bs = [], []
    for b in range(0, int(math.sqrt(4 * M / d)) + 2):
        disc = 4 * M - d * b * b
        if disc < 0:
            break
        a = np.arange(math.floor((-b - math.sqrt(disc)) / 2), math.ceil((-b + math.sqrt(disc)) / 2) + 1)
        if b == 0:
            a = a[a > 0]                                                     # one β per ±β
        As.append(a)
        Bs.append(np.full(len(a), b))
    a, b = np.concatenate(As), np.concatenate(Bs)
    n = a * a + a * b + c * b * b
    keep = (n > 0) & (n <= M)
    a, b, n = a[keep], b[keep], n[keep]
    chi = np.ones(len(a))
    for p, r in zip(ps, rs):
        chi = chi * legtab(p)[(a + b * r) % p]
    pw = ((a + b / 2) + 1j * (b * sd / 2)) ** (2 * j + 1)
    ld = F.legd[(a + b * (d + 1) // 2) % d]
    out = []
    for (T, ex, e), N, Mf in zip(fams, conds, Ms):
        w = chi * T[a % 8, b % 8] * (ld if e else 1)
        sel = n <= Mf
        an = np.bincount(n[sel], weights=(w * pw.real)[sel], minlength=Mf + 1) + \
            1j * np.bincount(n[sel], weights=(w * pw.imag)[sel], minlength=Mf + 1)
        an = an[1:]
        k = np.arange(1, len(an) + 1)
        sq = math.sqrt(d * N)
        kk = k.astype(float) ** (j + 1)

        def cut(y):
            t, s = np.ones_like(y), np.ones_like(y)
            for m in range(1, j + 1):
                t = t * y / m
                s = s + t
            return np.exp(-y) * s                                            # Γ(j + 1, y)/j!

        def half(x):
            return (np.sum(an / kk * cut(2 * np.pi * k * x / sq)),
                    np.sum(np.conj(an) / kk * cut(2 * np.pi * k / (x * sq))))
        a1, b1 = half(1.0)
        a2, b2 = half(1.25)
        w_ = (a1 - a2) / (b2 - b1)
        x = math.factorial(j) * N ** ((2 * j + 1) / 4) * (a1 + w_ * b1) / (math.pi ** (j + 1) * F.eta2 ** (2 * j + 1))
        out.append((x, w_) if phase else abs(x))
    return out


def products(P, k, top, conj):
    """(ps, rs, gens) over products of k primes below top; conj(r, A, B, p) gives the conjugate prime. The first prime
    is kept and the others run over both conjugates."""
    keys = sorted(P)

    def rec(start, left, prod):
        for i in range(start, len(keys)):
            q = keys[i]
            if prod * q ** left >= top:
                return
            if left == 1:
                yield (q,)
            else:
                for rest in rec(i + 1, left - 1, prod * q):
                    yield (q,) + rest
    for ps in rec(0, k, 1):
        for flips in itertools.product((0, 1), repeat=k - 1):
            rs, gens = [], []
            for p, f in zip(ps, (0,) + flips):
                r, A, B = P[p] if not f else conj(p, *P[p])
                rs.append(r)
                gens.append((A, B))
            yield ps, tuple(rs), tuple(gens)
