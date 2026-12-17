"""Exact weight bookkeeping over O_K, K = Q(√−7), Q(i), Q(√−3), for proofs/rvz-twists.md.

A sum over the nonzero α ∈ O_K of W(α) g(α) is compared with another, W' in place of W, where g is either

    count:  g(α) = q^N(α), so the sums are theta series, or
    value:  g(α) = ε_K(α) f(α), f(α) = ᾱ^(2p+1) / |α|^(2p+2), so the sums are central values (by Hecke's trick),

with ε_K the quadratic character mod √−D (1 at D = 4). Both W are 2-adic: they depend on α mod 2^A O_K and on
its valuations at 2. Write α = π^e β with β prime to 2: π^e = λ^i λ̄^j over Q(√−7) (λ = (1 + √−7)/2), (1 + i)^e
over Q(i), and 2^e over Q(√−3).

Count: the norm-preserving bijections α → uα (units), α → ᾱ, and over Q(√−7) λ^i λ̄^j β → λ^j λ̄^i β, map each
class (e, β mod 2^A) to a class. Averaging W over the group they generate does not change the sum. So two sums
agree when the averaged weights agree on every class. This is a sufficient condition.

Value: g(π^e β) = z_e g(β) with z_e = ε_K(π^e) f(π^e), so the sum is Σ_r C(r) P(r) with P(r) the sum of g(β)
over β ≡ r mod 2^A, β prime to 2D. P(ur) = ε_K(u) f(u) P(r) and, at real s, P(r̄) is the conjugate of P(r). Both
sums are real there, so each equals Σ_r C̃(r) P(r) with C̃ the average of C over these symmetries. Over Q(√−7)
z_e = 2^(−n) f(λ)^(e⁺) f(λ̄)^(e⁻) at e = i − j, n = min(i, j), and the classes are compared at each e; over
Q(i) and Q(√−3) the z_e are fixed numbers in K at each p mod 12, and C is summed over e. If C̃ = κ C̃' at every
odd r, the two sums agree up to κ at real s > 1/2, so by analytic continuation at s = 0.

Values in K are pairs of Fractions (x, y) = x + yω, ω = (1 + √−D)/2, or i at D = 4.
"""
from fractions import Fraction as Fr


class Field:
    def __init__(self, D):
        self.D = D
        self.dl = 0 if D == 4 else 1                                    # ω + ω̄
        self.c0 = (D + self.dl) // 4                                    # ω ω̄
        self.w = {3: 6, 4: 4, 7: 2}[D]
        self.units = {7: [(1, 0), (-1, 0)], 4: [(1, 0), (0, 1), (-1, 0), (0, -1)],
                      3: [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]}[D]
        self.sqrt = (-self.dl, 2)                                       # √−D = 2ω − δ

    def mul(self, u, v):
        yy = u[1] * v[1]
        return (u[0] * v[0] - self.c0 * yy, u[0] * v[1] + u[1] * v[0] + self.dl * yy)

    def add(self, u, v):
        return (u[0] + v[0], u[1] + v[1])

    def scale(self, c, u):
        return (c * u[0], c * u[1])

    def conj(self, u):
        return (u[0] + self.dl * u[1], -u[1])

    def norm(self, u):
        return u[0] * u[0] + self.dl * u[0] * u[1] + self.c0 * u[1] * u[1]

    def inv(self, u):
        n = Fr(self.norm(u))
        c = self.conj(u)
        return (c[0] / n, c[1] / n)

    def power(self, u, n):
        out = (1, 0)
        for _ in range(n):
            out = self.mul(out, u)
        return out

    def ab(self, u):
        """α = (a + b √−D)/2"""
        return (2 * u[0] + self.dl * u[1], u[1])

    def re(self, u):
        return Fr(2 * u[0] + self.dl * u[1], 2)

    def divides(self, d, u):
        q = self.mul(u, self.conj(d))
        n = self.norm(d)
        return q[0] % n == 0 and q[1] % n == 0

    def odd(self, u):
        return self.norm(u) % 2 == 1

    def reduce(self, u, A):
        m = 2 ** A
        return (u[0] % m, u[1] % m)

    def f(self, u, p):
        """ᾱ^(2p+1) / N(α)^(p+1), exactly, in K"""
        c = self.power(self.conj(u), 2 * p + 1)
        n = Fr(self.norm(u)) ** (p + 1)
        return (c[0] / n, c[1] / n)

    def epsK(self, u):
        """quadratic character mod √−D, from α ≡ a/2 mod √−D"""
        if self.D == 4:
            return 1
        a = self.ab(u)[0] * (self.D + 1) // 2 % self.D
        return legendre(a, self.D)


def legendre(a, q):
    a %= q
    if a == 0:
        return 0
    return 1 if pow(a, (q - 1) // 2, q) == 1 else -1


def kron(D, n):
    """(−D/n) for D = 3, 4, 7"""
    if D == 4:
        return (0, 1, 0, -1)[n % 4]
    return legendre(n, D)


def kadd(u, v):
    return (u[0] + v[0], u[1] + v[1])


def kz(u):
    return u[0] == 0 and u[1] == 0


def ks(c, u):
    return (c * u[0], c * u[1])


class Ledger:
    """the classes (e, r) of O_K∖0 and the averaged weights over them, at precision 2^A"""

    def __init__(self, F, A):
        self.F, self.A = F, A
        m = 2 ** A
        self.res = [(x, y) for x in range(m) for y in range(m) if F.odd((x, y))]
        if F.D == 7:
            self.pi = [(0, 1), (1, -1)]                                 # λ, λ̄
        elif F.D == 4:
            self.pi = [(1, 1)]
        else:
            self.pi = [(2, 0)]

    def elem(self, e, r):
        F = self.F
        g = r
        for pi, k in zip(self.pi, e):
            g = F.reduce(F.mul(F.power(pi, k), g), self.A + 2)
        return g

    def group(self, e, r, swap=True, conj=True):
        """the images of the class (e, r) under the symmetries, as elements mod 2^(A+2)"""
        F = self.F
        es = [e, e[::-1]] if (swap and len(e) == 2) else [e]
        out = []
        for ee in es:
            a = self.elem(ee, r)
            for c in ([a, F.conj(a)] if conj else [a]):
                for u in F.units:
                    out.append(F.reduce(F.mul(u, c), self.A + 2))
        return out

    def stable(self, W, trials=6):
        """W depends on α mod 2^A only"""
        import random
        rng = random.Random(1)
        m = 2 ** self.A
        for _ in range(trials * 40):
            a = (rng.randrange(4 * m), rng.randrange(4 * m))
            b = (a[0] + m * rng.randrange(-3, 4), a[1] + m * rng.randrange(-3, 4))
            if W(a) != W(b):
                return False
        return True


def count_classes(L, e_max):
    """the class exponents for the count mode: for e past e_max, π^e ∈ 2^A O_K or the class repeats"""
    if L.F.D == 7:
        P = 2 ** (L.A - 2)
        top = L.A + P
        return [(i, j) for i in range(top + 1) for j in range(top + 1) if min(i, j) <= L.A]
    return [(e,) for e in range(e_max + 1)]


def solve(rows, ncols):
    """exact least solution of a consistent linear system, or None"""
    M = [list(r) for r in rows]
    piv = []
    rI = 0
    for c in range(ncols):
        p = next((i for i in range(rI, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[rI], M[p] = M[p], M[rI]
        pv = M[rI][c]
        M[rI] = [x / pv for x in M[rI]]
        for i in range(len(M)):
            if i != rI and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [a - fac * b for a, b in zip(M[i], M[rI])]
        piv.append(c)
        rI += 1
    for i in range(rI, len(M)):
        if M[i][ncols] != 0:
            return None
    x = [Fr(0)] * ncols
    for i, c in enumerate(piv):
        x[c] = M[i][ncols]
    if rI < ncols:
        return ("underdetermined", x)
    return x


def decompose(L, Wphi, thetas, e_max):
    """coefficients a_t with Σ_α Wphi(α) q^N(α) = Σ_t a_t Σ_α thetas[t](α) q^N(α), by averaged weights on classes"""
    rows = set()
    for e in count_classes(L, e_max):
        for r in L.res:
            imgs = L.group(e, r)
            n = len(imgs)
            row = tuple(Fr(sum(T(a) for a in imgs), n) for T in thetas) + (Fr(sum(Wphi(a) for a in imgs), n),)
            rows.add(row)
    return solve(sorted(rows), len(thetas)), len(rows)


def zvals(L, p):
    """z_e for e = 0, 1, ... as a callable, the multiplier ε_K(u) f(u) of each unit"""
    F = L.F
    zs = []
    for pi in L.pi:
        zs.append(ks(F.epsK(pi), F.f(pi, p)))
    phi = {u: ks(F.epsK(u), F.f(u, p)) for u in F.units}
    return zs, phi


def value_split(L, W2, Wl2, e_top):
    """Q(√−7): averaged weights W̃_e(r) of the two sides at each e in [−e_top, e_top]; their ratio, or a mismatch"""
    F, A = L.F, L.A
    lam, lamb = L.pi

    def We(W, e, r):
        ep, em = max(e, 0), max(-e, 0)
        tot = Fr(0)
        for n in range(A):
            a = L.elem((n + ep, n + em), r)
            tot += Fr(W(a), 2 ** n)
        inf = W((0, 0))
        tot += Fr(2, 2 ** A) * inf
        return tot

    def sym(W, e, r):
        rbar = F.reduce(F.conj(r), A)
        tot = Fr(0)
        for u in F.units:                                               # ε_K(−1) f(−1) = 1
            tot += We(W, e, F.reduce(F.mul(u, r), A)) + We(W, -e, F.reduce(F.mul(u, rbar), A))
        return tot / (2 * len(F.units))

    ratios = set()
    nz = 0
    for e in range(-e_top, e_top + 1):
        for r in L.res:
            a, b = sym(W2, e, r), sym(Wl2, e, r)
            if b == 0:
                if a != 0:
                    return None, (e, r, a, b)
                continue
            ratios.add(a / b)
            nz += 1
    return ratios, nz


def value_other(L, W2, Wl2, p, e_top):
    """Q(i), Q(√−3): C̃(r) of the two sides at this p, summed over e with the tail; their ratio, or a mismatch"""
    F, A = L.F, L.A
    (z1,), phi = zvals(L, p)
    zpow = [(1, 0)]
    for _ in range(e_top + 1):
        zpow.append(F.mul(zpow[-1], z1))

    def C(W, r):
        tot = (Fr(0), Fr(0))
        for e in range(e_top):
            v = W(L.elem((e,), r))
            if not kz(v):
                tot = kadd(tot, F.mul(zpow[e], v))
        inf = W(L.elem((e_top,), r))
        if not kz(inf):                                                 # Σ_{e ≥ top} z^e = z^top / (1 − z)
            tail = F.mul(zpow[e_top], F.inv(kadd((1, 0), ks(-1, z1))))
            tot = kadd(tot, F.mul(tail, inf))
        return tot

    def sym(W, r):
        c1 = (Fr(0), Fr(0))
        for u in F.units:
            c1 = kadd(c1, F.mul(phi[u], C(W, F.reduce(F.mul(u, r), A))))
        return ks(Fr(1, len(F.units)), c1)

    cache = {}
    for r in L.res:
        cache[r] = (sym(W2, r), sym(Wl2, r))
    ratios = set()
    nz = 0
    for r in L.res:
        rb = F.reduce(F.conj(r), A)
        a = ks(Fr(1, 2), kadd(cache[r][0], F.conj(cache[rb][0])))
        b = ks(Fr(1, 2), kadd(cache[r][1], F.conj(cache[rb][1])))
        if kz(b):
            if not kz(a):
                return None, (r, a, b)
            continue
        q = F.mul(a, F.inv(b))
        ratios.add(q)
        nz += 1
    return ratios, nz
