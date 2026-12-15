"""Quartic twists over K = Q(i): E_D: y² = x³ + Dx with D = i^m (1 + i)^n Π π_j^(e_j), π_j distinct primary primes.

O = Z[i]; π is primary when π ≡ 1 mod (2 + 2i). A split p has two primary primes π, π̄ of norm p, and an inert
q ≡ 3 mod 4 has −q. At primary π ∤ 2D the character of E_D is ψ_D((π)) = conj((−D/π)₄) π (Ireland and Rosen 18.4),
checked against point counts. By quartic reciprocity and its supplements, at odd β with primary associate β₀,

    ψ_D((β)) = i^(x(β)) Π (β/π_j)₄^(−e_j) β

with x(β) mod 4 a function of β mod 32, m, n and Σ e_j (Nπ_j − 1)/4 mod 4. Its conductor at 1 + i is (1 + i)^c. Where
c = 0 the same formula holds at even β. L(ψ_D, 1) comes from the approximate functional equation, with the root
number W from two cuts, and

    V_D = N(D)^(1/8) L(ψ_D, 1) / Ω,    Ω = 2.6220575… the real period of y² = x³ − x.

The (1 + i)-Selmer group: [1 + i] is the isogeny with kernel (0, 0) followed by E_(−4D) ≅ E_D, so Sel_(1+i)(E_D/K) is
the group of d ∈ ⟨i, 1 + i, π_j⟩ mod squares with N² = d M⁴ + (D/d) e⁴ solvable everywhere locally. At π_j the local
image is spanned by D where e_j is odd or D/π_j² is not a square mod π_j, and by π_j √(−D/π_j²) where e_j = 2 and it
is; then c_(π_j) = 4, else 2. At 1 + i the image is found by a search for points for each class of D mod fourth
powers, and checked to be a group of order 4.
"""

import cmath
import itertools
import math

import numpy as np

from common import isprime

OMEGA = 2.6220575542921198
UNITS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def gmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def gpow(x, e):
    r = (1, 0)
    for _ in range(e):
        r = gmul(r, x)
    return r


def gdiv(x, y):
    n = y[0] * y[0] + y[1] * y[1]
    z = gmul(x, (y[0], -y[1]))
    assert z[0] % n == 0 and z[1] % n == 0, (x, y)
    return (z[0] // n, z[1] // n)


def is_primary(a, b):
    return a % 2 == 1 and b % 2 == 0 and (a + b) % 4 == 1


def primary(a, b):
    for z in UNITS:
        x = gmul((a, b), z)
        if is_primary(*x):
            return x
    raise ValueError((a, b))


def prim_root(p):
    fs = [f for f in range(2, p) if (p - 1) % f == 0 and isprime(f)]
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // f, p) != 1 for f in fs))


class Split:
    """the primary prime of norm p ≡ 1 mod 4, or its conjugate"""

    def __init__(self, p, conj=False):
        self.p, self.N = p, p
        A = next(a for a in range(1, math.isqrt(p) + 1) if math.isqrt(p - a * a) ** 2 == p - a * a)
        B = math.isqrt(p - A * A)
        if A % 2 == 0:
            A, B = B, A
        A, B = primary(A, B)
        if conj:
            B = -B
        self.pi = (A, B)
        self.r = next(r for r in range(p) if (r * r + 1) % p == 0 and (A + B * r) % p == 0)   # i ≡ r mod π
        g = prim_root(p)
        lg = np.zeros(p, dtype=np.int64)
        x = 1
        for k in range(p - 1):
            lg[x] = k
            x = x * g % p
        s = next(s for s in range(4) if pow(g, (p - 1) // 4, p) == pow(self.r, s, p))
        self.e4 = (lg * s) % 4                                               # (x/π)₄ = i^e4[x mod π]
        self.zero = np.zeros(p, dtype=bool)
        self.zero[0] = True

    def red(self, a, b):
        return (a + b * self.r) % self.p

    def sym(self, a, b):
        x = self.red(a, b)
        return self.e4[x], self.zero[x]

    def sym1(self, z):
        x = self.red(*z)
        assert x
        return int(self.e4[x])

    def val(self, z):
        v = 0
        while self.red(*z) == 0:
            z = gdiv(z, self.pi)
            v += 1
        return v, z


class Inert:
    """the primary prime −q of norm q², q ≡ 3 mod 4"""

    def __init__(self, q):
        self.p, self.N, self.pi = q, q * q, (-q, 0)
        n = q * q - 1
        fac = [f for f in range(2, n + 1) if n % f == 0 and isprime(f)]

        def fmul(x, y):
            return ((x[0] * y[0] - x[1] * y[1]) % q, (x[0] * y[1] + x[1] * y[0]) % q)

        def fpow(x, e):
            r, b = (1, 0), x
            while e:
                if e & 1:
                    r = fmul(r, b)
                b = fmul(b, b)
                e >>= 1
            return r
        g = next((a, b) for a in range(q) for b in range(1, q) if all(fpow((a, b), n // f) != (1, 0) for f in fac))
        lg = np.zeros((q, q), dtype=np.int64)
        x = (1, 0)
        for k in range(n):
            lg[x] = k
            x = fmul(x, g)
        s = {(1, 0): 0, (0, 1): 1, (q - 1, 0): 2, (0, q - 1): 3}[fpow(g, n // 4)]
        self.e4 = (lg * s) % 4
        self.zero = np.zeros((q, q), dtype=bool)
        self.zero[0, 0] = True

    def sym(self, a, b):
        return self.e4[a % self.p, b % self.p], self.zero[a % self.p, b % self.p]

    def sym1(self, z):
        assert (z[0] % self.p, z[1] % self.p) != (0, 0)
        return int(self.e4[z[0] % self.p, z[1] % self.p])

    def val(self, z):
        v = 0
        while z[0] % self.p == 0 and z[1] % self.p == 0:
            z = (-(z[0] // self.p), -(z[1] // self.p))                          # divide by −q
            v += 1
        return v, z


def Dval(primes, es, m, n):
    D = gmul(gpow((0, 1), m), gpow((1, 1), n))
    for P, e in zip(primes, es):
        D = gmul(D, gpow(P.pi, e))
    return D


UEXP = np.zeros((8, 8), dtype=np.int64) - 1                               # β ≡ i^k mod (2 + 2i)
for _a in range(8):
    for _b in range(8):
        if (_a + _b) % 2:
            UEXP[_a, _b] = next(k for k, z in enumerate(UNITS)
                                if ((_a - z[0]) + (_b - z[1])) % 4 == 0 and ((_b - z[1]) - (_a - z[0])) % 4 == 0)


def chi2(a, b, m, n, Ns, es):
    """x(β) mod 4 at odd β, and whether β is odd"""
    k = UEXP[a % 8, b % 8]
    odd = k >= 0
    a0 = np.where(k == 0, a, np.where(k == 1, b, np.where(k == 2, -a, -b)))   # β₀ = i^(−k) β
    b0 = np.where(k == 0, b, np.where(k == 1, -a, np.where(k == 2, -b, a)))
    N = a * a + b * b
    h = ((N - 1) // 4) % 4                                                   # (i/β₀)₄ = i^h
    t = 2 * h + m * h + n * (((a0 - b0 - b0 * b0 - 1) // 4) % 4)            # (−1/β₀)₄ (i/β₀)₄^m ((1 + i)/β₀)₄^n
    x = -k - t
    for Nj, e in zip(Ns, es):
        sign = 2 * (((N - 1) // 4) % 2) * (((Nj - 1) // 4) % 2)              # quartic reciprocity
        x = x - e * (sign - k * ((Nj - 1) // 4))
    return x % 4, odd


COND = {}


def conductor(m, n, Ns, es):
    """the exponent c of the conductor of ψ_D at 1 + i"""
    key = (m, n, sum(e * ((Nj - 1) // 4) for Nj, e in zip(Ns, es)) % 4)
    if key in COND:
        return COND[key]
    a, b = np.meshgrid(np.arange(32), np.arange(32), indexing="ij")
    a, b = a.ravel(), b.ravel()
    x, odd = chi2(a, b, m, n, Ns, es)
    tab = {(int(aa), int(bb)): int(xx) for aa, bb, xx, o in zip(a, b, x, odd) if o}
    for c in range(11):
        ok = True
        for (aa, bb), xx in tab.items():
            z, v = (aa - 1, bb), 0
            while v < c and z != (0, 0) and (z[0] - z[1]) % 2 == 0:
                z, v = ((z[0] + z[1]) // 2, (z[1] - z[0]) // 2), v + 1
            if (z == (0, 0) or v >= c) and xx:
                ok = False
                break
        if ok:
            COND[key] = c
            return c
    raise ValueError(key)


class Grid:
    """β = a + bi with a ≥ 1, b ≥ 0, one per orbit of the units, Nβ ≤ M, with (β/π_j)₄ at each prime"""

    def __init__(self, primes, M):
        R = int(math.sqrt(M)) + 1
        a, b = np.meshgrid(np.arange(1, R + 1), np.arange(0, R + 1), indexing="ij")
        a, b = a.ravel(), b.ravel()
        n = a * a + b * b
        keep = n <= M
        self.a, self.b, self.n, self.M = a[keep], b[keep], n[keep], M
        self.s, self.z = [], []
        for P in primes:
            s, z = P.sym(self.a, self.b)
            self.s.append(s)
            self.z.append(z)


def value(G, primes, es, m, n):
    """(V_D, W, error of the functional equation, c)"""
    Ns = [P.N for P in primes]
    c = conductor(m, n, Ns, es)
    Nf = 2 ** c * math.prod(P.N for P in primes)
    A = 4 * Nf
    Mx = int(12 * math.sqrt(A)) + 10
    assert Mx <= G.M
    sel = G.n <= Mx
    a, b, nn = G.a[sel], G.b[sel], G.n[sel]
    x, odd = chi2(a, b, m, n, Ns, es)
    ok = odd.copy() if c else np.ones(len(a), dtype=bool)
    t = np.where(odd, x, 0)
    for s, z, e in zip(G.s, G.z, es):
        ok &= ~z[sel]
        t = t - e * s[sel]
    w = np.where(ok, (1j ** (t % 4)) * (a + 1j * b), 0)
    an = np.bincount(nn, weights=w.real, minlength=Mx + 1) + 1j * np.bincount(nn, weights=w.imag, minlength=Mx + 1)
    an = an[1:Mx + 1]
    k = np.arange(1, len(an) + 1)
    sq = math.sqrt(A)

    def half(y):
        return (np.sum(an / k * np.exp(-2 * np.pi * k * y / sq)),
                np.sum(np.conj(an) / k * np.exp(-2 * np.pi * k / (y * sq))))
    a1, b1 = half(1.0)
    a2, b2 = half(1.25)
    a3, b3 = half(0.85)
    W = (a1 - a2) / (b2 - b1)
    W3 = (a1 - a3) / (b3 - b1)
    L = a1 + W * b1
    ND = 2 ** n * math.prod(P.N ** e for P, e in zip(primes, es))
    return ND ** 0.125 * L / OMEGA, W, abs(W - W3) + abs(abs(W) - 1), c


def grid_for(primes):
    return Grid(primes, int(12 * math.sqrt(4 * 2 ** 7 * math.prod(P.N for P in primes))) + 10)


ELLS = {}


def traces(primes, es, m, n, top=200):
    """2 Re ψ_D(𝔩) against ℓ + 1 − #E_D(O/𝔩) at the split ℓ < top; the number that disagree"""
    D = Dval(primes, es, m, n)
    Ns = [P.N for P in primes]
    bad = count = 0
    for ell in range(5, top, 4):
        if not isprime(ell) or any(P.p == ell for P in primes):
            continue
        for cj in (False, True):
            if (ell, cj) not in ELLS:
                ELLS[ell, cj] = Split(ell, cj)
            Lp = ELLS[ell, cj]
            A, B = Lp.pi
            d = Lp.red(*D)
            xs = np.arange(ell)
            v = (xs ** 3 + d * xs) % ell
            sq = np.zeros(ell, dtype=np.int64) - 1
            sq[(xs * xs) % ell] = 1
            sq[0] = 0
            ap = -int(sq[v].sum())
            x, odd = chi2(np.array([A]), np.array([B]), m, n, Ns, es)
            t = int(x[0]) - sum(e * P.sym1((A, B)) for P, e in zip(primes, es))
            phi = (1j ** (t % 4)) * (A + 1j * B)
            bad += abs(2 * phi.real - ap) > 1e-9
            count += 1
    return bad, count


def unit_classes():
    """coordinates of (Z[i]/8)* in O*/O*² of Q₂(i): a unit is a square iff it is one mod (1 + i)⁵"""
    us = [(a, b) for a in range(8) for b in range(8) if (a + b) % 2]
    red = {(x % 8, y % 8) for x, y in (gmul(u, u) for u in us)}
    red |= {(x % 8, y % 8) for x, y in (gmul(h, (5, 4)) for h in red)}
    basis, span = [], {(1, 0)}
    for u in us:
        if u not in {(x % 8, y % 8) for x, y in (gmul(s, h) for s in span for h in red)}:
            basis.append(u)
            span |= {(x % 8, y % 8) for x, y in (gmul(s, u) for s in span)}
    coord = {}
    for e in itertools.product((0, 1), repeat=3):
        g = (1, 0)
        for bit, b in zip(e, basis):
            g = gmul(g, b) if bit else g
        for h in red:
            x = gmul(g, h)
            coord[x[0] % 8, x[1] % 8] = e[0] << 1 | e[1] << 2 | e[2] << 3
    assert len(basis) == 3 and len(coord) == 32
    return coord


COORD = unit_classes()


def split2(z):
    """(v, w) with z = (1 + i)^v w, w odd"""
    a, b = z
    v = 0
    while (a - b) % 2 == 0:
        a, b, v = (a + b) // 2, (b - a) // 2, v + 1
    return v, (a, b)


def cls2(z):
    """the class of z in K₂*/K₂*² as 4 bits: the valuation at 1 + i mod 2, then the unit"""
    v, (a, b) = split2(z)
    return v % 2 | COORD[a % 8, b % 8]


def key2(D):
    v, w = split2(D)
    return v % 4, w[0] % 32, w[1] % 32                                       # units ≡ 1 mod (1 + i)⁹ are 4th powers


IMG = {}
KEYS2 = [(v, a, b) for v in range(4) for a in range(32) for b in range(32) if (a + b) % 2]


def image2(D):
    """the image of E_D(K₂) in K₂*/K₂*², from points x = r/(1 + i)^t or r (1 + i)^s; a group of order 4"""
    key = key2(D)
    if key not in IMG:
        IMG[key] = search2(D, key)
    return IMG[key]


def image2_key(key):
    """(key, image) for D = (1 + i)^v (a + bi)"""
    v, a, b = key
    return key, search2(gmul(gpow((1, 1), v), (a, b)), key)


CTAB = np.zeros((8, 8), dtype=np.int64)
for (_a, _b), _c in COORD.items():
    CTAB[_a, _b] = _c


def cls2v(a, b):
    """cls2 on arrays of nonzero Gaussian integers"""
    v = np.zeros(len(a), dtype=np.int64)
    a, b = a.copy(), b.copy()
    for _ in range(80):
        ev = (a - b) % 2 == 0
        if not ev.any():
            break
        a, b = np.where(ev, (a + b) // 2, a), np.where(ev, (b - a) // 2, b)
        v += ev
    return (v % 2) | CTAB[a % 8, b % 8]


def search2(D, key):
    pw = [(1, 0)]
    for _ in range(45):
        pw.append(gmul(pw[-1], (1, 1)))
    S = {0, cls2(D)}

    def close(S):
        T = {0}
        for x in S:
            T |= {x ^ y for y in T}
        return T

    def batch(ra, rb, t):
        """classes of x = r/(1 + i)^t (t ≥ 0) or r (1 + i)^(−t) where x³ + Dx is a nonzero square"""
        r3a = ra * ra * ra - 3 * ra * rb * rb
        r3b = 3 * ra * ra * rb - rb * rb * rb
        if t >= 0:
            ca, cb = gmul(D, pw[2 * t])
            fa, fb = r3a + ca * ra - cb * rb, r3b + ca * rb + cb * ra
            shift = t & 1
        else:
            s_ = -t
            pa, pb = pw[3 * s_]
            ca, cb = gmul(D, pw[s_])
            fa = r3a * pa - r3b * pb + ca * ra - cb * rb
            fb = r3a * pb + r3b * pa + ca * rb + cb * ra
            shift = 0
        nz = (fa != 0) | (fb != 0)
        ra, rb, fa, fb = ra[nz], rb[nz], fa[nz], fb[nz]
        good = (cls2v(fa, fb) ^ shift) == 0
        return set(((cls2v(ra[good], rb[good])) ^ (t & 1 if t >= 0 else (-t) & 1)).tolist())
    g = np.arange(-8, 9)
    ga, gb = np.meshgrid(g, g, indexing="ij")
    ga, gb = ga.ravel(), gb.ravel()
    keep = (ga != 0) | (gb != 0)
    ga, gb = ga[keep], gb[keep]
    for t in range(-2, 8):
        S = close(S | batch(ga, gb, t))
    rng = np.random.default_rng(key[0] * 10000 + key[1] * 100 + key[2])
    for _ in range(40):
        if len(S) == 4:
            break
        ra = rng.integers(-4096, 4097, 20000)
        rb = rng.integers(-4096, 4097, 20000)
        keep = (ra != 0) | (rb != 0)
        for t in range(-3, 14):
            S = close(S | batch(ra[keep], rb[keep], t))
    assert len(S) == 4, (D, S)
    return frozenset(S)


def ann(W):
    return [f for f in range(1, 16) if all(bin(f & x).count("1") % 2 == 0 for x in W)]


def rank2(rows):
    lead = {}
    for r in rows:
        x = sum(b << j for j, b in enumerate(r))
        while x:
            h = x.bit_length() - 1
            if h not in lead:
                lead[h] = x
                break
            x ^= lead[h]
    return len(lead)


def selmer(primes, es, D, skip2=False):
    """(dim Sel_(1+i)(E_D/K), the exponents log₂ c at the π_j)"""
    gens = [(0, 1), (1, 1)] + [P.pi for P in primes]
    rows, tam = [], []
    for P, e in zip(primes, es):
        def cl(z):
            v, u = P.val(z)
            return v % 2, P.sym1(u) % 2
        cols = [cl(g) for g in gens]
        vD, uD = P.val(D)
        if e % 2:
            img, t = (1, P.sym1(uD) % 2), 1
        elif P.sym1(uD) % 2:
            img, t = (0, 1), 1
        else:
            img, t = (1, (P.sym1(gmul((-1, 0), uD)) // 2) % 2), 2                # π √(−D/π²)
        tam.append(t)
        rows.append([(c[0] * img[1] + c[1] * img[0]) % 2 for c in cols])
    if not skip2:
        W = image2(D)
        cols = [cls2(g) for g in gens]
        rows += [[bin(f & x).count("1") % 2 for x in cols] for f in ann(W)]
    return len(gens) - rank2(rows), tam


LOC2 = {}
PARI = None


def local2(D):
    """(log₂ c, k) at 1 + i by Tate's algorithm, k the valuation of the change to a minimal model"""
    key = key2(D)
    if key not in LOC2:
        LOC2[key] = local2_key(key)[1]
    return LOC2[key]


def local2_key(key):
    global PARI
    v, a, b = key
    D = gmul(gpow((1, 1), v), (a, b))
    if PARI is None:
        import cypari2
        pari = cypari2.Pari()
        K = pari("nfinit(y^2 + 1)")
        PARI = (pari, K, pari.idealprimedec(K, 2)[0])
    pari, K, pr = PARI
    E = pari.ellinit([0, 0, 0, pari(f"{D[0]} + ({D[1]})*y"), 0], K)
    f, kod, urst, c = pari.elllocalred(E, pr)
    return key, (int(c).bit_length() - 1, int(pari.nfeltval(K, urst[0], pr)))


def is_square(w):
    z = cmath.sqrt(complex(*w))
    a, b = round(z.real), round(z.imag)
    return (a * a - b * b, 2 * a * b) == tuple(w)
