"""Sextic twists over K = Q(√−3): E_D: y² = x³ + D with D = ω^k 2^a √−3^b Π π_j^(e_j), π_j distinct primary primes.

O = Z[ω], ω² = ω − 1, √−3 = 2ω − 1. π is primary when π ≡ 2 mod 3. A split p ≡ 1 mod 6 has two primary primes of
norm p, and an inert q ≡ 5 mod 6 has q. At primary π ∤ 6D the character of E_D is ψ_D((π)) = −conj((4D/π)₆) π
(Ireland and Rosen 18.3), checked against point counts. At β prime to 6,

    ψ_D((β)) = X(β) Π (β/π_j)₆^(−e_j) β

with X a character of (O/216)*, found from three prime representatives of each class, which must agree. Where X is
unramified at 2 or at √−3 it is extended to β divisible by 2 or 3. L(ψ_D, 1) comes from the approximate functional
equation, with the root number W from two cuts, and

    V_D = N(D)^(1/12) L(ψ_D, 1) / Ω,    Ω = 4.2065463… the real period of y² = x³ + 1.
"""

import cmath
import math

import numpy as np

from common import isprime

OMEGA = 4.206546315976363
UNITS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]                 # ω^k
SQ3 = math.sqrt(3)
MOD = 216


def mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])


def pw(x, e):
    r = (1, 0)
    for _ in range(e):
        r = mul(r, x)
    return r


def norm(x):
    return x[0] * x[0] + x[0] * x[1] + x[1] * x[1]


def conj(x):
    return (x[0] + x[1], -x[1])


def cx(x):
    return complex(x[0] + x[1] / 2, x[1] * SQ3 / 2)


def div(x, y):
    n = norm(y)
    z = mul(x, conj(y))
    assert z[0] % n == 0 and z[1] % n == 0, (x, y)
    return (z[0] // n, z[1] // n)


def primary(x):
    """the associate ≡ 2 mod 3"""
    for u in UNITS:
        y = mul(x, u)
        if y[0] % 3 == 2 and y[1] % 3 == 0:
            return y
    raise ValueError(x)


def prim_root(p):
    fs = [f for f in range(2, p) if (p - 1) % f == 0 and isprime(f)]
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // f, p) != 1 for f in fs))


def cube_root_of_unity(p):
    """r with r² − r + 1 ≡ 0 mod p, so ω ≡ r at one prime over p"""
    g = 2
    while True:
        w = pow(g, (p - 1) // 6, p)
        if (w * w - w + 1) % p == 0:
            return w
        g += 1


def prime_over(p, r):
    """λ with (λ) = (p, ω − r), by Euclid in Z[ω]"""
    def rem(x, y):
        n = norm(y)
        z = mul(x, conj(y))
        q = (round(z[0] / n), round(z[1] / n))
        best = None
        for da in (-1, 0, 1):
            for db in (-1, 0, 1):
                m = mul((q[0] + da, q[1] + db), y)
                rr = (x[0] - m[0], x[1] - m[1])
                if best is None or norm(rr) < norm(best):
                    best = rr
        return best
    a, b = (p, 0), (-r, 1)
    while b != (0, 0):
        a, b = b, rem(a, b)
    assert norm(a) == p
    return a


class Split:
    inert = False

    def __init__(self, p, conj_=False):
        self.p, self.N = p, p
        r = cube_root_of_unity(p)
        if conj_:
            r = pow(r, 5, p)
        self.r = r
        self.pi = primary(prime_over(p, r))
        assert (self.pi[0] + self.pi[1] * r) % p == 0
        g = prim_root(p)
        lg = np.zeros(p, dtype=np.int64)
        y = 1
        for k in range(p - 1):
            lg[y] = k
            y = y * g % p
        s = next(s for s in range(6) if pow(g, (p - 1) // 6, p) == pow(r, s, p))
        self.e6 = (lg * s) % 6                                               # (x/π)₆ = ω^e6[x mod π]
        self.zero = np.zeros(p, dtype=bool)
        self.zero[0] = True

    def red(self, a, b):
        return (a + b * self.r) % self.p

    def sym(self, a, b):
        x = self.red(a, b)
        return self.e6[x], self.zero[x]

    def sym1(self, z):
        x = self.red(*z)
        assert x
        return int(self.e6[x])

    def val(self, z):
        v = 0
        while self.red(*z) == 0:
            z = div(z, self.pi)
            v += 1
        return v, z


class Inert:
    inert = True

    def __init__(self, q):
        self.p, self.N, self.pi = q, q * q, (q, 0)
        n = q * q - 1
        fac = [f for f in range(2, n + 1) if n % f == 0 and isprime(f)]

        def fm(x, y):
            return ((x[0] * y[0] - x[1] * y[1]) % q, (x[0] * y[1] + x[1] * y[0] + x[1] * y[1]) % q)

        def fp(x, e):
            r, b = (1, 0), x
            while e:
                if e & 1:
                    r = fm(r, b)
                b = fm(b, b)
                e >>= 1
            return r
        g = next((a, b) for a in range(q) for b in range(1, q) if all(fp((a, b), n // f) != (1, 0) for f in fac))
        lg = np.zeros((q, q), dtype=np.int64)
        x = (1, 0)
        for k in range(n):
            lg[x] = k
            x = fm(x, g)
        z = fp(g, n // 6)
        s = next(s for s in range(6) if (UNITS[s][0] % q, UNITS[s][1] % q) == z)
        self.e6 = (lg * s) % 6
        self.zero = np.zeros((q, q), dtype=bool)
        self.zero[0, 0] = True

    def sym(self, a, b):
        return self.e6[a % self.p, b % self.p], self.zero[a % self.p, b % self.p]

    def sym1(self, z):
        assert (z[0] % self.p, z[1] % self.p) != (0, 0)
        return int(self.e6[z[0] % self.p, z[1] % self.p])

    def val(self, z):
        v = 0
        while z[0] % self.p == 0 and z[1] % self.p == 0:
            z = (z[0] // self.p, z[1] // self.p)
            v += 1
        return v, z


def Dval(primes, es, k, a, b):
    D = mul(UNITS[k], mul(pw((2, 0), a), pw((-1, 2), b)))
    for P, e in zip(primes, es):
        D = mul(D, pw(P.pi, e))
    return D


def reps(M=MOD, count=3, top=6000000):
    """arrays (keys, p, r, a, b): count split primes λ = a + bω, (λ) = (p, ω − r), in each class of (O/M)*"""
    sieve = np.ones(top, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(top ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    out = {}
    need = sum(1 for a in range(M) for b in range(M) if math.gcd(norm((a, b)), 6) == 1)
    full = 0
    for p in range(7, top, 6):
        if not sieve[p]:
            continue
        w = cube_root_of_unity(p)
        for r in (w, pow(w, 5, p)):
            lam = prime_over(p, r)
            if (lam[0] + lam[1] * r) % p:
                lam = conj(lam)
            for u in UNITS:
                y = mul(lam, u)
                lst = out.setdefault((y[0] % M, y[1] % M), [])
                if len(lst) < count:
                    lst.append((p, r, y))
                    full += len(lst) == count
        if full == need:
            break
    assert full == need, (full, need)
    keys = sorted(out)
    arr = [np.array([[out[k][i][j] for i in range(count)] for k in keys], dtype=np.int64) for j in (0, 1)]
    la = np.array([[out[k][i][2][0] for i in range(count)] for k in keys], dtype=np.int64)
    lb = np.array([[out[k][i][2][1] for i in range(count)] for k in keys], dtype=np.int64)
    return np.array(keys, dtype=np.int64), arr[0], arr[1], la, lb


REPS = None


def powmod(b, e, m):
    r = np.ones_like(b)
    b = b % m
    e = e.copy()
    while e.any():
        odd = (e & 1) == 1
        r = np.where(odd, (r * b) % m, r)
        b = (b * b) % m
        e >>= 1
    return r


def dlog6(x, r, p):
    """k with x^((p − 1)/6) ≡ r^k mod p, on arrays; −1 where p divides x"""
    t = powmod(x % p, (p - 1) // 6, p)
    k = np.full(p.shape, -1)
    rk = np.ones_like(p)
    for j in range(6):
        k = np.where(rk == t, j, k)
        rk = (rk * r) % p
    assert ((k >= 0) | (x % p == 0)).all()
    return k


class Fit:
    """the symbols at the representatives that X needs, for one set of primes"""

    def __init__(self, primes):
        keys, P, R, LA, LB = REPS
        self.keys = keys
        self.ew = ((P - 1) // 6) % 6                                         # (ω/λ)₆
        self.e2 = dlog6(np.full(P.shape, 2), R, P)
        self.e3 = dlog6(-1 + 2 * R, R, P)                                    # (√−3/λ)₆
        self.ep = [dlog6(Q.pi[0] + Q.pi[1] * R, R, P) for Q in primes]
        u = np.full(P.shape, -1)
        for k, z in enumerate(UNITS):
            ya = LA * z[0] - LB * z[1]
            yb = LA * z[1] + LB * z[0] + LB * z[1]
            u = np.where((ya % 3 == 2) & (yb % 3 == 0) & (u < 0), k, u)       # λ₀ = ω^u λ
        assert (u >= 0).all()
        self.u = u
        self.bad = np.zeros(P.shape, dtype=bool)
        self.t = []
        for Q in primes:
            sy, z = Q.sym(LA, LB)
            self.t.append(sy)
            self.bad |= z | (P == Q.p)
        assert (~self.bad).any(axis=1).all()
        self.first = np.argmax(~self.bad, axis=1)

    def X(self, es, k, a, b):
        """X as exponents m, X = e^(iπm/3), on an M × M table, −1 off (O/M)*; the representatives must agree"""
        s = k * self.ew + (a + 2) * self.e2 + b * self.e3                      # (4D/λ)₆ = ω^s
        t = self.u + 3
        for e, ep, ty in zip(es, self.ep, self.t):
            s = s + e * ep
            t = t + e * ty
        m = (t - s) % 6                                                      # −conj((4D/λ)₆) λ₀ (λ/π)₆^e / λ
        ref = m[np.arange(len(m)), self.first]
        assert np.all(self.bad | (m == ref[:, None])), (es, k, a, b)
        T = np.full((MOD, MOD), -1, dtype=np.int64)
        T[self.keys[:, 0], self.keys[:, 1]] = ref
        return T


LEVELS = None


def levels():
    """for each class x of (O/M)*: the largest c ≤ 3 with x ≡ 1 mod 2^c where x ≡ 1 mod 27, and the largest c ≤ 6
    with x ≡ 1 mod √−3^c where x ≡ 1 mod 8; −1 elsewhere"""
    global LEVELS
    if LEVELS is None:
        a, b = np.meshgrid(np.arange(MOD), np.arange(MOD), indexing="ij")
        l2 = np.full((MOD, MOD), -1)
        one27 = ((a - 1) % 27 == 0) & (b % 27 == 0)
        for c in range(4):
            l2 = np.where(one27 & ((a - 1) % 2 ** c == 0) & (b % 2 ** c == 0), c, l2)
        l3 = np.full((MOD, MOD), -1)
        one8 = ((a - 1) % 8 == 0) & (b % 8 == 0)
        za, zb = (a - 1) % 27, b % 27
        ok = one8.copy()
        for c in range(7):
            l3 = np.where(ok, c, l3)
            ok = ok & ((za - zb) % 3 == 0)                                   # √−3 divides x − 1
            za, zb = np.where(ok, (za + 2 * zb) // 3, 0), np.where(ok, (-2 * za - zb) // 3, 0)
        LEVELS = l2, l3
    return LEVELS


def conductor(T):
    """(n₂, n₃): the conductor of X is 2^n₂ √−3^n₃"""
    l2, l3 = levels()
    nt = T > 0
    n2 = 1 + int(l2[nt].max(initial=-1))
    n3 = 1 + int(l3[nt].max(initial=-1))
    return n2, n3


def lvalue(T, n2, n3, primes, es):
    """(L(ψ_D, 1), W, error of the functional equation)"""
    Nf = 4 ** n2 * 3 ** n3 * math.prod(P.N for P, e in zip(primes, es) if e % 6)
    A = 3 * Nf
    Mx = int(12 * math.sqrt(A)) + 10
    As, Bs = [], []
    for bb in range(0, int(math.sqrt(4 * Mx / 3)) + 2):
        disc = 4 * Mx - 3 * bb * bb
        if disc < 0:
            break
        aa = np.arange(math.floor((-bb - math.sqrt(disc)) / 2), math.ceil((-bb + math.sqrt(disc)) / 2) + 1)
        As.append(aa)
        Bs.append(np.full(len(aa), bb))
    a, b = np.concatenate(As), np.concatenate(Bs)
    n = a * a + a * b + b * b
    z = (a + b / 2) + 1j * (b * SQ3 / 2)
    ang = np.angle(z)
    keep = (n > 0) & (n <= Mx) & (ang >= -1e-12) & (ang < math.pi / 3 - 1e-12)   # one β per orbit of the units
    a, b, n, z = a[keep], b[keep], n[keep], z[keep]
    two, three = n % 2 == 0, n % 3 == 0
    x8a, x8b = np.where(two, 1, a % 8), np.where(two, 0, b % 8)
    x27a, x27b = np.where(three, 1, a % 27), np.where(three, 0, b % 27)
    m = T[(x8a * 81 + x27a * 136) % MOD, (x8b * 81 + x27b * 136) % MOD]       # CRT through O/8 × O/27
    w = np.where((two & (n2 > 0)) | (three & (n3 > 0)) | (m < 0), 0, np.exp(1j * np.pi * m / 3))
    t = np.zeros(len(a), dtype=np.int64)
    ok = np.ones(len(a), dtype=bool)
    for P, e in zip(primes, es):
        s, zz = P.sym(a, b)
        ok &= ~zz
        t = t - e * s
    w = np.where(ok, w * np.exp(1j * np.pi * t / 3) * z, 0)
    an = np.bincount(n, weights=w.real, minlength=Mx + 1) + 1j * np.bincount(n, weights=w.imag, minlength=Mx + 1)
    an = an[1:]
    k = np.arange(1, len(an) + 1)
    sq = math.sqrt(A)

    def half(x):
        return (np.sum(an / k * np.exp(-2 * np.pi * k * x / sq)),
                np.sum(np.conj(an) / k * np.exp(-2 * np.pi * k / (x * sq))))
    a1, b1 = half(1.0)
    a2, b2 = half(1.25)
    a3, b3 = half(0.85)
    W = (a1 - a2) / (b2 - b1)
    W3 = (a1 - a3) / (b3 - b1)
    return a1 + W * b1, W, abs(W - W3) + abs(abs(W) - 1)


def value(F, primes, es, k, a, b):
    """(D, V_D, W, error, (n₂, n₃), X) with F = Fit(primes)"""
    D = Dval(primes, es, k, a, b)
    T = F.X(es, k, a, b)
    n2, n3 = conductor(T)
    L, W, err = lvalue(T, n2, n3, primes, es)
    return D, norm(D) ** (1 / 12) * L / OMEGA, W, err, (n2, n3), T


ELLS = {}


def traces(D, primes, es, T, top=200):
    """2 Re ψ_D(λ) against ℓ + 1 − #E_D(O/λ) at the split ℓ < top; (disagreements, count)"""
    bad = count = 0
    for ell in range(7, top, 6):
        if not isprime(ell) or any(P.p == ell for P in primes):
            continue
        for cj in (False, True):
            if (ell, cj) not in ELLS:
                ELLS[ell, cj] = Split(ell, cj)
            L = ELLS[ell, cj]
            d = L.red(*D)
            xs = np.arange(ell)
            v = (xs ** 3 + d) % ell
            sq = np.zeros(ell, dtype=np.int64) - 1
            sq[(xs * xs) % ell] = 1
            sq[0] = 0
            ap = -int(sq[v].sum())
            lam = L.pi
            t = sum(e * P.sym1(lam) for P, e in zip(primes, es))
            ph = cmath.exp(1j * math.pi * (T[lam[0] % MOD, lam[1] % MOD] - t) / 3) * cx(lam)
            bad += abs(2 * ph.real - ap) > 1e-6
            count += 1
    return bad, count
