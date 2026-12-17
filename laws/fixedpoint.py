"""L(φ, j + 1) of the twist modules in fixed point: exact coefficients, cut-offs to 2^-S, for weights above 6"""
import functools
import math

import mpmath
import numpy as np

try:
    from gmpy2 import mpz                                   # GMP multiplies these sizes about twice as fast
except ImportError:
    mpz = int

S = 320


big = np.frompyfunc(mpz, 1, 1)                              # an array as an object array of mpz


def fix(x):
    return mpz(int(mpmath.floor(x * mpmath.mpf(2) ** S)))


def weights(c, M, j, dps):
    """Γ(j + 1, c n)/j! / n^(j+1) at 2^S, n = 1..M"""
    return _weights(c, M, j, dps, S)


@functools.lru_cache(maxsize=4)                             # repeated by families of one conductor, and at x = 1
def _weights(c, M, j, dps, S):
    with mpmath.workdps(dps):
        B = 512
        q = mpmath.exp(-c)
        t1 = np.array([fix(q ** r) for r in range(B)], dtype=object)
        qb = q ** B
        t2 = np.array([fix(qb ** s) for s in range(M // B + 2)], dtype=object)
        cf = fix(c)
    n = np.arange(1, M + 1)
    e = (t1[n % B] * t2[n // B]) >> S
    nn = big(n)
    y = nn * cf
    one = mpz(1) << S
    s = np.full(M, one, dtype=object)
    for m in range(j, 0, -1):
        s = one + ((y * s) >> S) // m
    return ((e * s) >> S) // nn ** (j + 1)


def lval(ns, P, Q, theta, sq, j, dps=60):
    """the value Σ a_n/n^(j+1) of the functional equation, and the root number, for a_n = P_n + Q_n θ at the sorted
    distinct n in ns, with √(|disc| N) = sq"""
    mpmath.mp.dps = dps
    M = int(ns[-1])
    idx = ns - 1
    halves = []
    for x in (mpmath.mpf(1), mpmath.mpf(5) / 4):
        pair = []
        for c in (2 * mpmath.pi * x / sq, 2 * mpmath.pi / (x * sq)):
            W = weights(c, M, j, dps)[idx]
            sp = mpmath.mpf(int(np.sum(P * W))) / mpmath.mpf(2) ** S
            sqq = mpmath.mpf(int(np.sum(Q * W))) / mpmath.mpf(2) ** S
            pair.append((sp, sqq))
        (p1, q1), (p2, q2) = pair
        halves.append((p1 + q1 * theta, p2 + q2 * mpmath.conj(theta)))
    (a1, b1), (a2, b2) = halves
    w = (a1 - a2) / (b2 - b1)
    return a1 + w * b1, w


def power(x, y, j, mul):
    """β^(2j+1) for β = x + y θ, exact, by mul((a, b), (c, d))"""
    x, y = big(x), big(y)
    X, Y = x, y
    for _ in range(2 * j):
        X, Y = mul((X, Y), (x, y))
    return X, Y


def collapse(n, P, Q, Mf):
    """sums of P and Q over equal n ≤ Mf, n sorted"""
    starts = np.flatnonzero(np.r_[True, n[1:] != n[:-1]])
    ns = n[starts]
    sel = ns <= Mf
    return ns[sel], np.add.reduceat(P, starts)[sel], np.add.reduceat(Q, starts)[sel]


def gauss_values(G, ps, rs, fams, j, legtab, dps=60):
    """X_j over Q(i) for each family (table of χ₀ ε, c): j! N^((2j+1)/4) |L(φ, j + 1)| / (π^(j+1) |η(i)|^(2(2j+1)))
    with φ((β)) = (χ₀ ε)(β)^(2j+1) (β/𝔫) β^(2j+1)"""
    Nn = math.prod(ps)
    conds = [2 ** c * Nn for t, c in fams]
    Ms = [int((12 + 3 * j) * math.sqrt(4 * N)) + 10 for N in conds]
    M = max(Ms)
    R = int(math.sqrt(M)) + 1
    a, b = np.meshgrid(np.arange(1, R + 1), np.arange(0, R + 1), indexing="ij")
    a, b = a.ravel(), b.ravel()
    n = a * a + b * b
    keep = n <= M
    a, b, n = a[keep], b[keep], n[keep]
    order = np.argsort(n, kind="stable")
    a, b, n = a[order], b[order], n[order]
    chi = np.ones(len(a), dtype=np.int64)
    for p, r in zip(ps, rs):
        chi = chi * legtab(p)[(a + b * r) % p].astype(np.int64)
    X, Y = power(a.astype(object), b.astype(object), j, lambda u, v: (u[0] * v[0] - u[1] * v[1],
                                                                       u[0] * v[1] + u[1] * v[0]))
    mpmath.mp.dps = dps
    q = mpmath.exp(-2 * mpmath.pi)
    eta2 = abs(mpmath.exp(-2 * mpmath.pi / 24) * mpmath.qp(q)) ** 2
    out = []
    for (t, c), N, Mf in zip(fams, conds, Ms):
        T0 = np.zeros((8, 8), dtype=np.int64)
        T1 = np.zeros((8, 8), dtype=np.int64)
        for (x, y), v in t.items():
            v = complex(v) ** (2 * j + 1)
            T0[x, y], T1[x, y] = round(v.real), round(v.imag)
        c0, c1 = chi * T0[a % 8, b % 8], chi * T1[a % 8, b % 8]
        P, Q = c0 * X - c1 * Y, c0 * Y + c1 * X
        ns, Pn, Qn = collapse(n, P, Q, Mf)
        L, w = lval(ns, Pn, Qn, mpmath.mpc(0, 1), mpmath.sqrt(4 * N), j, dps)
        x = mpmath.factorial(j) * mpmath.mpf(N) ** (mpmath.mpf(2 * j + 1) / 4) * L / (
            mpmath.pi ** (j + 1) * eta2 ** (2 * j + 1))
        out.append((x, w))
    return out


def twist_values(F, ps, rs, fams, j, legtab, dps=60):
    """X_j of twist.values for each family (T, ex₂, e), as (value, root number)"""
    d, c = F.d, F.c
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
            a = a[a > 0]
        As.append(a)
        Bs.append(np.full(len(a), b))
    a, b = np.concatenate(As), np.concatenate(Bs)
    n = a * a + a * b + c * b * b
    keep = (n > 0) & (n <= M)
    a, b, n = a[keep], b[keep], n[keep]
    order = np.argsort(n, kind="stable")
    a, b, n = a[order], b[order], n[order]
    chi = np.ones(len(a), dtype=np.int64)
    for p, r in zip(ps, rs):
        chi = chi * legtab(p)[(a + b * r) % p].astype(np.int64)
    X, Y = power(a.astype(object), b.astype(object), j, lambda u, v: (u[0] * v[0] - c * u[1] * v[1],
                                                                       u[0] * v[1] + u[1] * v[0] + u[1] * v[1]))
    ld = F.legd[(a + b * (d + 1) // 2) % d].astype(np.int64)
    mpmath.mp.dps = dps
    z = (1 + mpmath.sqrt(-d)) / 2
    eta2 = abs(mpmath.exp(2j * mpmath.pi * z / 24) * mpmath.qp(mpmath.exp(2j * mpmath.pi * z))) ** 2
    out = []
    for (T, ex, e), N, Mf in zip(fams, conds, Ms):
        w = chi * T[a % 8, b % 8].astype(np.int64) * (ld if e else 1)
        ns, Pn, Qn = collapse(n, w * X, w * Y, Mf)
        L, wr = lval(ns, Pn, Qn, z, mpmath.sqrt(d * N), j, dps)
        x = mpmath.factorial(j) * mpmath.mpf(N) ** (mpmath.mpf(2 * j + 1) / 4) * L / (
            mpmath.pi ** (j + 1) * eta2 ** (2 * j + 1))
        out.append((x, wr))
    return out


def sqrt2_values(ps, rs, fams, j, legtab, dps=60):
    """X_j over Q(√−2) for each (table t on (a mod 8, b mod 4), c) of heegner18.series"""
    Nn = math.prod(ps)
    conds = [2 ** c * Nn for t, c in fams]
    sqs = [math.sqrt(8 * N) for N in conds]
    Ms = [int((12 + 3 * j) * s) + 10 for s in sqs]
    M = max(Ms)
    As, Bs = [], []
    for b in range(0, int(math.sqrt(M / 2)) + 1):
        lim = int(math.sqrt(M - 2 * b * b))
        a = np.arange(-lim, lim + 1)
        if b == 0:
            a = a[a > 0]
        As.append(a)
        Bs.append(np.full(len(a), b))
    a, b = np.concatenate(As), np.concatenate(Bs)
    n = a * a + 2 * b * b
    keep = (n > 0) & (n <= M)
    a, b, n = a[keep], b[keep], n[keep]
    order = np.argsort(n, kind="stable")
    a, b, n = a[order], b[order], n[order]
    chi = np.ones(len(a), dtype=np.int64)
    for p, r in zip(ps, rs):
        chi = chi * legtab(p)[(a + b * r) % p].astype(np.int64)
    X, Y = power(a.astype(object), b.astype(object), j, lambda u, v: (u[0] * v[0] - 2 * u[1] * v[1],
                                                                       u[0] * v[1] + u[1] * v[0]))
    mpmath.mp.dps = dps
    z = mpmath.sqrt(-2)
    eta = abs(mpmath.exp(2j * mpmath.pi * z / 24) * mpmath.qp(mpmath.exp(2j * mpmath.pi * z))) ** 2 * mpmath.sqrt(2)
    out = []
    for (t, c), N, Mf in zip(fams, conds, Ms):
        A = np.array([[t[(x, y)] if x % 2 else (1 if c == 0 else 0) for y in range(4)] for x in range(8)],
                     dtype=np.int64)
        w = chi * A[a % 8, b % 4]
        ns, Pn, Qn = collapse(n, w * X, w * Y, Mf)
        L, wr = lval(ns, Pn, Qn, z, mpmath.sqrt(8 * N), j, dps)
        x = mpmath.factorial(j) * mpmath.mpf(N) ** (mpmath.mpf(2 * j + 1) / 4) * L / (
            mpmath.pi ** (j + 1) * eta ** (2 * j + 1))
        out.append((x, wr))
    return out
