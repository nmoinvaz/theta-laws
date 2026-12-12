"""Taylor coefficients of θ₃ and θ₄ at the CM points i and √−3, mod p and exactly.

With X = θ₂⁴, Y = θ₄⁴, D = q d/dq (q = e^(2πiτ)) and ϑ = D − kE₂/12 on weight k, Ramanujan's equations read
ϑX = X(X + 2Y)/6, ϑY = −Y(2X + Y)/6, ϑ log θ₃ = (X − Y)/24, ϑ log θ₄ = −(2X + Y)/24. Zagier's recursion
ϑ^[n+1]f = ϑ(ϑ^[n]f) − n(n + k − 1)/144·E₄·ϑ^[n−1]f, E₄ = X² + XY + Y², gives ϑ^[n]θ = θ·P_n(X, Y), and the
non-holomorphic derivative is ∂^m f = Σ_r C(m, r)·(k + m − 1)⋯(k + m − r)·(E₂*/12)^r·ϑ^[m−r]f, E₂* = E₂ − 3/(π Im τ)
(Zagier, The 1-2-3 of Modular Forms, §5.2, (64)–(66)). taylor() returns T_m = ∂^m θ(z₀)/(θ(z₀)·θ₃(z₀)^(4m)) from
x0 = X/θ₃⁴, y0 = Y/θ₃⁴ and e0 = E₂*/θ₃⁴ at z₀: (½, ½, 0) at i and (½ − √3/4, ½ + √3/4, √3/4) at √−3.
exact() does the same exactly, for any weight k, as for η³ = θ₂θ₃θ₄/2 of weight 3/2 with ϑ log η³ = 0.
taylor_quad() works mod p in F_p[√d], for CM points whose values lie in Q(√d), as √−7 in Q(√7).
"""

from fractions import Fraction

import numpy as np

LOG3 = (1, -1)                      # ϑ log θ₃ = (X − Y)/24
LOG4 = (-2, -1)                     # ϑ log θ₄ = −(2X + Y)/24
A317651 = (1, 1, -1, 51, 849, -26199, 1341999, 82018251, 18703396449, -993278479599, -78795859032801,
           38711746282537251, -923351332174412751, 4688204953344642495801, 501271295036889289819599,
           -89944302490128540556106949, -104694993963067299023875442751, 63396004159664562363095882996001)


class Q3:
    """a + b√3 with rational a and b"""

    def __init__(self, a, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    def __add__(self, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return Q3(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __mul__(self, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return Q3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__


R3 = (Q3(Fraction(1, 2), Fraction(-1, 4)), Q3(Fraction(1, 2), Fraction(1, 4)), Q3(0, Fraction(1, 4)))   # at √−3


def taylor(m, p, x0, y0, e0, lin, k=Fraction(1, 2)):
    """∂^m f(z₀)/(f(z₀)·θ₃(z₀)^(4m)) mod p, for the f of weight k with ϑ log f = (aX + bY)/24, (a, b) = lin;
    p may be a prime power"""
    assert p < 2 ** 20                                   # keeps every product below 2⁶³
    inv = {d: pow(d, -1, p) for d in (2, 6, 12, 24, 144)}
    k = k.numerator * pow(k.denominator, -1, p) % p
    a, b = lin
    xs = [pow(x0, j, p) for j in range(m + 1)]
    ys = [pow(y0, j, p) for j in range(m + 1)]
    prev, cur = np.zeros(1, np.int64), np.ones(1, np.int64)
    vals = [1]                                           # P_n(x0, y0), coefficients of X^j Y^(n − j)
    for n in range(m):
        j = np.arange(n + 1, dtype=np.int64)
        new = np.zeros(n + 2, np.int64)
        new[1:] += a % p * inv[24] % p * cur % p         # (aX + bY)/24 · P
        new[:-1] += b % p * inv[24] % p * cur % p
        t = j * cur % p * inv[6] % p                     # ∂P/∂X · X(X + 2Y)/6
        new[1:] += t
        new[:-1] += 2 * t
        u = (n - j) * cur % p * inv[6] % p               # ∂P/∂Y · (−Y(2X + Y)/6)
        new[1:] -= 2 * u
        new[:-1] -= u
        if n:
            d = n * ((n - 1 + k) % p) % p * inv[144] % p * prev % p    # n(n + k − 1)/144 · E₄ · P_{n−1}
            new[2:] -= d
            new[1:-1] -= d
            new[:-2] -= d
        prev, cur = cur, new % p
        xp = np.array(xs[:n + 2], np.int64)
        yp = np.array(ys[n + 1::-1], np.int64)
        vals.append(int(np.sum(cur * xp % p * yp % p) % p))
    tot, binom, fall, ep = 0, 1, 1, 1
    for r in range(m + 1 if e0 else 1):                  # at e0 = 0 only r = 0 counts
        tot = (tot + binom % p * fall % p * ep % p * vals[m - r]) % p
        binom = binom * (m - r) // (r + 1)               # exact C(m, r + 1), as r + 1 may share a factor with p
        fall = fall * ((k + m - 1 - r) % p) % p
        ep = ep * e0 % p * inv[12] % p
    return tot


def exact(top, x0, y0, e0, lin, k=Fraction(1, 2)):
    """T_0, …, T_top of taylor() exactly, with x0, y0, e0 in Q or Q3, for a form of weight k"""
    a, b = lin
    prev, cur = {}, {0: Fraction(1)}
    one = x0 * 0 + 1
    vals, xs, ys = [one], [one], [one]
    for n in range(top):
        xs.append(xs[-1] * x0)
        ys.append(ys[-1] * y0)
        new = {}
        for j, c in cur.items():
            for jj, v in ((j + 1, Fraction(a, 24) * c + j * c / 6 - 2 * (n - j) * c / 6),
                          (j, Fraction(b, 24) * c + 2 * j * c / 6 - (n - j) * c / 6)):
                new[jj] = new.get(jj, 0) + v
        if n:
            for j, c in prev.items():
                v = n * (n - 1 + k) / 144 * c
                for jj in (j + 2, j + 1, j):
                    new[jj] = new.get(jj, 0) - v
        prev, cur = cur, new
        tot = x0 * 0
        for j, c in cur.items():
            tot = tot + xs[j] * ys[n + 1 - j] * c
        vals.append(tot)
    out = []
    for m in range(top + 1):
        tot, binom, fall, ep = x0 * 0, Fraction(1), Fraction(1), one
        for r in range(m + 1):
            tot = tot + vals[m - r] * ep * (binom * fall)
            binom = binom * (m - r) / (r + 1)
            fall = fall * (k + m - 1 - r)
            ep = ep * e0 * Fraction(1, 12)
        out.append(tot)
    return out


def sequences(top):
    """d, e, s, w of the docstring, from T_m with m ≤ top"""
    h = Fraction(1, 2)
    t3 = exact(top, h, h, 0, LOG3)
    assert all(t == 0 for t in t3[1::2])
    d = [t * 128 ** n for n, t in enumerate(t3[::2])]
    e = [t * 16 ** m for m, t in enumerate(exact(top, h, h, 0, LOG4))]
    s, w = [], []
    for m, (u, v) in enumerate(zip(exact(top, *R3, LOG3), exact(top, *R3, LOG4))):
        for _ in range(m):
            u, v = u * Q3(0, 32), v * Q3(0, 16)
        assert u.b == 0 and (m % 3 or v.b == 0) and (m % 3 != 2 or v.a == v.b == 0)
        s.append(u.a)
        if m % 3 == 0:
            w.append(v.a)
    assert all(x.denominator == 1 for x in d + e + s + w)
    return [[int(x) for x in q] for q in (d, e, s, w)]


def taylor_quad(m, p, d, x0, e0, lin, k=Fraction(1, 2)):
    """taylor() over F_p[√d], at a z₀ where x0 = X/θ₃⁴ and e0 = E₂*/θ₃⁴ are r + s√d, given as pairs (r, s) of
    rationals, and y0 = 1 − x0; returns T_m as the pair (a, b) of a + b√d mod p"""
    assert p < 2 ** 20
    inv = {n: pow(n, -1, p) for n in (6, 12, 24, 144)}
    k = k.numerator * pow(k.denominator, -1, p) % p
    a, b = lin
    dd = d % p

    def red(q):
        q = Fraction(q)
        return q.numerator * pow(q.denominator, -1, p) % p

    def mul(u, v):
        return ((u[0] * v[0] + dd * u[1] % p * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

    X = (red(x0[0]), red(x0[1]))
    Y = ((1 - X[0]) % p, -X[1] % p)
    e12 = (red(e0[0]) * inv[12] % p, red(e0[1]) * inv[12] % p)
    xs, ys = [(1, 0)], [(1, 0)]
    for _ in range(m + 1):
        xs.append(mul(xs[-1], X))
        ys.append(mul(ys[-1], Y))
    xa, xb = (np.array([x[i] for x in xs], np.int64) for i in (0, 1))
    ya, yb = (np.array([y[i] for y in ys], np.int64) for i in (0, 1))
    prev, cur = np.zeros(1, np.int64), np.ones(1, np.int64)
    vals = [(1, 0)]                                      # P_n(x0, y0) in F_p[√d]
    for n in range(m):
        j = np.arange(n + 1, dtype=np.int64)
        new = np.zeros(n + 2, np.int64)
        new[1:] += a % p * inv[24] % p * cur % p
        new[:-1] += b % p * inv[24] % p * cur % p
        t = j * cur % p * inv[6] % p
        new[1:] += t
        new[:-1] += 2 * t
        u = (n - j) * cur % p * inv[6] % p
        new[1:] -= 2 * u
        new[:-1] -= u
        if n:
            dl = n * ((n - 1 + k) % p) % p * inv[144] % p * prev % p
            new[2:] -= dl
            new[1:-1] -= dl
            new[:-2] -= dl
        prev, cur = cur, new % p
        jj = np.arange(n + 2)
        pa, pb, qa, qb = xa[jj], xb[jj], ya[n + 1 - jj], yb[n + 1 - jj]
        ra = (pa * qa % p + dd * (pb * qb % p)) % p
        rb = (pa * qb % p + pb * qa % p) % p
        vals.append((int(np.sum(cur * ra % p) % p), int(np.sum(cur * rb % p) % p)))
    tot, binom, fall, ep = (0, 0), 1, 1, (1, 0)
    for r in range(m + 1):
        c = binom % p * fall % p
        term = mul(ep, vals[m - r])
        tot = ((tot[0] + c * term[0]) % p, (tot[1] + c * term[1]) % p)
        binom = binom * (m - r) // (r + 1)
        fall = fall * ((k + m - 1 - r) % p) % p
        ep = mul(ep, e12)
    return tot


def at_i(m, p, lin):
    """taylor() at z₀ = i"""
    h = pow(2, -1, p)
    return taylor(m, p, h, h, 0, lin)


def at_r3(m, p, s, lin, k=Fraction(1, 2)):
    """taylor() at z₀ = √−3, with s ≡ √3 mod p"""
    q = pow(4, -1, p)
    return taylor(m, p, (2 - s) * q % p, (2 + s) * q % p, s * q % p, lin, k)
