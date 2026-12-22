"""(190): every imaginary twist of the CM curve of conductor d², d = 11, 19, 43, 67, 163, from weighted ternary counts.

E is the curve of conductor d² with complex multiplication by Q(√−d), of rank 1, so L(E, 1) = 0; Ω is its real
period. For a positive ternary form Q with Gram matrix G that is a unit times μ² mod d, for a prime q ≡ 3 mod 4 with
q ∤ d and a vector v isotropic mod q, let

    S(n) = Σ_{x ∈ Z³, Q(x) = n} (μ(x)/d) ω(x),   ω(x) = (⟨v, x⟩/q) if q ∤ ⟨v, x⟩, else (k/q) where x ≡ k v mod q,

on n with q | n, with ⟨v, x⟩ = vᵀGx. These are the generalized theta series of Mao, Rodriguez Villegas and Tornaría:
ω is their weight of the first kind at the auxiliary prime q, (μ/d) that of the second kind. The forms run over the
classes of level 4d² and discriminant 16d³ or d³ that are rank 1 mod d.

g₊ and g₋ are the combinations of the S(q m) on which T(p²) acts as a_p(E), and that vanish off the class
(−m/d) = 1, resp. −1, and at m ≡ 1, 2 mod 4. At d = 11 and 19 the table EXPLICIT gives them as fixed combinations, one
form each at d = 11; at d = 43, 67 and 163 the script enumerates the classes and takes the common kernel of
T(9) − a₃ and T(25) − a₅. For every fundamental −m < 0 with d ∤ m it checks

    √(dm) L(E^(−m), 1) / Ω = c₊ g₊(m)²  if (−m/d) = 1,     c₋ g₋(m)²  if (−m/d) = −1,

with (c₊, c₋) = (4, 2) at d = 11, 19 and 67, and (4, 8) at d = 43 and 163, g± primitive. Controls: the formula of the
other class; x for μ, a linear form whose square is not Q mod d; an auxiliary prime with L(E^(−q), 1) = 0, where the
counts at that prime do not span g±.

usage: uv run --with cypari2 --with numpy python laws/inert_weighted.py [d ...]
"""

import math
import os
import sys
from fractions import Fraction
from multiprocessing import Pool

import cypari2
import numpy as np

CURVES = {11: [0, -1, 1, -7, 10], 19: [0, 0, 1, -38, 90], 43: [0, 0, 1, -860, 9707],
          67: [0, 0, 1, -7370, 243528], 163: [0, 0, 1, -2174420, 1234136692]}

EXPLICIT = {
    11: dict(q=7, zero_q=19, top=2500, forms={
        1: [([[8, 0, -4], [0, 66, -22], [-4, -22, 90]], (2, 0, -1), (1, 3, 0), Fraction(-1, 4))],
        -1: [([[26, -6, -4], [-6, 42, -16], [-4, -16, 48]], (1, 4, -1), (0, 1, 0), Fraction(1, 2))],
    }),
    19: dict(q=31, zero_q=67, top=1500, forms={
        1: [([[8, -4, -4], [-4, 154, -36], [-4, -36, 192]], (1, 9, 9), (1, 1, 11), Fraction(1, 8)),
            ([[10, -2, -4], [-2, 122, 16], [-4, 16, 184]], (1, -4, -8), (1, 0, 1), Fraction(1, 4)),
            ([[18, -8, -6], [-8, 88, 28], [-6, 28, 154]], (1, 8, 6), (1, 1, 18), Fraction(-1, 4))],
        -1: [([[16, -4, -4], [-4, 58, 20], [-4, 20, 248]], (1, -5, -5), (0, 0, 1), Fraction(-1, 4)),
             ([[24, -4, -4], [-4, 26, -12], [-4, -12, 368]], (1, 3, 3), (1, 0, 9), Fraction(-1, 4)),
             ([[42, -2, -14], [-2, 58, 26], [-14, 26, 106]], (1, 9, 6), (1, 2, 21), Fraction(1, 4)),
             ([[42, -16, -14], [-16, 64, -20], [-14, -20, 106]], (1, -4, 6), (1, 1, 11), Fraction(-1, 4)),
             ([[58, -8, -6], [-8, 64, -28], [-6, -28, 74]], (1, -8, -6), (1, 1, 17), Fraction(-1, 4))],
    }),
}

GENUS = {43: dict(q=7, zero_q=11, top=1000), 67: dict(q=7, zero_q=79, top=1000), 163: dict(q=7, zero_q=43, top=1200)}
HECKE = (3, 5)


def legendre(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def gram(pari, G):
    return pari.matrix(3, 3, [c for r in G for c in r])


def points(pari, G, bound):
    """all x ≠ 0 with Q(x) = x·Gx/2 ≤ bound, both signs"""
    V = pari.qfminim(gram(pari, G), 2 * bound, 10**8, 2)[2]
    rows = str(V).strip("[]").split(";")
    X = np.vstack([np.array(r.split(","), dtype=np.int64) for r in rows]).T if int(pari.matsize(V)[1]) else \
        np.zeros((0, 3), dtype=np.int64)
    return np.vstack([X, -X])


def isotropic(G, q):
    """a vector v ≢ 0 mod q with Q(v) ≡ 0 mod q"""
    Ga = np.array(G, dtype=np.int64)
    for v in ([1, 0, 0], [0, 1, 0], [0, 0, 1]) + tuple([1, b, c] for b in range(q) for c in range(q)) + \
            tuple([0, 1, c] for c in range(q)):
        v = np.array(v, dtype=np.int64)
        if (v @ Ga @ v // 2) % q == 0:
            return v
    raise ValueError


def unit_form(G, d):
    """μ with Q ≡ unit · μ² mod d, from the first basis vector u with d ∤ Q(u)"""
    Ga = np.array(G, dtype=np.int64)
    u = next(e for e in np.eye(3, dtype=np.int64) if (e @ Ga @ e // 2) % d)
    return tuple(int(t) for t in (Ga @ u) % d)


def counts(X, G, d, mu, q, v, top):
    """S(q n) for n ≤ top"""
    Ga = np.array(G, dtype=np.int64)
    v = np.array(v, dtype=np.int64)
    Q = np.einsum("ni,ij,nj->n", X, Ga, X) // 2
    keep = (Q % q == 0) & (Q <= q * top)
    X, Q = X[keep], Q[keep]
    Ld = np.array([legendre(i, d) for i in range(d)], dtype=np.int64)
    Lq = np.array([legendre(i, q) for i in range(q)], dtype=np.int64)
    wd = Ld[(X @ np.array(mu, dtype=np.int64)) % d]
    ip = (X @ Ga @ v) % q
    w = Lq[ip]
    k = next(i for i in range(3) if v[i] % q)
    on = ip == 0
    w[on] = Lq[(X[on, k] * pow(int(v[k]), -1, q)) % q]
    S = np.zeros(top + 1, dtype=np.int64)
    np.add.at(S, Q // q, w * wd)
    return S


def hecke(a, p, top):
    """T(p²) on Kohnen's plus space of weight 3/2: a(p²n) + (−n/p) a(n) + p a(n/p²)"""
    return [int(a[p * p * n]) + legendre(-n, p) * int(a[n]) + (p * int(a[n // (p * p)]) if n % (p * p) == 0 else 0)
            for n in range(top + 1)]


def on_class(n, d, cls):
    return n % 4 in (0, 3) and n % d != 0 and legendre(-n, d) == cls


def eigen_part(pari, E, d, vecs, top):
    """for each class, the primitive combination of vecs that T(p²) multiplies by a_p and that vanishes off the class,
    to the length of vecs"""
    nc = len(vecs)
    if nc == 0:
        return {1: None, -1: None}, {1: 0, -1: 0}
    eqs = []
    for p in HECKE:
        ap = int(pari.ellap(E, p))
        H = [hecke(S, p, top) for S in vecs]
        eqs += [[H[j][n] - ap * int(vecs[j][n]) for j in range(nc)] for n in range(1, top + 1)]
    K = pari.matker(pari.matrix(len(eqs), nc, [x for r in eqs for x in r]))
    Kd = [[int(pari.numerator(K[j, i] * pari.denominator(pari.Vec(K[i])))) for j in range(nc)] for i in range(len(K))]
    A = [[int(vecs[j][n]) for j in range(nc)] for n in range(top + 1)]
    out, dims = {}, {}
    for cls in (1, -1):
        off = [n for n in range(1, top + 1) if not on_class(n, d, cls)]
        if not Kd:
            out[cls], dims[cls] = None, 0
            continue
        B = pari.matrix(len(off), len(Kd), [sum(A[n][j] * Kd[i][j] for j in range(nc)) for n in off
                                             for i in range(len(Kd))])
        Z = pari.matker(B)
        dims[cls] = len(Z)
        if len(Z) != 1:
            out[cls] = None
            continue
        z = [Z[0][i] * pari.denominator(Z[0]) for i in range(len(Kd))]
        coef = [sum(int(z[i]) * Kd[i][j] for i in range(len(Kd))) for j in range(nc)]
        acc = np.zeros(len(vecs[0]), dtype=object)
        for j in range(nc):
            if coef[j]:
                acc = acc + coef[j] * vecs[j].astype(object)
        g = [int(x) for x in acc]
        c = math.gcd(*g[:top + 1])
        sign = 1 if next(x for x in g if x) > 0 else -1
        out[cls] = np.array([sign * x // c for x in g], dtype=object)
    return out, dims


def in_span(pari, vecs, g, T, p=1000003):
    """g, to m = T, is a combination of vecs, mod p"""
    flat = [int(x) % p for t in vecs for x in t[1:T + 1]]
    A = pari.matrix(len(vecs), T, flat) * pari.Mod(1, p)
    Ag = pari.matrix(len(vecs) + 1, T, flat + [int(x) % p for x in g[1:T + 1]]) * pari.Mod(1, p)
    return int(pari.matrank(Ag)) == int(pari.matrank(A))


def lcheck(pari, E, d, g, top, const=None):
    """per class: matches of √(dm) L(E^(−m), 1)/Ω = c g(m)², with c found from the first nonzero value if not given"""
    omega = pari.real(E.omega()[0])
    rows = {1: [], -1: []}
    for m in range(3, top + 1):
        if m % d == 0 or not pari.isfundamental(-m):
            continue
        Et = pari.ellinit(pari.elltwist(E, -m))
        lhs = float(pari.ellL1(Et) * pari.sqrt(d * m) / omega) if pari.ellrootno(Et) == 1 else 0.0
        rows[legendre(-m, d)].append((m, lhs))
    res = {}
    for cls in (1, -1):
        c = const[cls] if const else next(round(v / int(g[cls][m]) ** 2) for m, v in rows[cls] if g[cls][m])
        ok = sum(abs(v - c * int(g[cls][m]) ** 2) < 1e-9 * max(1.0, v) for m, v in rows[cls])
        zero = sum(int(g[cls][m]) == 0 for m, _ in rows[cls])
        res[cls] = (c, ok, len(rows[cls]), zero)
    other = sum(abs(v - res[-cls][0] * int(g[-cls][m]) ** 2) < 1e-9 * v
                for cls in (1, -1) for m, v in rows[cls] if v > 1e-9)
    nz = sum(v > 1e-9 for cls in (1, -1) for _, v in rows[cls])
    return res, other, nz, rows


def report(d, res, top):
    for cls in (1, -1):
        c, ok, n, zero = res[cls]
        print(f"  (−m/{d}) = {cls:+d}: √(dm) L/Ω = {c} g(m)² at {ok}/{n} fundamental −m ≥ −{top} with {d} ∤ m, "
              f"zero at {zero}, where E^(−m) has analytic rank at least 2", flush=True)


def kohnen(pari, d, curve, top):
    """g₊, g₋ from PARI's space of weight 3/2 and level 4d², for d ≤ 19"""
    E = pari.ellinit(curve)
    mf = pari.mfinit([4 * d * d, pari("3/2")], 1)
    K = pari.matid(pari.mfdim(mf))
    for p in [p for p in (3, 5, 7, 11, 13, 17) if p != d][:5]:
        K = K * pari.matker((pari.mfheckemat(mf, p * p) - pari.ellap(E, p)) * K)
    V = pari.mfcoefs(mf, top) * K
    forms = {}
    for cls in (1, -1):
        off = [m for m in range(1, top + 1) if not on_class(m, d, cls)]
        ker = pari.matker(pari.matrix(len(off), len(K), [V[m, j] for m in off for j in range(len(K))]))
        assert len(ker) == 1
        g = [sum(int(V[m, j]) * ker[0][j] for j in range(len(K))) for m in range(top + 1)]
        c = math.gcd(*[int(x) for x in g])
        forms[cls] = np.array([int(x) // c for x in g], dtype=object)
    return forms


def combine(pari, d, data, qq, top, mu_of=None, v_of=None):
    """g± from the forms and coefficients of EXPLICIT[d], with the auxiliary prime qq"""
    out = {}
    for cls, rows in data["forms"].items():
        total = np.zeros(top + 1, dtype=object)
        for G, mu, v, a in rows:
            S = counts(points(pari, G, qq * top), G, d, mu_of(G) if mu_of else mu, qq,
                       v_of(G, qq) if v_of else v, top)
            total = total + np.array([a * int(s) for s in S], dtype=object)
        out[cls] = total
    return out


def explicit(pari, d, data):
    top, q = data["top"], data["q"]
    E = pari.ellinit(CURVES[d])

    def combine_(qq, mu_of=None, v_of=None):
        return combine(pari, d, data, qq, top, mu_of, v_of)

    g = combine_(q)
    assert all(x.denominator == 1 for c in (1, -1) for x in g[c])
    print(f"d = {d}, auxiliary prime {q}, the forms of EXPLICIT: " + "; ".join(
        f"{len(rows)} for (−m/{d}) = {c:+d}" for c, rows in data["forms"].items()), flush=True)
    res, other, nz, rows = lcheck(pari, E, d, g, top, const={1: 4, -1: 2})
    report(d, res, top)
    off = sum(int(g[c][m] != 0) for c in (1, -1) for m in range(1, top + 1) if not on_class(m, d, c))
    print(f"  g₊ and g₋ nonzero off their class: {off}")
    k = kohnen(pari, d, CURVES[d], top)
    print(f"  g± are the plus-space forms of level {4 * d * d} up to sign, to m = {top}: "
          f"{all(any((g[c] == s * k[c]).all() for s in (1, -1)) for c in (1, -1))}")
    if d == 11:
        g43 = combine_(43, v_of=isotropic)
        same = all((np.abs(g43[c].astype(float)) == np.abs(g[c].astype(float))).all() for c in (1, -1))
        print(f"  auxiliary prime 43 for 7, v the first isotropic vector: |g±| the same to m = {top}: {same}")
    print(f"  control, the formula of the other class: {other} of the {nz} nonzero")
    gx = combine_(q, mu_of=lambda G: (1, 0, 0))
    cmu = sum(abs(v - float({1: 4, -1: 2}[cls] * gx[cls][m] ** 2)) < 1e-9 * v
              for cls in (1, -1) for m, v in rows[cls] if v > 1e-9)
    print(f"  control, x for μ: {cmu} of the {nz} nonzero")
    zq, ztop = data["zero_q"], min(top, 600)
    vecs = [counts(points(pari, G, zq * ztop), G, d, mu, zq, isotropic(G, zq), ztop)
            for rows_ in data["forms"].values() for G, mu, _, _ in rows_]
    span = []
    for c in (1, -1):
        flat = [int(x) for t in vecs for x in t[1:]]
        A = pari.matrix(len(vecs), ztop, flat)
        Ag = pari.matrix(len(vecs) + 1, ztop, flat + [int(x) for x in k[c][1:ztop + 1]])
        span.append(int(pari.matrank(Ag)) == int(pari.matrank(A)))
    print(f"  control, auxiliary prime {zq}, L(E^(−{zq}), 1) = 0: g₊, g₋ in the span of the counts to m = {ztop}: "
          f"{span[0]}, {span[1]}; counts nonzero: {sum(int(t.any()) for t in vecs)} of {len(vecs)}")
    for c in (1, -1):
        print(f"  g{'₊' if c == 1 else '₋'}:", [(m, int(g[c][m])) for m in range(1, 80) if g[c][m]])


def reduced_chunk(job):
    """Eisenstein-reduced Gram matrices of discriminant delta with leading coefficient 2a, of level dividing N,
    not ≡ 0 mod d"""
    d, delta, a = job
    N, det = 4 * d * d, 2 * delta
    out = []
    for b in range(a, int(math.sqrt(delta / (2 * a))) + 2):
        r = np.arange(-b, b + 1, dtype=np.int64)
        for t in range(-a, a + 1):
            den = 4 * a * b - t * t
            if den <= 0 or (den * N) % (2 * det):
                continue
            for s in range(-a, a + 1):
                num = delta - r * s * t + a * r * r + b * s * s
                good = (num % den == 0) & (num // den >= b)
                if not good.any():
                    continue
                rr = r[good]
                C = 2 * (num[good] // den)
                A, B = 2 * a, 2 * b
                adj = [B * C - rr * rr, A * C - s * s, A * B - t * t + 0 * rr, s * t - A * rr, t * rr - B * s,
                       rr * s - C * t]
                ok = np.ones(len(rr), dtype=bool)
                for x in adj[:3]:
                    ok &= (x * N) % (2 * det) == 0
                for x in adj[3:]:
                    ok &= (x * N) % det == 0
                ok &= ~((A % d == 0) & (B % d == 0) & (C % d == 0) & (rr % d == 0) & (s % d == 0) & (t % d == 0))
                out += [[[A, t, s], [t, B, int(rr[i])], [s, int(rr[i]), int(C[i])]] for i in np.flatnonzero(ok)]
    return out


def genus(pari, d):
    """classes of even positive ternary forms of level 4d² and discriminant 16d³ or d³, rank 1 mod d"""
    jobs = [(d, delta, a) for delta in (16 * d ** 3, d ** 3)
            for a in range(int(round((delta / 2) ** (1 / 3))) + 1, 0, -1)]
    with Pool(int(os.environ.get("NPROC", os.cpu_count() or 4))) as pool:
        forms = [G for part in pool.map(reduced_chunk, jobs, chunksize=1) for G in part]
    buckets = {}
    for G in forms:
        Gm = gram(pari, G)
        bk = buckets.setdefault(tuple(int(x) for x in pari.qfrep(Gm, 80, 1)), [])
        if not any(pari.qfisom(Gm, H) for _, H in bk):
            bk.append((G, Gm))
    return [G for bk in buckets.values() for G, _ in bk]


def all_counts(pari, d, cl, qq, tt, mu_of=None):
    """the nonzero counts S(qq n), n ≤ 25 tt, over the classes cl"""
    P2 = max(HECKE) ** 2
    vecs = []
    for G in cl:
        S = counts(points(pari, G, qq * P2 * tt), G, d, mu_of(G) if mu_of else unit_form(G, d), qq,
                   isotropic(G, qq), P2 * tt)
        if S.any():
            vecs.append(S)
    return vecs


def genus_forms(pari, d, q, top):
    """the classes, the nonzero counts, g± and the dimensions of the part they span, at d ≥ 43"""
    E = pari.ellinit(CURVES[d])
    cl = genus(pari, d)
    vecs = all_counts(pari, d, cl, q, top)
    g, dims = eigen_part(pari, E, d, vecs, top)
    return cl, vecs, g, dims


def by_genus(pari, d, cfg):
    q, top = cfg["q"], cfg["top"]
    E = pari.ellinit(CURVES[d])
    cl, vecs, g, dims = genus_forms(pari, d, q, top)
    print(f"d = {d}, auxiliary prime {q}: {len(cl)} classes, {len(vecs)} with nonzero counts; the part where T(9), "
          f"T(25) act as a₃, a₅ and supported on one class: dimension {dims[1]} and {dims[-1]}", flush=True)
    res, other, nz, rows = lcheck(pari, E, d, g, top)
    report(d, res, top)
    print(f"  control, the formula of the other class: {other} of the {nz} nonzero")
    _, dx = eigen_part(pari, E, d, all_counts(pari, d, cl, q, top, mu_of=lambda G: (1, 0, 0)), top)
    print(f"  control, x for μ: that part has dimension {dx[1]} and {dx[-1]}")
    zq, T = cfg["zero_q"], max(600, 3 * len(cl) // 2)
    zvecs = []
    for G in cl:
        S = counts(points(pari, G, zq * T), G, d, unit_form(G, d), zq, isotropic(G, zq), T)
        if S.any():
            zvecs.append(S)
    span = [in_span(pari, zvecs, g[c], T) for c in (1, -1)]
    print(f"  control, auxiliary prime {zq}, L(E^(−{zq}), 1) = 0: {len(zvecs)} classes with nonzero counts; "
          f"g₊, g₋ in their span to m = {T}: {span[0]}, {span[1]}")
    for c in (1, -1):
        print(f"  g{'₊' if c == 1 else '₋'}:", [(m, int(g[c][m])) for m in range(1, 80) if g[c][m]], flush=True)


def main():
    pari = cypari2.Pari()
    pari.allocatemem(8 * 10**9)
    fields = [int(a) for a in sys.argv[1:]] or [11, 19, 43, 67, 163]
    for d in fields:
        if d in EXPLICIT:
            explicit(pari, d, EXPLICIT[d])
        else:
            by_genus(pari, d, GENUS[d])


if __name__ == "__main__":
    main()
