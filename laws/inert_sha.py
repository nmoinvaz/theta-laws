"""Law 254: the Tate–Shafarevich groups of the imaginary twists of the curves of (190).

With g± and c± of (190), at every fundamental −m with d ∤ m and g±(m) ≠ 0,

  #Ш(E^(−m)) = c± g±(m)² / 2^(1 + I(m) + 2s(m)),
  I(m) = #{odd p | m inert in K} + [8 | m],  s(m) = #{p | m split in K with a_p(E) even}.

At d = 11, 19 and 67, where c₋ = 2, this is (g±(m)/2^k(m))² with k(m) = ⌊I(m)/2⌋ + s(m).

checks:
  divisibility  2^(1 + I + 2s) | c± g±(m)² at every fundamental −m with m ≤ X. The counts of (190) come from a
                split of each form as A·Q = U² + c·B(y, z), so that S(qm) is a sum of strided adds of binary
                series; they equal the direct counts of inert_weighted.py to m = 1000 first.
  sha           c± g²/2^(1 + I + 2s) against PARI's BSD quotient L(E', 1)/ellbsd(E') of E' = E^(−m), at m ≤ T.
controls: k without s; k counting every odd prime of m.

also: #Ш odd by I + s; at I + s = 0, where the 2-Selmer group is that of the least m of the class, #Ш is odd at
d = 11, 19 and 67 and 4 | #Ш at 43 and 163 (control: I = 0 alone); and the share with p | #Ш at split and inert p
against Delaunay's heuristic.
The rate of L = 0 by (I, s) against √ℓ, ℓ = max(c±, 2^(1 + I + 2s)) the least nonzero value that (254) forces, and
the count of L = 0 to X against c X^(3/4) (log X)^b of Conrey, Keating, Rubinstein and Snaith with that
discretization. At I + s = 0 at 43 and 163, where Ш[2] = (Z/2)², a = v₂(#Ш)/2 against P(a + 1)/P(a) = 1/2 of
Bhargava, Kane, Lenstra, Poonen and Rains.
At odd m, the medians of log L and log(#Ш/√m) against the means −(1/2) log log m of Keating and Snaith and
−(1/2 + (5/6) log 2) log log m of Radziwiłł and Soundararajan (Conjecture 1, 2-division field of degree 6), and the
counts of the least values of √#Ш against a flat density at 0.
At I + s = 0, the 2-Selmer rank at the first m of each class from ellrank, which is the rank there at every m.

At d ≥ 43, g± is the combination of the class counts that T(9) and T(25) multiply by a₃ and a₅, from the genus to
m = 25·GTOP, counted fast after a change of coordinates; with X = 0 the genus counts to T alone.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_sha.py [--d 11 19] [--X 10000000] [--T 4000]
"""

import argparse
import itertools
import math
import time
from fractions import Fraction

import cypari2
import numpy as np

from inert_190_proof import level, sturm, sublattice
from inert_weighted import (CURVES, EXPLICIT, GENUS, HECKE, combine, counts, genus, genus_forms, hecke, isotropic,
                            legendre, on_class, points, unit_form)

TOP = {11: (10 ** 7, 4000), 19: (10 ** 6, 1500), 43: (2 * 10 ** 6, 400), 67: (5 * 10 ** 6, 400), 163: (10 ** 6, 1200)}
GTOP = {43: 200, 67: 300, 163: 1600}
C = {11: {1: 4, -1: 2}, 19: {1: 4, -1: 2}, 43: {1: 4, -1: 8}, 67: {1: 4, -1: 2}, 163: {1: 4, -1: 8}}


def split(G):
    """A, c, B, s, r with A·Q = U² + c·B(y, z), U = (Gx)₁/g and x = (U − r(y, z))/s"""
    g = math.gcd(G[0][0], G[0][1], G[0][2])
    s, r1, r2 = G[0][0] // g, G[0][1] // g, G[0][2] // g
    a2 = G[0][0]
    num = (a2 * G[1][1] - G[0][1] ** 2, 2 * (a2 * G[1][2] - G[0][1] * G[0][2]), a2 * G[2][2] - G[0][2] ** 2)
    assert all(t % (g * g) == 0 for t in num) and (2 * a2) % (g * g) == 0
    D = tuple(t // (g * g) for t in num)
    c = math.gcd(*D)
    return 2 * a2 // (g * g), c, tuple(t // c for t in D), s, (r1, r2)


def binary_points(B, top):
    """all (y, z) with B(y, z) ≤ top"""
    b0, b1, b2 = B
    zmax = math.isqrt(4 * b0 * top // (4 * b0 * b2 - b1 * b1)) + 1
    ys, zs = [], []
    for z in range(-zmax, zmax + 1):
        dd = b1 * b1 * z * z - 4 * b0 * (b2 * z * z - top)
        if dd < 0:
            continue
        sq = math.isqrt(dd)
        y = np.arange((-b1 * z - sq) // (2 * b0) - 1, (-b1 * z + sq) // (2 * b0) + 2, dtype=np.int64)
        y = y[b0 * y * y + b1 * z * y + b2 * z * z <= top]
        ys.append(y)
        zs.append(np.full(len(y), z, dtype=np.int64))
    return np.concatenate(ys), np.concatenate(zs)


def fast_counts(G, mu, v, d, q, X):
    """S(qm), m ≤ X, with the weights of (190)"""
    A, c, B, s, (r1, r2) = split(G)
    M, K = A * q, math.lcm(q, s)
    assert math.gcd(c, M) == 1 and K % M == 0 or M == q
    gl = math.gcd(G[0][0], G[0][1], G[0][2])
    lam = next(t for t in range(1, d) if all((mu[i] - t * G[0][i] // gl) % d == 0 for i in range(3)))
    Ld = np.array([legendre(lam * i, d) for i in range(d)], dtype=np.int64)
    Lq = np.array([legendre(i, q) for i in range(q)], dtype=np.int64)
    gv = (np.array(G, dtype=np.int64) @ np.array(v, dtype=np.int64)) % q
    k = next(i for i in range(3) if v[i] % q)
    vk = pow(int(v[k]), -1, q)
    ys, zs = binary_points(B, M * X // c + M)
    bv = B[0] * ys * ys + B[1] * ys * zs + B[2] * zs * zs
    rr = r1 * ys + r2 * zs
    inv_s, cinv = pow(s, -1, q), pow(c, -1, M)
    S = np.zeros(X + 1, dtype=np.int64)
    Umax = math.isqrt(M * X)
    key = (rr % s) * M + bv % M
    order = np.argsort(key, kind="stable")
    keys = key[order]
    for kap in range(K):
        beta = (-kap * kap * cinv) % M
        want = (kap % s) * M + beta
        sel = order[np.searchsorted(keys, want):np.searchsorted(keys, want, side="right")]
        xq = ((kap - rr[sel]) * inv_s) % q
        yy, zz = ys[sel], zs[sel]
        ip = (gv[0] * xq + gv[1] * yy + gv[2] * zz) % q
        w = Lq[ip]
        on = ip == 0
        w[on] = Lq[(np.stack([xq, yy % q, zz % q])[k][on] * vk) % q]
        arr = np.bincount((bv[sel] - beta) // M, weights=w, minlength=X // c + 2).astype(np.int64)
        for U in range(kap - (Umax // K + 1) * K, Umax + 1, K):
            if abs(U) > Umax or Ld[U % d] == 0:
                continue
            m0 = (U * U + c * beta) // M
            if m0 <= X:
                n = (X - m0) // c + 1
                S[m0:m0 + c * n:c] += Ld[U % d] * arr[:n]
    return S


def g_fast(d, X):
    data = EXPLICIT[d]
    out = {}
    for cls, rows in data["forms"].items():
        den = math.lcm(*[a.denominator for *_, a in rows])
        tot = np.zeros(X + 1, dtype=np.int64)
        for G, mu, v, a in rows:
            tot += fast_counts(G, mu, v, d, data["q"], X) * int(a * den)
        assert np.all(tot % den == 0)
        out[cls] = tot // den
    return out


def arrange(G, mu, v, d, q):
    """an order and shear x = U x' of the coordinates in which split meets the conditions of fast_counts; the count
    is unchanged with G' = UᵀGU, μ' = Uᵀμ and v' = U⁻¹v"""
    for p in itertools.permutations(range(3)):
        G1 = [[G[p[i]][p[j]] for j in range(3)] for i in range(3)]
        m1, v1 = [mu[p[i]] for i in range(3)], [v[p[i]] for i in range(3)]
        for a, b in sorted(itertools.product(range(-3, 4), repeat=2), key=lambda t: abs(t[0]) + abs(t[1])):
            U = [[1, 0, 0], [a, 1, 0], [b, 0, 1]]
            Gp = [[sum(U[k][i] * G1[k][t] * U[t][j] for k in range(3) for t in range(3)) for j in range(3)]
                  for i in range(3)]
            if all(t % d == 0 for t in Gp[0]):
                continue
            try:
                A, c, B, s_, _ = split(Gp)
            except AssertionError:
                continue
            M, K = A * q, math.lcm(q, s_)
            if (math.gcd(c, M) == 1 and K % M == 0) or M == q:
                mp = tuple(sum(U[k][i] * m1[k] for k in range(3)) for i in range(3))
                return Gp, mp, (v1[0], v1[1] - a * v1[0], v1[2] - b * v1[0])
    raise ValueError(G)


def genus_combination(pari, d, q, top):
    """g± at d ≥ 43 as a combination of the counts of the classes, with its coefficients: the part that T(9) and T(25)
    multiply by a₃ and a₅ and that vanishes off one class, as eigen_part of inert_weighted.py finds it"""
    E = pari.ellinit(CURVES[d])
    P2 = max(HECKE) ** 2
    rows = []
    for G in genus(pari, d):
        mu, v = unit_form(G, d), isotropic(G, q)
        Sv = counts(points(pari, G, q * P2 * top), G, d, mu, q, v, P2 * top)
        if Sv.any():
            rows.append((G, mu, v, Sv))
    vecs = [r[3] for r in rows]
    nc = len(vecs)
    eqs = []
    for p in HECKE:
        ap = int(pari.ellap(E, p))
        H = [hecke(Sv, p, top) for Sv in vecs]
        eqs += [[H[j][n] - ap * int(vecs[j][n]) for j in range(nc)] for n in range(1, top + 1)]
    K = pari.matker(pari.matrix(len(eqs), nc, [x for r in eqs for x in r]))
    Kd = [[int(pari.numerator(K[j, i] * pari.denominator(pari.Vec(K[i])))) for j in range(nc)] for i in range(len(K))]
    A = [[int(vecs[j][n]) for j in range(nc)] for n in range(top + 1)]
    out = {}
    for cls in (1, -1):
        off = [n for n in range(1, top + 1) if not on_class(n, d, cls)]
        Z = pari.matker(pari.matrix(len(off), len(Kd), [sum(A[n][j] * Kd[i][j] for j in range(nc)) for n in off
                                                        for i in range(len(Kd))]))
        assert len(Z) == 1
        z = [Z[0][i] * pari.denominator(Z[0]) for i in range(len(Kd))]
        coef = [sum(int(z[i]) * Kd[i][j] for i in range(len(Kd))) for j in range(nc)]
        acc = np.zeros(len(vecs[0]), dtype=object)
        for j in range(nc):
            if coef[j]:
                acc = acc + coef[j] * vecs[j].astype(object)
        g = [int(x) for x in acc]
        c = math.gcd(*g[:top + 1])
        sign = 1 if next(x for x in g if x) > 0 else -1
        out[cls] = ([(rows[j][0], rows[j][1], rows[j][2], Fraction(sign * coef[j], c)) for j in range(nc) if coef[j]],
                    [sign * x // c for x in g])
    return out, nc


def g_genus_fast(pari, d, X, top):
    """g± to X at d ≥ 43 from the fast counts of the forms of genus_combination, with its checks"""
    q = GENUS[d]["q"]
    E = pari.ellinit(CURVES[d])
    t0 = time.time()
    combo, nc = genus_combination(pari, d, q, top)
    out, notes = {}, []
    for cls in (1, -1):
        rows, gref = combo[cls]
        N0 = math.lcm(*[level(pari, sublattice(pari, G, mu, d, q)) for G, mu, v, _ in rows])
        den = math.lcm(*[a.denominator for *_, a in rows])
        tot = np.zeros(X + 1, dtype=np.int64)
        direct = True
        for G, mu, v, a in rows:
            f = fast_counts(*arrange(G, mu, v, d, q), d, q, X)
            ref = counts(points(pari, G, q * 300), G, d, mu, q, v, 300)
            direct &= all(int(f[n]) == int(t) for n, t in enumerate(ref))
            tot += f * int(a * den)
        assert np.all(tot % den == 0)
        g = tot // den
        same = all(int(g[n]) == int(gref[n]) for n in range(len(gref)))
        off = not np.any(g[[n for n in range(1, X + 1) if not on_class(n, d, cls)]])
        hk = []
        for p in HECKE + (11, 13):
            ap, lim = int(pari.ellap(E, p)), X // (p * p)
            h = hecke(g, p, lim)
            hk.append(f"{p}: to {lim} {all(h[n] == ap * int(g[n]) for n in range(1, lim + 1))}")
        notes.append(f"g{'₊' if cls == 1 else '₋'} from {len(rows)} forms, each equal to its direct count to m = 300: "
                     f"{direct}; equal to the g of the genus to m = {len(gref) - 1}: {same}; "
                     f"zero off the class: {off}; "
                     f"T(p²) g = a_p g, p {', '.join(hk)}; level {N0}, Sturm bound {sturm(N0)}")
        out[cls] = g
    print(f"d = {d}: the counts of (190) at m ≤ {X} from the {nc} classes with nonzero counts in "
          f"{time.time() - t0:.0f} s; " + "; ".join(notes), flush=True)
    return out


def sieve(pari, d, X):
    """I, s, every odd ω, the fundamental −m with d ∤ m, and the class (−m/d)"""
    E = pari.ellinit(CURVES[d])
    isp = np.ones(X + 1, dtype=bool)
    isp[:2] = False
    for p in range(2, math.isqrt(X) + 1):
        if isp[p]:
            isp[p * p::p] = False
    odd = np.flatnonzero(isp)
    odd = odd[(odd > 2) & (odd != d)]
    m = np.arange(X + 1)
    inert, s, w = (np.zeros(X + 1, dtype=np.int64) for _ in range(3))
    for p in odd:
        p = int(p)
        w[p::p] += 1
        if legendre(-d, p) == -1:
            inert[p::p] += 1
        elif int(pari.ellap(E, p)) % 2 == 0:
            s[p::p] += 1
    inert[m % 8 == 0] += 1
    w[m % 8 == 0] += 1
    sqf = np.ones(X + 1, dtype=bool)
    for p in odd[odd * odd <= X]:
        sqf[p * p::p * p] = False
    if d != 3:
        sqf[9::9] = False
    fund = ((m % 4 == 3) & sqf) | ((m % 4 == 0) & np.isin((m // 4) % 4, (1, 2)) & sqf)
    fund[:3] = False
    fund &= m % d != 0
    lm = np.array([legendre(t, d) for t in range(d)], dtype=np.int64)
    return inert, s, w, fund, lm[(-m) % d]


def v2(a):
    a = np.abs(a)
    return np.log2(a & -a).astype(np.int64)


def fundamental_list(pari, d, top):
    """the m ≤ top with −m fundamental and d ∤ m"""
    return [m for m in range(3, top + 1) if m % d and pari.isfundamental(-m)]


def prime_data(pari, d, E, m):
    """I(m), s(m) and the count of every odd prime of m, plus [8 | m]"""
    odd = [int(p) for p in pari.factor(m)[0] if int(p) > 2]
    ni = sum(legendre(-d, p) == -1 for p in odd) + (m % 8 == 0)
    sp = sum(legendre(-d, p) == 1 and int(pari.ellap(E, p)) % 2 == 0 for p in odd)
    return ni, sp, len(odd) + (m % 8 == 0)


def against_bsd(pari, d, E, ms, gval, ni, s, w):
    """#Ш = c± g²/2^(1 + I + 2s) against PARI's BSD quotient, with the two controls"""
    res, ctl_s, ctl_w, tot = 0, 0, 0, 0
    for m in ms:
        gm = gval(m)
        if gm == 0:
            continue
        Et = pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(E, -m))))
        sha = pari.ellL1(Et) / pari.ellbsd(Et)
        r = int(pari.round(sha))
        assert abs(float(sha) - r) < 1e-8, (m, sha)
        c = C[d][legendre(-m, d)] * gm * gm
        tot += 1
        res += Fraction(c, 2 ** (1 + ni(m) + 2 * s(m))) == r
        ctl_s += Fraction(c, 2 ** (1 + ni(m))) == r
        ctl_w += Fraction(c, 2 ** (1 + w(m) + 2 * s(m))) == r
    print(f"  #Ш = c± g²/2^(1 + I + 2s) against PARI's BSD quotient at the {tot} twists with g ≠ 0: {res} of {tot}; "
          f"control without s: {ctl_s}; control with every odd prime for I: {ctl_w}", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=[11, 19, 43, 67, 163])
    ap.add_argument("--X", type=int)
    ap.add_argument("--T", type=int)
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10 ** 9)
    pari.set_real_precision(30)
    for d in a.d:
        E = pari.ellinit(CURVES[d])
        selmer_classes(pari, d, E)
        X, T = a.X if a.X is not None else TOP[d][0], a.T or TOP[d][1]
        if d not in EXPLICIT and not X:
            top = T
            g = genus_forms(pari, d, 7, top)[2]
            ms = fundamental_list(pari, d, top)
            pd = {m: prime_data(pari, d, E, m) for m in ms}
            print(f"d = {d}: g± of (190) from the genus at m ≤ {top}, {len(ms)} fundamental −m with {d} ∤ m",
                  flush=True)
            against_bsd(pari, d, E, ms, lambda m: int(g[legendre(-m, d)][m]), lambda m: pd[m][0],
                        lambda m: pd[m][1], lambda m: pd[m][2])
            local(pari, d, E, ms, pd)
            continue
        t0 = time.time()
        if d in EXPLICIT:
            g = g_fast(d, X)
            top = min(X, 1000)
            k = combine(pari, d, EXPLICIT[d], EXPLICIT[d]["q"], top)
            same = all(int(g[c][n]) == int(k[c][n]) for c in (1, -1) for n in range(1, top + 1))
            print(f"d = {d}: the counts of (190) at m ≤ {X} in {time.time() - t0:.0f} s; equal to the direct counts "
                  f"at m ≤ {top}: {same}", flush=True)
        else:
            g = g_genus_fast(pari, d, X, GTOP[d])
        ni, s, w, fund, cls = sieve(pari, d, X)
        val = np.where(cls == 1, g[1], g[-1])
        idx = np.flatnonzero(fund)
        nz = idx[val[idx] != 0]
        cc = np.where(cls[nz] == 1, C[d][1], C[d][-1])
        vL = v2(val[nz]) * 2 + v2(cc)
        need = 1 + ni[nz] + 2 * s[nz]
        one = cc * val[nz] * val[nz] == 1 << need
        print(f"  {len(idx)} fundamental −m with {d} ∤ m, m ≤ {X}: g = 0 at {len(idx) - len(nz)}; "
              f"2^(1 + I + 2s) | c± g² at {int((vL >= need).sum())} of {len(nz)}, #Ш odd at {int((vL == need).sum())}, "
              f"#Ш = 1 at {int(one.sum())}")
        print(f"  control without s: {int((vL >= 1 + ni[nz]).sum())} of {len(nz)}, so it holds and is weaker; "
              f"control with every odd prime for I: {int((vL >= 1 + w[nz] + 2 * s[nz]).sum())}", flush=True)
        kk = ni[idx] // 2 + s[idx]
        zero = val[idx] == 0
        print("  share with L = 0 by k = ⌊I/2⌋ + s:", ", ".join(
            f"k = {t}: {int(zero[kk == t].sum())} of {int((kk == t).sum())}" for t in range(5) if (kk == t).any()))
        selmer(d, idx, val, cls, ni, s)
        vanishing(d, idx, val, ni, s)
        two_part(d, idx, val, cls, ni, s)
        distribution(d, idx, val, cls, ni, s)
        ms = [int(m) for m in idx[idx <= T]]
        against_bsd(pari, d, E, ms, lambda m: int(val[m]), lambda m: int(ni[m]), lambda m: int(s[m]),
                    lambda m: int(w[m]))
        ml = [int(m) for m in idx[idx <= 5 * T]]
        local(pari, d, E, ml, {m: (int(ni[m]), int(s[m])) for m in ml})


def vanishing(d, idx, val, ni, s):
    """L = 0 by (I, s) against √ℓ m^(-1/4), ℓ = max(c±, 2^(1 + I + 2s)) the least nonzero value of (254), against the
    (1, 0) cell where ℓ = 4; N(X) against its log power"""
    g = val[idx]
    zero = g == 0
    lo = max(int(idx[-1]) // 10, 1)
    k = idx >= lo
    mw = idx.astype(float) ** -0.25

    def rate(q):
        return float(zero[q].mean()) / float(mw[q].mean())

    base = rate(k & (ni[idx] == 1) & (s[idx] == 0))
    cells = []
    for i in range(5):
        for t in range(3):
            q = k & (ni[idx] == i) & (s[idx] == t)
            if q.sum() >= 1000 and (i, t) != (1, 0):
                least = max(C[d][1 if i % 2 else -1], 2 ** (1 + i + 2 * t))
                cells.append(f"({i}, {t}) {rate(q) / base:.2f} ({math.sqrt(least / 4):.2f})")
    print(f"  L = 0 at {lo} ≤ m, by (I, s), the rate over m^(-1/4) against (1, 0), and √(ℓ/4) with "
          f"ℓ = max(c±, 2^(1 + I + 2s)):",
          ", ".join(cells), flush=True)
    b = 3 / 8 + 1 / math.sqrt(2) - 1 / 3
    zs = idx[zero]
    tops = [10 ** e for e in range(4, 9) if 10 ** e <= idx[-1]] + [int(idx[-1])]
    prev, out = None, []
    for X in tops:
        n = int(np.searchsorted(zs, X, side="right"))
        r = n / X ** 0.75
        loc = ""
        if prev:
            loc = f", local power {math.log(r / prev[1]) / math.log(math.log(X) / math.log(prev[0])):.3f}"
        out.append(f"X = {X}: N = {n}, N/X^(3/4) = {r:.4f}{loc}")
        prev = (X, r)
    print(f"  N(X) = #{{m ≤ X: L = 0}}, against c X^(3/4) (log X)^b with b = 3/8 + 1/√2 − 1/3 = {b:.4f}:",
          "; ".join(out), flush=True)


def two_part(d, idx, val, cls, ni, s):
    """at I + s = 0 where Ш[2] = (Z/2)², the counts of a = v₂(#Ш)/2 by range of m, against P(a + 1)/P(a) = 1/2 from
    #G/#Sp(G) at G = (Z/2^a)², Theorem 3.11 of Bhargava, Kane, Lenstra, Poonen and Rains"""
    k = (ni[idx] + s[idx] == 0) & (val[idx] != 0)
    m, g = idx[k], val[idx[k]]
    sha = np.where(cls[m] == 1, C[d][1], C[d][-1]) * g * g // 2
    a = v2(sha) // 2
    if not a.any():
        return
    cuts = [c for c in (1, 10 ** 5, 10 ** 6) if c < m[-1]] + [int(m[-1]) + 1]
    out = []
    for lo, hi in zip(cuts, cuts[1:]):
        n = np.bincount(a[(m >= lo) & (m < hi)], minlength=8)[1:8]
        out.append(f"{lo} ≤ m < {hi}: a = 1..7 at {', '.join(str(int(x)) for x in n)}, ratios "
                   + " ".join(f"{n[t + 1] / n[t]:.3f}" for t in range(5) if n[t]))
    print(f"  at I + s = 0, the {len(m)} twists with L ≠ 0 by a = v₂(#Ш)/2, against P(a + 1)/P(a) = 1/2:",
          "; ".join(out), flush=True)


def distribution(d, idx, val, cls, ni, s):
    """log L and log(#Ш/√m) at odd m by decade against Keating–Snaith and Radziwiłł–Soundararajan; √#Ш near 0"""
    k = idx % 2 == 1
    m, g = idx[k], val[idx[k]]
    c = np.where(cls[m] == 1, C[d][1], C[d][-1])
    e = 1 + ni[m] + 2 * s[m]
    lam = c * g * g
    sha = lam // 2 ** e
    root = np.rint(np.sqrt(sha.astype(float))).astype(np.int64)
    assert np.all(root * root == sha) and np.all(sha * 2 ** e == lam)
    lm = np.log(m.astype(float))
    with np.errstate(divide="ignore"):
        A = np.log(lam.astype(float)) - lm / 2
        X = np.log(sha.astype(float)) - lm / 2
    mu = -0.5 - 5 / 6 * math.log(2)
    tops = [10 ** t for t in range(3, 9) if 10 ** t < m[-1]] + [int(m[-1]) + 1]
    prev, out = None, []
    for lo, hi in zip(tops, tops[1:]):
        q = (m >= lo) & (m < hi)
        nz = q & (g != 0)
        r = (float(np.mean(np.log(lm[q]))), float(np.median(A[q])), float(np.median(X[q])),
             float(np.mean(A[nz])), float(np.var(A[nz])))
        if prev:
            t = [(r[i] - prev[i]) / (r[0] - prev[0]) for i in range(1, 5)]
            out.append(f"to {lo}–{hi}: median {t[0]:.2f} and {t[1]:.2f}, mean {t[2]:.2f}, variance {t[3]:.2f}")
        prev = r
    print(f"  odd m, slopes against log log m from decade to decade of the median of log L and of log(#Ш/√m) "
          f"(zeros as −∞), and of the mean and variance of log L where L ≠ 0; predicted −1/2 and −{-mu:.3f}, "
          f"−1/2 and 1:", "; ".join(out), flush=True)
    q = m >= tops[-2]
    cells = []
    for i, t in ((1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (0, 0)):
        n = np.bincount(root[q & (ni[m] == i) & (s[m] == t)], minlength=5)[:5]
        b = next(x for x in n[1:] if x)
        cells.append(f"({i}, {t}) " + " ".join(f"{x / b:.2f}" for x in n))
    print(f"  odd m ≥ {tops[-2]}, the counts of √#Ш = 0, 1, 2, 3, 4 over the count at 1 by (I, s), "
          f"against 1/2, 1, 1, 1, 1 for a flat density at 0 (over the least nonzero value where 1 does not occur):",
          ", ".join(cells), flush=True)


def selmer_classes(pari, d, E, top=4000, per=3):
    """the 2-Selmer rank r₂ + s of ellrank at the first m of each class with I + s = 0"""
    seen = {}
    for m in fundamental_list(pari, d, top):
        ni, sp, _ = prime_data(pari, d, E, m)
        key = ("m", m % 8) if m % 2 else ("4n", m // 4 % 8)
        if ni or sp or len(seen.get(key, [])) >= per:
            continue
        r = pari.ellrank(pari.ellinit(pari.elltwist(E, -m)))
        seen.setdefault(key, []).append(f"{m} [{int(r[0])}, {int(r[1])}, {int(r[2])}] {int(r[1]) + int(r[2])}")
    ranks = {t.split()[-1] for v in seen.values() for t in v}
    print(f"d = {d}: at I + s = 0, ellrank [r₁, r₂, s] and the 2-Selmer rank r₂ + s at the first {per} m of each "
          f"class:", "; ".join(f"{k}: " + ", ".join(v) for k, v in sorted(seen.items())),
          f"— the same Selmer rank at all: {len(ranks) == 1}", flush=True)


def delaunay(p):
    """Delaunay's chance that p divides #Ш at rank 0"""
    return 1 - math.prod(1 - p ** (1 - 2 * j) for j in range(1, 40))


def selmer(d, idx, val, cls, ni, s):
    """#Ш odd by I + s, all odd at I + s = 0 with the least m of each class; p | #Ш at split and inert p"""
    g = val[idx]
    e = 1 + ni[idx] + 2 * s[idx]
    sha = np.where(g != 0, np.where(cls[idx] == 1, C[d][1], C[d][-1]) * g * g // (2 ** e), 0)
    odd = sha % 2 == 1
    j = ni[idx] + s[idx]
    print("  #Ш odd, L = 0 counted even, by I + s:", ", ".join(
        f"{t}: {int(odd[j == t].sum())} of {int((j == t).sum())}" for t in range(6) if (j == t).any()))
    least = {}
    for m in idx[j == 0]:
        least.setdefault((two_class(int(m)), int(cls[m])), int(m))
    print(f"  at I + s = 0 #Ш is odd at {int(odd[j == 0].sum())} of {int((j == 0).sum())}; least m of each class: "
          + ", ".join(f"{k}: {m}" for k, m in sorted(least.items())))
    z0 = (j == 0) & (g != 0)
    vals = np.bincount(v2(sha[z0])) if z0.any() else []
    print(f"  at I + s = 0, L = 0 at {int(((j == 0) & (g == 0)).sum())} of {int((j == 0).sum())}; v₂(#Ш) where L ≠ 0: "
          + ", ".join(f"{t}: {int(c)}" for t, c in enumerate(vals) if c), flush=True)
    i0 = ni[idx] == 0
    print(f"  control, I = 0 alone: #Ш odd at {int(odd[i0].sum())} of {int(i0.sum())}", flush=True)
    top = min(int(idx[-1]), 10 ** 6)
    k = (idx <= top) & (g != 0)
    print(f"  p | #Ш at the {int(k.sum())} twists with L ≠ 0 and m ≤ {top}, against Delaunay's 1 − ∏(1 − p^(1 − 2j)):",
          ", ".join(f"{p} {'split' if legendre(-d, p) == 1 else 'inert'} {np.mean(sha[k] % p == 0):.4f} "
                    f"({delaunay(p):.4f})" for p in (3, 5, 7, 11, 13, 17, 19) if p != d), flush=True)
    cuts = [c for c in (1, 10 ** 4, 10 ** 5, 10 ** 6, 3 * 10 ** 6) if c < idx[-1]] + [int(idx[-1]) + 1]
    for lo, hi in zip(cuts, cuts[1:]):
        k = (idx >= lo) & (idx < hi) & (g != 0)
        print(f"    {lo} ≤ m < {hi}, {int(k.sum())} twists:", ", ".join(
            f"{p} | #Ш at {np.mean(sha[k] % p == 0):.4f}" for p in (3, 5, 7, 13) if p != d), flush=True)


def two_class(m):
    """the class of −m in Q₂^×/□, as the type and a residue"""
    if m % 4 == 3:
        return "m", m % 8
    n = m // 4
    return ("4n", n % 8) if n % 2 else ("8n", (n // 2) % 8)


def local(pari, d, E, ms, pd):
    """BSD's other terms: R = √(dm) Ω(E')/Ω against 2^[8 | m], c₂ = 1, c_d = 2, the odd Tamagawa numbers, torsion"""
    om = E.omega()[0]
    seen, ok, tam, tors = {}, 0, 0, 0
    for m in ms:
        Et = pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(E, -m))))
        assert float(Et.disc()) < 0
        c2, cd = int(pari.elllocalred(Et, 2)[3]), int(pari.elllocalred(Et, d)[3])
        R = float(pari.sqrt(d * m) * Et.omega()[0] / om)
        ok += abs(R - (2 if m % 8 == 0 else 1)) < 1e-12 and c2 == 1 and cd == 2
        seen.setdefault((two_class(m), legendre(-m, d)), (m, c2, cd, round(R, 9)))
        cp = 1
        for p in pari.factor(m)[0]:
            if int(p) > 2:
                cp *= int(pari.elllocalred(Et, p)[3])
        ni, sp = pd[m][0], pd[m][1]
        tam += cp == 2 ** (ni - (m % 8 == 0)) * 4 ** sp
        tors += int(pari.elltors(Et)[0]) == 1
    print(f"  local terms at the {len(ms)} fundamental −m with m ≤ {max(ms)}: R = 2^[8 | m], c₂ = 1 and c_{d} = 2 at "
          f"{ok}; the Tamagawa numbers at odd p | m 2 at inert p, 4 at split p with a_p even and 1 at the rest at "
          f"{tam}; no torsion at {tors}", flush=True)
    for key, (m, c2, cd, R) in sorted(seen.items()):
        print(f"    class {key}: first m = {m}, c₂ = {c2}, c_{d} = {cd}, R = {R:g}")


if __name__ == "__main__":
    main()
