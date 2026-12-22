"""The finite steps of the proof of (190) at d = 11, 19 and 43, in proofs/inert-190.md.

(190) at d has two parts: a combination of the weighted counts S_Q(q m) over the classes Q is a form g± of
Kohnen's plus space of weight 3/2 and level 4d², and √(dm) L(E^(−m), 1)/Ω = c± g±(m)². The steps:

  counts   Lemma 1 puts S_Q(q m) in M_3/2(Γ0(N₀), χ), N₀ the level of L₀ = {x : μ_Q(x) ≡ 0 mod d} ∩ qZ³. This
           checks χ = 1 at every residue mod N₀, and that the combination equals g± at every m up to the Sturm bound
           of Γ0(N₀), so everywhere.
  hecke    the part of S_3/2(4d²) where T(p²) = a_p(E) at the primes p ≤ P, and the part of M_2(2d²) where T(p) =
           a_p(E) at those p: only f(z) and f(2z), so by the Shimura lift every form in the first part has
           T(p²) = a_p(E) at every p ∤ 2d. g± and g±|U(4) lie in it, the second checked to the Sturm bound of
           Γ0(16d²).
  classes  by Waldspurger's Corollaire 2, √m L(E^(−m), 1)/g(m)² is constant on each class of m at 2 and d, with
           g = g± at squarefree m and g±|U(4) at m = 4n. One m in each of the 16 classes, with the left side exact
           from modular symbols, gives the constant.

At d = 43 the plus space of level 4d² = 7396 is out of reach of PARI's mfinit (step mftime), so counts proves that
the combination is a form of level N₀ with T(9) = a₃ and T(25) = a₅ to the Sturm bound of N₀, and hecke does the
weight 2 side only. The level reduction from N₀ to 4d² is not proved at 43.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_190_proof.py --d 11 [--q 7]
       [--step counts|hecke|classes|mftime]
"""

import argparse
import math
import resource
import time
from fractions import Fraction

import cypari2
import numpy as np

from inert_weighted import (CURVES, EXPLICIT, counts, genus, genus_forms, gram, hecke, isotropic, kohnen,
                            legendre, on_class, points, unit_form)

AUX = {11: 7, 19: 3, 43: 7}
CONST = {11: {1: 4, -1: 2}, 19: {1: 4, -1: 2}, 43: {1: 4, -1: 8}}
HECKE_P = {43: (3, 5)}

COMBOS = {
    43: {
        1: [
            ([[112, -28, -20], [-28, 136, 48], [-20, 48, 194]], (26, 15, 23), (1, 0, 0), Fraction(1, 2)),
            ([[106, -42, -26], [-42, 114, 46], [-26, 46, 266]], (20, 1, 17), (0, 0, 1), Fraction(-1, 1)),
            ([[106, -36, -48], [-36, 168, 52], [-48, 52, 184]], (20, 7, 38), (0, 1, 0), Fraction(-1, 2)),
            ([[104, -28, -16], [-28, 120, 44], [-16, 44, 234]], (18, 15, 27), (1, 0, 3), Fraction(1, 2)),
            ([[98, -38, -4], [-38, 106, -16], [-4, -16, 288]], (12, 5, 39), (1, 0, 0), Fraction(-1, 2)),
            ([[98, -8, -6], [-8, 120, 4], [-6, 4, 218]], (12, 35, 37), (1, 0, 0), Fraction(1, 1)),
            ([[82, -32, -20], [-32, 88, 12], [-20, 12, 416]], (39, 11, 23), (1, 0, 2), Fraction(-1, 2)),
            ([[80, -36, -20], [-36, 128, 52], [-20, 52, 306]], (37, 7, 23), (1, 0, 4), Fraction(-1, 2)),
            ([[50, -16, -24], [-16, 184, -68], [-24, -68, 328]], (7, 27, 19), (1, 1, 6), Fraction(-1, 2)),
            ([[48, -8, -12], [-8, 202, 88], [-12, 88, 304]], (5, 35, 31), (1, 0, 4), Fraction(1, 2)),
            ([[42, -18, -20], [-18, 106, -16], [-20, -16, 632]], (42, 25, 23), (1, 0, 0), Fraction(-1, 1)),
            ([[42, -14, -20], [-14, 234, 64], [-20, 64, 288]], (42, 29, 23), (1, 0, 0), Fraction(1, 2)),
            ([[34, -8, -6], [-8, 184, 52], [-6, 52, 426]], (34, 35, 37), (1, 0, 1), Fraction(1, 1)),
            ([[26, -2, -10], [-2, 106, 14], [-10, 14, 930]], (26, 41, 33), (1, 0, 4), Fraction(-1, 2)),
            ([[26, -6, -12], [-6, 266, 16], [-12, 16, 376]], (26, 37, 31), (0, 1, 0), Fraction(-1, 1)),
            ([[18, -6, -8], [-6, 346, 60], [-8, 60, 424]], (18, 37, 35), (1, 1, 3), Fraction(1, 2)),
            ([[8, -4, 0], [-4, 346, -86], [0, -86, 946]], (8, 39, 0), (1, 1, 1), Fraction(-1, 2)),
        ],
        -1: [
            ([[144, -44, -60], [-44, 152, 4], [-60, 4, 154]], (15, 42, 26), (0, 0, 1), Fraction(-1, 2)),
            ([[138, -32, -58], [-32, 152, -4], [-58, -4, 154]], (9, 11, 28), (0, 0, 1), Fraction(1, 4)),
            ([[138, -58, -8], [-58, 154, -44], [-8, -44, 160]], (9, 28, 35), (0, 1, 0), Fraction(1, 4)),
            ([[122, -30, -16], [-30, 154, -44], [-16, -44, 160]], (36, 13, 27), (0, 1, 0), Fraction(1, 2)),
            ([[122, -16, -42], [-16, 160, 76], [-42, 76, 178]], (36, 27, 1), (1, 1, 5), Fraction(1, 4)),
            ([[96, -32, -36], [-32, 154, -74], [-36, -74, 250]], (10, 11, 7), (0, 1, 0), Fraction(1, 4)),
            ([[96, -32, -4], [-32, 154, -56], [-4, -56, 208]], (10, 11, 39), (0, 1, 0), Fraction(1, 4)),
            ([[90, -10, -42], [-10, 154, 62], [-42, 62, 226]], (4, 33, 1), (0, 1, 0), Fraction(1, 4)),
            ([[90, -10, -12], [-10, 154, -56], [-12, -56, 208]], (4, 33, 31), (0, 1, 0), Fraction(-1, 2)),
            ([[74, -34, -26], [-34, 90, -2], [-26, -2, 474]], (31, 9, 17), (1, 3, 4), Fraction(1, 4)),
            ([[74, -10, -16], [-10, 178, 44], [-16, 44, 208]], (31, 33, 27), (1, 1, 2), Fraction(1, 4)),
            ([[74, -2, -16], [-2, 186, -60], [-16, -60, 208]], (31, 41, 27), (1, 1, 2), Fraction(-1, 4)),
            ([[64, -28, -12], [-28, 66, 16], [-12, 16, 744]], (21, 15, 31), (1, 0, 1), Fraction(-1, 2)),
            ([[64, -16, -28], [-16, 90, -36], [-28, -36, 496]], (21, 27, 15), (1, 0, 1), Fraction(-1, 2)),
            ([[64, -24, -12], [-24, 138, 26], [-12, 26, 314]], (21, 19, 31), (1, 1, 0), Fraction(-1, 4)),
            ([[64, -24, -4], [-24, 138, -20], [-4, -20, 312]], (21, 19, 39), (1, 1, 0), Fraction(1, 2)),
            ([[58, -8, -14], [-8, 96, -4], [-14, -4, 466]], (15, 35, 29), (1, 3, 1), Fraction(-1, 2)),
            ([[58, -26, -18], [-26, 154, 14], [-18, 14, 314]], (15, 17, 25), (0, 1, 0), Fraction(-1, 4)),
            ([[58, -26, -10], [-26, 154, 46], [-10, 46, 322]], (15, 17, 33), (0, 1, 0), Fraction(-1, 4)),
            ([[58, -12, -6], [-12, 216, -64], [-6, -64, 226]], (15, 31, 37), (1, 0, 2), Fraction(1, 2)),
            ([[56, -12, -16], [-12, 64, 28], [-16, 28, 754]], (13, 31, 27), (1, 0, 0), Fraction(1, 4)),
            ([[56, -16, -12], [-16, 66, 28], [-12, 28, 752]], (13, 27, 31), (1, 0, 0), Fraction(1, 4)),
            ([[40, -16, -12], [-16, 58, 22], [-12, 22, 1242]], (40, 27, 31), (1, 1, 6), Fraction(-1, 4)),
            ([[40, -8, -12], [-8, 122, 54], [-12, 54, 554]], (40, 35, 31), (1, 1, 1), Fraction(1, 4)),
            ([[40, -4, -8], [-4, 138, 18], [-8, 18, 466]], (40, 39, 35), (1, 0, 1), Fraction(-1, 2)),
            ([[24, -4, -4], [-4, 58, -28], [-4, -28, 1864]], (24, 39, 39), (1, 1, 5), Fraction(1, 4)),
            ([[24, -4, -4], [-4, 144, -28], [-4, -28, 746]], (24, 39, 39), (1, 0, 4), Fraction(-1, 2)),
            ([[24, -8, -4], [-8, 146, 30], [-4, 30, 746]], (24, 35, 39), (1, 0, 4), Fraction(-1, 4)),
            ([[16, -4, -4], [-4, 130, 44], [-4, 44, 1248]], (16, 39, 39), (1, 1, 4), Fraction(1, 4)),
            ([[16, -4, -8], [-4, 216, -84], [-8, -84, 778]], (16, 39, 35), (1, 1, 0), Fraction(1, 4)),
            ([[10, -2, -2], [-2, 138, -34], [-2, -34, 1858]], (10, 41, 41), (1, 0, 2), Fraction(-1, 4)),
            ([[10, -4, -4], [-4, 208, 36], [-4, 36, 1240]], (10, 39, 39), (1, 1, 0), Fraction(1, 2)),
            ([[10, -2, -4], [-2, 482, 104], [-4, 104, 552]], (10, 41, 39), (1, 1, 5), Fraction(1, 4)),
        ],
    },
}


def peak_mb():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024


def done(name, t0):
    print(f"  [{name}: {time.time() - t0:.0f} s, peak memory {peak_mb()} MB]", flush=True)


def jacobi(a, n):
    """(a/n) for odd n > 0"""
    a, r = a % n, 1
    while a:
        while a % 2 == 0:
            a //= 2
            r *= -1 if n % 8 in (3, 5) else 1
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0



def level(pari, G):
    """least N with N G⁻¹ integral and even on the diagonal"""
    inv = gram(pari, G) ** -1
    den = int(pari.denominator(inv))
    return next(N for N in range(den, 100 * den, den) if all(int(N * inv[i, i]) % 2 == 0 for i in range(3)))


def sublattice(pari, G, mu, d, q):
    """Gram matrix of {x : μ·x ≡ 0 mod d} ∩ qZ³"""
    k = next(i for i in range(3) if mu[i] % d)
    gens = [[q * d if i == j else 0 for j in range(3)] for i in range(3)]
    for j in range(3):
        if j != k:
            v = [0, 0, 0]
            v[j], v[k] = q, (-mu[j] * pow(mu[k], -1, d) * q) % (q * d)
            gens.append(v)
    B = pari.mathnf(pari.matrix(3, len(gens), [gens[c][r] for r in range(3) for c in range(len(gens))]))
    G0 = pari.mattranspose(B) * gram(pari, G) * B
    return [[int(G0[i, j]) for j in range(3)] for i in range(3)]


def sturm(N):
    """(3/2)/12 times the index of Γ0(N)"""
    index = N * math.prod(Fraction(p + 1, p) for p in range(2, N + 1) if N % p == 0 and all(p % j for j in range(2, p)))
    return int(Fraction(3, 2) / 12 * index)


def solved(pari, d, q):
    """the combination of the classes of level 4d² that gives g± at the auxiliary prime q, from the first counts"""
    cl = genus(pari, d)
    t0 = 6 * len(cl) + 40
    data = []
    for G in cl:
        mu, v = unit_form(G, d), isotropic(G, q)
        S = counts(points(pari, G, q * t0), G, d, mu, q, v, t0)
        if S.any():
            data.append((G, mu, v, S))
    g = kohnen(pari, d, CURVES[d], t0)
    print(f"  {len(cl)} classes, {len(data)} with nonzero counts to m = {t0}", flush=True)
    out = {}
    for cls in (1, -1):
        A = pari.matrix(t0, len(data) + 1, [int(row[3][m]) for m in range(1, t0 + 1)
                                            for row in data + [(None, None, None, g[cls])]])
        ker = pari.matker(A)
        sol = next(ker[j] for j in range(len(ker)) if ker[j][len(data)] != 0)
        coef = [Fraction(str(-sol[i] / sol[len(data)])) for i in range(len(data))]
        out[cls] = [(G, mu, v, c) for (G, mu, v, _), c in zip(data, coef) if c]
    return out


def fixed_g(d, q, rows, X, direct=None, pari=None):
    """the combination rows of (G, μ, v, c) of the counts S(qm), m ≤ X, from the split counts of inert_sha.py; with
    direct = M, also whether each form's split counts equal its direct counts to m = M"""
    from inert_sha import arrange, fast_counts
    den = math.lcm(*[c.denominator for *_, c in rows])
    total, first, same = np.zeros(X + 1, dtype=np.int64), None, True
    for G, mu, v, c in rows:
        S = fast_counts(*arrange(G, mu, v, d, q), d, q, X)
        if direct:
            ref = counts(points(pari, G, q * direct), G, d, mu, q, v, direct)
            same &= all(int(S[n]) == int(ref[n]) for n in range(direct + 1))
        first = S.copy() * den if first is None else first
        total += S * int(c * den)
    assert np.all(total % den == 0) and np.all(first % den == 0)
    return total // den, first // den, same


def character_trivial(pari, G_list, N0, d, q):
    """(2 det A / δ)(δ/d)(δ/q)(q/δ) = 1 at every δ prime to N₀, for each determinant among the forms"""
    ok = True
    for det in {int(pari.matdet(gram(pari, G))) for G in G_list}:
        ok &= all(jacobi(2 * det, a) * legendre(a, d) * legendre(a, q) * jacobi(q, a) == 1
                  for a in range(1, N0) if math.gcd(a, N0) == 1)
    return ok


def step_counts_fixed(pari, d, q):
    t0 = time.time()
    E = pari.ellinit(CURVES[d])
    Et = pari.ellinit(pari.elltwist(E, -q))
    lq = float(pari.ellL1(Et)) if int(pari.ellrootno(Et)) == 1 else 0.0
    print(f"counts: d = {d}, auxiliary prime q = {q}, L(E^(−{q}), 1) = {lq:.6f}", flush=True)
    assert lq > 1e-6 and q % 4 == 3
    top1 = 1000
    t1 = time.time()
    _, _, ref, _ = genus_forms(pari, d, q, top1)
    print(f"  g± of inert_weighted.py to m = {top1}, from all the classes of the genus: {time.time() - t1:.0f} s",
          flush=True)
    for cls in (1, -1):
        rows = COMBOS[d][cls]
        g1, _, _ = fixed_g(d, q, rows, top1)
        same = all(int(g1[m]) == int(ref[cls][m]) for m in range(top1 + 1))
        assert same
        N0 = math.lcm(*[level(pari, sublattice(pari, G, mu, d, q)) for G, mu, v, _ in rows])
        chi = character_trivial(pari, [G for G, *_ in rows], N0, d, q)
        assert chi
        top = sturm(N0) + 1
        ps = HECKE_P[d]
        X = max(p * p for p in ps) * top
        g, first, direct = fixed_g(d, q, rows, X, 300, pari)
        assert direct
        assert not any(g[n] for n in range(1, X + 1) if not on_class(n, d, cls))
        res = {}
        for p in ps:
            ap, lim = int(pari.ellap(E, p)), X // (p * p)
            assert lim > top - 1
            ok = all(h == ap * int(g[n]) for n, h in enumerate(hecke(g, p, lim)))
            bad_c = hecke(g + first, p, top)
            bad_c = all(h == ap * int(g[n] + first[n]) for n, h in enumerate(bad_c))
            bad_a = all(h == (ap + 2) * int(g[n]) for n, h in enumerate(hecke(g, p, top)))
            assert ok and not bad_c and not bad_a
            res[p] = (lim, bad_c, bad_a)
        print(f"  class {cls:+d}: g = combination of {len(rows)} classes, equal to g± of inert_weighted.py to m = "
              f"{top1}: {same}; each form's split counts equal its direct counts to m = 300: {direct}; N₀ = {N0} = "
              f"{pari.factor(N0)}; character trivial at every residue: {chi}; supported on the class to m = {X}",
              flush=True)
        print("    T(p²) g = a_p g to m = " + ", ".join(f"{lim} at p = {p}" for p, (lim, *_) in res.items())
              + f", past the Sturm bound {sturm(N0)}; controls, one coefficient +1 and a_p + 2, hold at "
              + ", ".join(f"p = {p}: {b}, {a}" for p, (_, b, a) in res.items()), flush=True)
        print(f"    coefficients {[str(c) for *_, c in rows]}", flush=True)
    done("counts", t0)


def step_counts(pari, d, q):
    if d in COMBOS and q == AUX[d]:
        return step_counts_fixed(pari, d, q)
    t0 = time.time()
    E = pari.ellinit(CURVES[d])
    Et = pari.ellinit(pari.elltwist(E, -q))
    lq = float(pari.ellL1(Et)) if int(pari.ellrootno(Et)) == 1 else 0.0
    print(f"counts: d = {d}, auxiliary prime q = {q}, L(E^(−{q}), 1) = {lq:.6f}", flush=True)
    assert lq > 1e-6 and q % 4 == 3
    if d in EXPLICIT and EXPLICIT[d]["q"] == q:
        print("  the forms of inert-2.md", flush=True)
        combos = EXPLICIT[d]["forms"]
    else:
        combos = solved(pari, d, q)
    for cls in (1, -1):
        used = [((G, mu, v, None), c) for G, mu, v, c in combos[cls]]
        N0 = math.lcm(*[level(pari, sublattice(pari, G, mu, d, q)) for (G, mu, v, _), _ in used])
        chi_ok = character_trivial(pari, [G for (G, *_), _ in used], N0, d, q)
        top = sturm(N0) + 1
        total = np.zeros(top + 1, dtype=object)
        for (G, mu, v, _), c in used:
            S = counts(points(pari, G, q * top), G, d, mu, q, v, top)
            total = total + np.array([c * int(x) for x in S], dtype=object)
        gt = kohnen(pari, d, CURVES[d], top)[cls]
        same = all(total[m] == int(gt[m]) for m in range(top + 1))
        print(f"  class {cls:+d}: g = combination of {len(used)} classes; N₀ = {N0} = {pari.factor(N0)}; character "
              f"trivial at every residue: {chi_ok}; equal to g at every m ≤ {top}, past the Sturm bound "
              f"{sturm(N0)}: {same}", flush=True)
        print(f"    coefficients {[str(c) for _, c in used]}", flush=True)
    done("counts", t0)


def step_hecke_weight2(pari, d):
    t0 = time.time()
    E = pari.ellinit(CURVES[d])
    full = pari.mfinit([2 * d * d, 2], 4)
    dim = int(pari.mfdim(full))
    print(f"hecke: M_{2}({2 * d * d}), Eisenstein series included, has dimension {dim}", flush=True)
    W, bad, used = pari.matid(dim), pari.matid(dim), []
    for p in HECKE_P[d]:
        T = pari.mfheckemat(full, p)
        ap = pari.ellap(E, p)
        W = W * pari.matker((T - ap) * W)
        bad = bad * pari.matker((T - (ap + 2)) * bad)
        used.append(p)
        print(f"  T(p) = a_p(E) at p in {used}: dimension {len(W)}; with a_p + 2: dimension {len(bad)}", flush=True)
    top = sturm(2 * d * d)
    V = pari.mfcoefs(full, top) * W
    an = pari.ellan(E, top)
    cols = [[int(an[n - 1]) if n else 0 for n in range(top + 1)],
            [int(an[n // 2 - 1]) if n % 2 == 0 and n else 0 for n in range(top + 1)]]
    both = pari.matrix(top + 1, 2, [cols[j][n] for n in range(top + 1) for j in range(2)])
    span = int(pari.matrank(pari.concat(V, both)))
    assert len(W) == 2 and len(bad) != 2 and span == 2
    print(f"  f(z) and f(2z) lie in that part, to m = {top}, past the Sturm bound of Γ0({2 * d * d}): rank {span}, "
          f"so it is their span, on which T(p) = a_p(E) at every p ∤ {2 * d}", flush=True)
    print(f"  S_3/2({4 * d * d}): not done. PARI's mfinit([{4 * d * d}, 3/2], 1) is out of reach, see step mftime; "
          f"g± in S_3/2({4 * d * d}) is not proved", flush=True)
    done("hecke, weight 2", t0)


def step_mftime(pari, ds):
    """mfinit([4d², 3/2], 1) at small d, and the time and memory it would take at 4·43²"""
    pts = []
    for d in ds:
        t0 = time.time()
        mf = pari.mfinit([4 * d * d, pari("3/2")], 1)
        dim, t1 = int(pari.mfdim(mf)), time.time() - t0
        t0 = time.time()
        pari.mfheckemat(mf, 9)
        pts.append((d, dim, t1, peak_mb()))
        print(f"mftime: mfinit([{4 * d * d}, 3/2], 1): dimension {dim}, {t1:.0f} s, peak memory so far {peak_mb()} MB; "
              f"T(9): {time.time() - t0:.0f} s", flush=True)
    (_, d0, t0_, m0), (_, d1, t1_, m1) = pts[-2], pts[-1]
    e_t, e_m = math.log(t1_ / t0_) / math.log(d1 / d0), math.log(m1 / m0) / math.log(d1 / d0)
    dim43 = d1 * (4 * 43 * 43 * (1 + 1 / 43)) / (4 * ds[-1] ** 2 * (1 + 1 / ds[-1]))
    print(f"  exponents in the dimension from the last two points: time {e_t:.2f}, memory {e_m:.2f}; at 4·43² "
          f"(dimension about {dim43:.0f}): about {t1_ * (dim43 / d1) ** e_t / 3600:.1f} h and "
          f"{m1 * (dim43 / d1) ** e_m / 1024:.0f} GB", flush=True)


def step_hecke(pari, d):
    if d in COMBOS:
        return step_hecke_weight2(pari, d)
    t0 = time.time()
    E = pari.ellinit(CURVES[d])
    mf = pari.mfinit([4 * d * d, pari("3/2")], 1)
    full = pari.mfinit([2 * d * d, 2], 4)
    dim = int(pari.mfdim(mf))
    K, W, used = pari.matid(dim), pari.matid(int(pari.mfdim(full))), []
    for p in (p for p in range(3, 200) if pari.isprime(p) and p != d):
        ap = pari.ellap(E, p)
        used.append(p)
        K = K * pari.matker((pari.mfheckemat(mf, p * p) - ap) * K)
        W = W * pari.matker((pari.mfheckemat(full, p) - ap) * W)
        if p >= 13 and len(W) == 2:
            break
    print(f"hecke: S_3/2({4 * d * d}) has dimension {dim}; T(p²) = a_p(E) at p in {used}: dimension {len(K)}; "
          f"M_2({2 * d * d}), Eisenstein series included, where T(p) = a_p(E) at those p: dimension {len(W)}, "
          f"so only f(z) and f(2z)", flush=True)
    top4 = sturm(16 * d * d) + 1
    g = kohnen(pari, d, CURVES[d], 4 * top4)
    V = pari.mfcoefs(mf, 4 * top4) * K
    for cls in (1, -1):
        for name, vec, n in (("g", [int(x) for x in g[cls]], 4 * top4), ("g|U(4)", [int(g[cls][4 * j]) for j in
                                                                                  range(top4 + 1)], top4)):
            Vs = pari.matrix(n + 1, len(K), [V[m, j] for m in range(n + 1) for j in range(len(K))])
            col = pari.matrix(n + 1, 1, vec[:n + 1])
            ok = int(pari.matrank(pari.concat(Vs, col))) == len(K)
            print(f"  {name} of class {cls:+d}, to m = {n}, in that part: {ok}", flush=True)
    done("hecke", t0)


def step_classes(pari, d, top=4000):
    t0 = time.time()
    E = pari.ellinit(CURVES[d])
    M, xm = pari.msfromell(E, -1)
    om = E.omega()
    tau = om[1] / om[0]
    gap = abs(tau - (d - pari.sqrt(-d)) / (2 * d))

    def symbol(D):
        n = -D
        return sum(int(pari.kronecker(D, a)) * Fraction(str(pari.mseval(M, xm, pari(f"[{a}/{n}, oo]"))))
                   for a in range(1, n) if math.gcd(a, n) == 1)

    scale = set()
    for D in (-3, -4, -7, -8, -15, -20, -23, -24):
        if D % d == 0:
            continue
        Et = pari.ellinit(pari.elltwist(E, D))
        L = pari.ellL1(Et) if int(pari.ellrootno(Et)) == 1 else 0
        sD = symbol(D)
        if sD:
            scale.add(round(float(L * pari.sqrt(-D) / (sD * pari.imag(om[1]))), 12))
    print(f"classes: ω₂/ω₁ − (d − √−d)/(2d) = {float(gap):.1e}; L(E^(D), 1) √|D| / (s(D) Im ω₂) = {scale}", flush=True)
    assert len(scale) == 1 and gap < 1e-30
    k = Fraction(next(iter(scale))).limit_denominator(100)
    if d in COMBOS:
        g = {cls: fixed_g(d, AUX[d], COMBOS[d][cls], top)[0] for cls in (1, -1)}
    else:
        g = kohnen(pari, d, CURVES[d], top)

    def two_class(m):
        n, kind = (m, "n") if m % 4 == 3 else (m // 4, "4n")
        return (kind, n % 8) if n % 2 else (kind, 2 * ((n // 2) % 8))

    found = {}
    for m in range(3, top + 1):
        if m % d == 0 or not pari.isfundamental(-m):
            continue
        cls = legendre(-m, d)
        key = (two_class(m), cls)
        if key in found or g[cls][m] == 0:
            continue
        lhs = -k * symbol(-m) / 2
        if lhs:
            found[key] = (m, lhs, int(g[cls][m]), lhs / int(g[cls][m]) ** 2)
    good = 0
    for key, (m, lhs, gm, c) in sorted(found.items()):
        good += c == CONST[d][key[1]]
        print(f"  class {key}: m = {m}, √(dm) L/Ω = {lhs}, g(m) = {gm}, constant {c}", flush=True)
    print(f"  {len(found)} classes, the constant c± of (190) at {good}", flush=True)
    assert len(found) == 16 and good == 16
    wrong = {1: CONST[d][1] * 2, -1: CONST[d][-1] * 2}
    assert not any(c == wrong[key[1]] for key, (_, _, _, c) in found.items())
    print("  control, c± doubled: at 0 of the 16", flush=True)
    done("classes", t0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=11, choices=(11, 19, 43))
    ap.add_argument("--q", type=int)
    ap.add_argument("--step", choices=("counts", "hecke", "classes", "mftime"))
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10 ** 9)
    pari.set_real_precision(60)
    if a.step == "mftime":
        step_mftime(pari, (11, 19, 23))
    if a.step in (None, "counts"):
        step_counts(pari, a.d, a.q or AUX[a.d])
    if a.step in (None, "hecke"):
        step_hecke(pari, a.d)
    if a.step in (None, "classes"):
        step_classes(pari, a.d)


if __name__ == "__main__":
    main()
