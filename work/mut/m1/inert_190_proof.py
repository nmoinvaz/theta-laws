"""The finite steps of the proof of (190) at d = 11 and 19, in proofs/inert-190.md.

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

usage: uv run --with numpy --with cypari2 python laws/inert_190_proof.py --d 11 [--q 7] [--step counts]
"""

import argparse
import math
from fractions import Fraction

import cypari2
import numpy as np

from inert_weighted import CURVES, EXPLICIT, counts, genus, gram, isotropic, kohnen, legendre, points, unit_form

AUX = {11: 7, 19: 3}
CONST = {11: {1: 4, -1: 2}, 19: {1: 4, -1: 2}}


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


def step_counts(pari, d, q):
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
        chi_ok = True
        for G, mu, v, _ in (row for row, _ in used):
            det = int(pari.matdet(gram(pari, G)))
            chi_ok &= all(int(pari.kronecker(2 * det, a)) * legendre(a, d) * legendre(a, q) * int(pari.kronecker(q, a))
                          == 1 for a in range(1, N0) if math.gcd(a, N0) == 1)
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


def step_hecke(pari, d):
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


def step_classes(pari, d, top=4000):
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=11, choices=(11, 19))
    ap.add_argument("--q", type=int)
    ap.add_argument("--step", choices=("counts", "hecke", "classes"))
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(6 * 10 ** 9)
    pari.set_real_precision(60)
    if a.step in (None, "counts"):
        step_counts(pari, a.d, a.q or AUX[a.d])
    if a.step in (None, "hecke"):
        step_hecke(pari, a.d)
    if a.step in (None, "classes"):
        step_classes(pari, a.d)


if __name__ == "__main__":
    main()
