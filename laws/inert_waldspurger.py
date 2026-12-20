"""The twists of the curve of conductor 121 at every imaginary discriminant, by Waldspurger's theorem, and why no
ternary forms give them.

E = 121b1, y² + y = x³ − x² − 7x + 10, with complex multiplication by Q(√−11) and rank 1; Ω is its real period.
Let g₊ and g₋ span the forms in Kohnen's plus space of S_{3/2}(Γ₀(484)) with T(p²) eigenvalue a_p(E), supported on
the m with (−m/11) = 1 and −1. For every fundamental −m < 0 with 11 ∤ m it checks

    √(11m) L(E^(−m), 1) / (2Ω) = 2 g₊(m)²  if (−m/11) = 1,     g₋(m)²  if (−m/11) = −1,

the twists by −4 and ±8 included. Control: the formula of the other class.

It then looks for these forms among the ternary theta series of level dividing 4·11³, as Tunnell's and (45)'s forms
are: it finds every positive ternary form of that level, by its own or its dual's discriminant up to N^{3/2}/2,
and the combinations of their theta series with the T(p²) eigenvalues a_p(E) at p = 3 and 5. There are none.
Control: the same search at level 128 finds Tunnell's forms for y² = x³ − x.

usage: uv run --with cypari2 --with numpy python laws/inert_waldspurger.py
"""

import math
import multiprocessing as mp_
import os
import sys
from collections import defaultdict

import cypari2
import numpy as np

TOP = 600
CURVES = {121: "ellinit([0,-1,1,-7,10])", 32: "ellinit([0,0,0,-1,0])"}
SEARCH = ((128, 32, 40), (5324, 121, 1100))
PS = (3, 5)


def kohnen_forms(pari, top):
    """g₊ and g₋ to q^top, primitive integral, keyed by the class (−m/11) of their support"""
    E = pari(CURVES[121])
    mf = pari.mfinit([484, pari("3/2")], 1)
    K = pari.matid(pari.mfdim(mf))
    for p in (3, 5, 7, 13):
        K = K * pari.matker((pari.mfheckemat(mf, p * p) - pari.ellap(E, p)) * K)
    V = pari.mfcoefs(mf, top) * K
    forms = {}
    for cls in (1, -1):
        off = [m for m in range(1, top + 1)
               if not (m % 4 in (0, 3) and (m % 11 == 0 or int(pari.kronecker(-m, 11)) == cls))]
        ker = pari.matker(pari.matrix(len(off), len(K), [V[m, j] for m in off for j in range(len(K))]))
        assert len(ker) == 1
        g = [sum(int(V[m, j]) * ker[0][j] for j in range(len(K))) for m in range(top + 1)]
        c = math.gcd(*[int(x) for x in g])
        forms[cls] = [int(x) // c for x in g]
    return forms


def waldspurger(pari):
    E = pari(CURVES[121])
    omega = E.omega()[0]
    forms = kohnen_forms(pari, TOP)
    ok, ctl, n, nz = 0, 0, 0, 0
    for m in range(3, TOP + 1):
        if m % 11 == 0 or not pari.isfundamental(-m):
            continue
        Et = pari.ellinit(pari.elltwist(E, -m))
        lhs = pari("ellL1")(Et) * pari.sqrt(11 * m) / (2 * omega) if pari.ellrootno(Et) == 1 else 0
        cls = int(pari.kronecker(-m, 11))
        want = {1: 2 * forms[1][m] ** 2, -1: forms[-1][m] ** 2}
        n += 1
        ok += abs(float(lhs) - want[cls]) < 1e-12 * max(1, want[cls])
        if abs(float(lhs)) > 1e-12:
            nz += 1
            ctl += abs(float(lhs) - want[-cls]) < 1e-12 * max(1, want[-cls])
        if m in (4, 8, 20, 24, 40, 52):
            print(f"  m = {m}: (−m/11) = {cls:+d}, √(11m) L/(2Ω) = {float(lhs):.12f}, "
                  f"g₊ = {forms[1][m]}, g₋ = {forms[-1][m]}")
    print(f"Waldspurger at level 484: {ok}/{n} fundamental −m ≥ −{TOP}, 11 ∤ m; "
          f"control, the other class: {ctl} of the {nz} nonzero")
    print("  g₊:", [(m, forms[1][m]) for m in range(1, 60) if forms[1][m]])
    print("  g₋:", [(m, forms[-1][m]) for m in range(1, 60) if forms[-1][m]])


def reduced(delta):
    """Gram matrices of the Eisenstein-reduced ternary forms ax²+by²+cz²+ryz+sxz+txy of discriminant delta"""
    out = []
    amax = int(round((delta / 2) ** (1 / 3))) + 1
    for a in range(1, amax + 1):
        for b in range(a, int(math.sqrt(delta / (2 * a))) + 2):
            r = np.arange(-b, b + 1)
            for t in range(-a, a + 1):
                den = 4 * a * b - t * t
                if den <= 0:
                    continue
                for s in range(-a, a + 1):
                    num = delta - r * s * t + a * r * r + b * s * s
                    good = (num % den == 0) & (num // den >= b)
                    for rr, c in zip(r[good].tolist(), (num[good] // den).tolist()):
                        out.append([2 * a, t, s, t, 2 * b, rr, s, rr, 2 * c])
    return out


def thetas(job):
    level, delta, top = job
    try:
        pari = cypari2.Pari()
        pari.allocatemem(2 * 10**9)

        def even(G):
            return all(pari.denominator(G[i, j]) == 1 for i in range(3) for j in range(3)) and \
                all(int(G[i, i]) % 2 == 0 for i in range(3))

        res = {}
        for g in reduced(delta):
            M = pari.matrix(3, 3, g)
            if pari.qfsign(M)[0] != 3:
                continue
            for G in (M, level * pari.matsolve(M, pari.matid(3))):
                if not even(G) or not even(level * pari.matsolve(G, pari.matid(3))):
                    continue
                core = int(pari.core(int(pari.matdet(G)) // 2))
                rep = tuple([1] + [2 * int(x) for x in pari.qfrep(G, top, 1)])
                res[rep] = core
        return res
    except cypari2.PariError as e:
        raise RuntimeError(str(e))


def ternary(pari, pool, level, cond, sturm):
    E = pari(CURVES[cond])
    top = max(PS) ** 2 * sturm
    bound = level ** 1.5 / 2 + 1
    ds = sorted({2 ** i * 11 ** j for i in range(30) for j in range(6) if 2 ** i * 11 ** j <= bound}, reverse=True)
    allres = {}
    for res in pool.imap_unordered(thetas, [(level, d, top) for d in ds]):
        allres.update(res)
    groups = defaultdict(list)
    for rep, core in allres.items():
        groups[core].append(rep)
    found = 0
    for core, reps in sorted(groups.items()):
        th = np.array(reps, dtype=object).T
        rows = []
        for p in PS:
            ap = int(pari.ellap(E, p))
            for n in range(1, sturm + 1):
                v = th[p * p * n] + (int(pari.kronecker(core, p)) * int(pari.kronecker(-n, p)) - ap) * th[n]
                if n % (p * p) == 0:
                    v = v + p * th[n // (p * p)]
                rows.append(v)
        ker = pari.matker(pari.matrix(len(rows), len(reps), [int(x) for r in rows for x in r]))
        dim = 0
        if len(ker):
            C = pari.matrix(sturm, len(reps), [int(x) for n in range(1, sturm + 1) for x in th[n]]) * ker
            dim = int(pari.matrank(C))
        found += dim
        print(f"  level {level}, discriminants of square class {core}: {len(reps)} theta series, "
              f"cusp forms with the eigenvalues of {cond}: {dim}")
    return found


def main():
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10**9)
    waldspurger(pari)
    with mp_.get_context("spawn").Pool(min(9, os.cpu_count() or 1)) as pool:
        for level, cond, sturm in SEARCH:
            found = ternary(pari, pool, level, cond, sturm)
            name = "control, y² = x³ − x" if cond == 32 else "E"
            print(f"ternary forms of level dividing {level} ({name}): {found} eigenforms", flush=True)
    sys.stdout.flush()


if __name__ == "__main__":
    main()
