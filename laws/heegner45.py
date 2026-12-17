"""Laws 140–141: congruences between weights at the inert primes 3 and 2.

Notation as in heegner41.py at d = 7, heegner35.py at the inert fields and heegner24.py over Q(i), d = 1: 𝔫 = 𝔭₁⋯𝔭_k,
u one of the 16, 8 or 4 units, k₃ or k₅ the parity, X_j(u) the value of weight 2j + 2 of (134) and heegner44.py, over
Q(i) times the least 2^(s(2j+1)/4) that makes the values at 𝔫 integers. In O/3 = F₉, β⁸ = 1 for β prime to 3, so
β^(2j+9) ≡ β^(2j+1) mod 3 where 3 is inert, at d = 1, 7, 19, 43, 67, 163. There, at every unit and parity,

    (140)  X_(j+4)(u) ≡ ±X_j(u)  mod 3

checked at j = 0 and 1, so 3 ∣ X_j(u) ⟺ 3 ∣ X_(j+4)(u). It fails at j = 2, where 9 ∣ X₆ at every 𝔫, by the floor of
(145) in heegner48.py.

In O/2 = F₄, β³ = 1, so β⁷ ≡ β mod 2 where 2 is inert, at d = 11, 19, 43, 67, 163. With u = ±2^a √−d^b, n and the
floor F₀ = 1 + a + [k₃ ≡ b] + n of (125), and s_u = 3 at u = −1, 7 at the other seven units,

    (141)  v₂(X₃(−u)) ≥ F₀ + s_u,   v₂(X₃(−u)) = F₀ + s_u  ⟺  v₂(X₀(u)) = F₀

So by (125) X₃(−u) is at its floor exactly where Sel₂(E_D/K) = 0: a value at weight 8 detects the 2-Selmer group at
weight 2, as X₁(−u) does at d = 7 in (137). Here F₀ is that of u, and −u has the same a and b. At inert p, E_D has
supersingular reduction, φ_u((p)) = ±p, and the Euler factor N_(p) = (p ∓ 1)² is prime to p.

The script computes X₀, X₁ by twist.py and X₃, X₄, X₅ by fixedpoint.py, all by fixedpoint.py over Q(i), at one prime
below --max and at products of two below --max2, with all choices of conjugates but the first, at each field in turn.
X₁ and X₅ are computed where 3 is inert, X₅ where N𝔫 < --max5.

Controls: (140) mod 9, X_(j+4)(−u) for X_(j+4)(u) (iu over Q(i)), and X₃ for X₄; (141) X₃(u) for X₃(−u), s = 7 at
u = −1, and n dropped from the floor at weight 8.

usage: uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner45.py [--max 1500] [--max2 4000]
       [--max5 2000] [--jobs 4] [--fields 1,7,11,19,43,67,163]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import cypari2
import mpmath

import fixedpoint
import gaussian
import heegner23
import heegner24
import heegner33
import twist
from heegner import CURVES
from heegner41 import neg as neg7
from twist import legtab, v2

FIELDS = (1, 7, 11, 19, 43, 67, 163)
PART = {"1": "i", "i": "1", "1+i": "1−i", "1−i": "1+i"}                      # u ↦ iu over Q(i)
F = FAMS = U = THREE = MAX5 = None


def neg(u):
    if F.d == 1:
        return PART[u]
    return neg7(u) if F.d == 7 else (u[1:] if u.startswith("−") else "−" + u)


def v3(n):
    if n == 0:
        return 99
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def init(d, P, max5=0):
    global F, FAMS, U, THREE, MAX5
    MAX5 = max5
    if d == 1:
        F, U = gaussian.Gauss(), dict(heegner24.UNITS)
        F.d = 1
        FAMS = {(u, par): fam for u, x in U.items() for par, fam in F.family(x, P).items()}
        THREE = {}
        return
    F = twist.Field(d)
    U = heegner33.units16() if d == 7 else dict(heegner23.UNITS)
    FAMS = {(u, k3): F.family(x, P, k3) for u, x in U.items() for k3 in (False, True)}
    THREE = {}
    if d != 7:
        pari = cypari2.Pari()
        _, c4, c6 = CURVES[d]
        THREE = {p: len(pari.polrootsmod(pari(f"x^3 - 27*{c4}*x - 54*{c6}"), p)) == 3 for p in P}


def integral(vals, i):
    """the values at family i times 2^(s(2j+1)/4), with the least s ≥ 0 that makes them all integers"""
    for s in range(4):
        out = {j: v[i] * mpmath.mpf(2) ** (mpmath.mpf(s * (2 * j + 1)) / 4) for j, v in vals.items()}
        if all(abs(x - mpmath.nint(x)) < 1e-8 for x in out.values()):
            return out
    raise AssertionError("no power of 2^(1/4) makes the values integers")


def job(w):
    ps, rs, gens = w
    d = F.d
    names = sorted(U)
    X, c = {}, Counter()
    js = (0, 3, 4) if d % 3 != 1 else (0, 1, 3, 4, 5) if math.prod(ps) < MAX5 else (0, 1, 3, 4)
    if d == 1:
        k3 = sum(p % 8 == 5 for p in ps) % 2 == 1                          # k₅ odd: (i/𝔫) = −1
        fams = [FAMS[u, -1 if k3 else 1] for u in names]
        vals = {j: [abs(x) for x, _ in fixedpoint.gauss_values(F, list(ps), list(rs), fams, j, legtab)] for j in js}
        for i, u in enumerate(names):
            for j, x in integral(vals, i).items():
                m = int(mpmath.nint(x))
                c["err", j] = max(c["err", j], float(abs(x - m)))
                c["big", j] = max(c["big", j], float(x))
                X[j, u] = m
    else:
        k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
        fams = [FAMS[u, k3] for u in names]
        for j in js:
            if j <= 1:
                xs = twist.values(F, list(ps), list(rs), fams, j=j)
            else:
                xs = [abs(x) for x, _ in fixedpoint.twist_values(F, list(ps), list(rs), fams, j, legtab)]
            for u, x in zip(names, xs):
                m = int(mpmath.nint(x))
                c["err", j] = max(c["err", j], float(abs(x - m)))
                c["big", j] = max(c["big", j], float(x))
                X[j, u] = m
    n = sum(THREE.get(p, False) for p in ps)
    for u in names:
        key = d, u, k3
        x0, x3, x4 = X[0, u], X[3, u], X[4, u]
        if d % 3 == 1:                                                     # 3 inert: d ≡ 1 mod 3
            c[key, "140 n"] += 1
            c[key, "140"] += (v3(x0) == 0) == (v3(x4) == 0)
            c[key, "140 at"] += v3(x0) == 0
            c[key, "140 mod 9"] += (x4 - x0) % 9 == 0 or (x4 + x0) % 9 == 0
            c[key, "140 −u"] += (v3(x0) == 0) == (v3(X[4, neg(u)]) == 0)
            c[key, "140 X3"] += (v3(x0) == 0) == (v3(x3) == 0)
            if (5, u) in X:
                x1, x5 = X[1, u], X[5, u]
                c[key, "140 j1 n"] += 1
                c[key, "140 j1"] += (v3(x1) == 0) == (v3(x5) == 0)
                c[key, "140 j1 mod 9"] += (x5 - x1) % 9 == 0 or (x5 + x1) % 9 == 0
                c[key, "140 j1 −u"] += (v3(x1) == 0) == (v3(X[5, neg(u)]) == 0)
        if d not in (1, 7):
            a, b = int("2" in u), int("√−d" in u)
            f0 = 1 + a + (int(k3) == b) + n
            s = 3 if u == "−1" else 7
            y = X[3, neg(u)]
            at0 = x0 != 0 and v2(x0) == f0
            c[key, "141 n"] += 1
            c[key, "141 floor"] += v2(y) >= f0 + s
            c[key, "141"] += (y != 0 and v2(y) == f0 + s) == at0
            c[key, "141 at"] += at0
            c[key, "141 z"] += y == 0
            c[key, "141 same u"] += (x3 != 0 and v2(x3) == f0 + s) == at0
            c[key, "141 s7"] += (y != 0 and v2(y) == f0 + 7) == at0
            c[key, "141 no n"] += (y != 0 and v2(y) == f0 - n + s) == at0                 # n dropped at weight 8
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1500)
    ap.add_argument("--max2", type=int, default=4000)
    ap.add_argument("--max5", type=int, default=2000)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--fields", default=",".join(map(str, FIELDS)))
    args = ap.parse_args()
    top = max(args.max, args.max2 // 5, 3000) + 1
    t = Counter()
    for d in map(int, args.fields.split(",")):
        if d == 1:
            P, conj = {p: v for p, v in gaussian.Gauss().primes(top).items() if p > 3}, heegner24.conj
        else:
            P = {p: v for p, v in twist.Field(d).primes(top).items() if p > 3}
            conj = heegner33.conj if d == 7 else heegner23.conj
        work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
        work += list(twist.products(P, 2, args.max2, conj))
        work.sort(key=lambda w: -math.prod(w[0]))
        c = Counter()
        with multiprocessing.Pool(args.jobs, initializer=init, initargs=(d, P, args.max5)) as pool:
            for r in pool.imap_unordered(job, work, chunksize=1):
                for key, v in r.items():
                    c[key] = max(c[key], v) if key[0] in ("err", "big") else c[key] + v
        init(d, P)
        errs = ", ".join(f"X_{j} within {c['err', j]:.1e} up to {c['big', j]:.1e}" for j in range(6) if c['big', j])
        print(f"# d = {d}: {len(work)} 𝔫; {errs}")
        for u in sorted(U):
            for k3 in (False, True):
                key = d, u, k3
                side = f"d = {d}, u = {u}, k{'₅' if d == 1 else '₃'} {'odd' if k3 else 'even'}"
                if c[key, "140 n"]:
                    print(f"(140) {side}: {c[key, '140']} of {c[key, '140 n']}, 3 ∤ X₀ at {c[key, '140 at']}; "
                          f"controls, mod 9 {c[key, '140 mod 9']}, X₄(−u) {c[key, '140 −u']}, X₃ {c[key, '140 X3']}; "
                          f"X₁, X₅ {c[key, '140 j1']} of {c[key, '140 j1 n']}, controls, mod 9 "
                          f"{c[key, '140 j1 mod 9']}, X₅(−u) {c[key, '140 j1 −u']}")
                if c[key, "141 n"]:
                    print(f"(141) {side}: {c[key, '141']} of {c[key, '141 n']}, bound {c[key, '141 floor']}, X₀ at "
                          f"F₀ {c[key, '141 at']}, zeros {c[key, '141 z']}; controls, X₃(u) {c[key, '141 same u']}, "
                          f"s = 7 {c[key, '141 s7']}, n dropped {c[key, '141 no n']}")
                for name in ("140", "140 n", "140 at", "140 mod 9", "140 −u", "140 X3", "140 j1", "140 j1 n",
                             "140 j1 mod 9", "140 j1 −u", "141", "141 n", "141 floor", "141 at", "141 z", "141 same u",
                             "141 s7", "141 no n"):
                    t[d, name] += c[key, name]
        if t[d, "140 n"]:
            print(f"# (140) d = {d}: X₀, X₄ {t[d, '140']} of {t[d, '140 n']}, 3 ∤ X₀ at {t[d, '140 at']}; controls, "
                  f"mod 9 {t[d, '140 mod 9']}, X₄(−u) {t[d, '140 −u']}, X₃ {t[d, '140 X3']}; X₁, X₅ "
                  f"{t[d, '140 j1']} of {t[d, '140 j1 n']}; controls, mod 9 {t[d, '140 j1 mod 9']}, X₅(−u) "
                  f"{t[d, '140 j1 −u']}")
        if t[d, "141 n"]:
            print(f"# (141) d = {d}: {t[d, '141']} of {t[d, '141 n']}, bound {t[d, '141 floor']}, at F₀ "
                  f"{t[d, '141 at']}, zeros {t[d, '141 z']}; controls, X₃(u) {t[d, '141 same u']}, s = 7 at −1 "
                  f"{t[d, '141 s7']}, n dropped {t[d, '141 no n']}")


if __name__ == "__main__":
    main()
