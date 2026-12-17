"""Law 137: the 2-adic congruences between weights 2 to 10 of the twists by S-units at d = 7.

Notation as in heegner41.py: K = Q(√−7), 𝔫 = 𝔭₁⋯𝔭_k, u one of the 16 units, D = u w π_𝔫, X_j(u) at weight 2j + 2,
f_u of (123) and e = [v_√−7(D) even]. Let F_0 = k + f_u and F_j = k + j + 1 + e for j ≥ 1, and

    δ_j(u) = v₂(X_j(u)) − F_j,

with δ = ∞ at a zero. Let 𝔮 run over the primes z₇, z̄₇ over 2 where ε_u is unramified, so where E_D has good
reduction, N_𝔮 = #Ẽ_D(F_𝔮) = 3 − a_𝔮 with φ_u(𝔮) = a_𝔮 z₇ or a_𝔮 z̄₇, and m the number of 𝔮 with N_𝔮 = 4. Then for
0 ≤ j < j' ≤ 4, with b = v₂(j' − j) + 1 and u' = (−1)^(j'−j) u,

    (137)  δ_j(u) ≥ 0,   min(δ_j'(u'), b) = min(δ_j(u) + [j = 0] m, b)

at all 16 units and both parities, and each F_j is reached in every class. So X_j'(u')/2^F_j' ≡ ±2^[j=0]m X_j(u)/2^F_j
mod 2^b, with 2^m = Π N_𝔮/2: Kummer congruences mod 2^b, as β^(2j+1) ≡ β^(2j'+1) mod 2^b up to the sign character
mod 4, with the Euler factor at weight 2. It contains the floors and the link of (134), and (135), where m = 0.

The script computes X_j by twist.py for j ≤ 2 and by fixedpoint.py for j = 3, 4, at one prime below --max and at
products of two below --max2, with all choices of conjugates but the first.

Controls: one bit more, b + 1; without m; and u for u' where j' − j is odd.

usage: uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner43.py [--max 3000] [--max2 10000]
       [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import mpmath

import fixedpoint
import heegner33
import twist
from heegner38 import ramified2
from heegner41 import F_U, neg, v2
from twist import leg, legtab

GEN = [(0, 1), (1, -1)]                                                  # z₇ and z̄₇ as a + b z₇
JS = (0, 1, 2, 3, 4)
INF = 99
F = FAMS = U = GOOD = None


def init(P):
    global F, FAMS, U, GOOD
    F = twist.Field(7)
    U = heegner33.units16()
    FAMS = {(u, k3): F.family(x, P, k3) for u, x in U.items() for k3 in (False, True)}
    GOOD = {u: [i for i, r in enumerate(ramified2(F, F.chars[F.unit_char(x, P)])) if r == 0] for u, x in U.items()}


def trace(fam, ps, rs, g):
    """a_𝔮 at 𝔮 = (g): the sign of φ_u(𝔮) on the generator g, whose trace is 1"""
    T, ex, e = fam
    a, b = g
    v = T[a % 8, b % 8] * (F.legd[(a + 4 * b) % 7] if e else 1)
    for p, r in zip(ps, rs):
        v *= leg(a + b * r, p)
    return int(v)


def bits(n):
    return (n & -n).bit_length()                                         # v₂(n) + 1


def job(w):
    ps, rs, gens = w
    k = len(ps)
    k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
    names = sorted(U)
    fams = [FAMS[u, k3] for u in names]
    X, c = {}, Counter()
    for j in JS:
        if j <= 2:
            xs = twist.values(F, list(ps), list(rs), fams, j=j)
        else:
            xs = [abs(x) for x, _ in fixedpoint.twist_values(F, list(ps), list(rs), fams, j, legtab)]
        for u, x in zip(names, xs):
            n = int(mpmath.nint(x))
            c["err", j] = max(c["err", j], float(abs(x - n)))
            c["big", j] = max(c["big", j], float(x))
            X[j, u] = n
    for u in names:
        e = int(("√−7" in u) + k3) % 2 == 0
        m = sum(trace(FAMS[u, k3], ps, rs, GEN[i]) == -1 for i in GOOD[u])
        floor = {j: k + F_U[u][k3] if j == 0 else k + j + 1 + e for j in JS}
        key = u, k3
        for j in JS:
            x = X[j, u]
            if x:
                c[key, j, "nz"] += 1
                c[key, j, "ok"] += v2(x) >= floor[j]
                c[key, j, "at"] += v2(x) == floor[j]
            else:
                c[key, j, "z"] += 1
        c[key, "m", m] += 1
        for j in JS:
            for j2 in JS:
                if j2 <= j:
                    continue
                b = bits(j2 - j)
                u2 = neg(u) if (j2 - j) % 2 else u
                d1 = v2(X[j, u]) - floor[j] if X[j, u] else INF
                d2 = v2(X[j2, u2]) - floor[j2] if X[j2, u2] else INF
                d2s = v2(X[j2, u]) - floor[j2] if X[j2, u] else INF
                mm = m if j == 0 else 0
                c[key, j, j2, "n"] += 1
                c[key, j, j2, "ok"] += min(d2, b) == min(d1 + mm, b)
                c[key, j, j2, "b+1"] += min(d2, b + 1) == min(d1 + mm, b + 1)
                c[key, j, j2, "no m"] += min(d2, b) == min(d1, b)
                c[key, j, j2, "same u"] += min(d2s, b) == min(d1 + mm, b)
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    ap.add_argument("--max2", type=int, default=10000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max, args.max2 // 5, 3000) + 1
    P = {p: v for p, v in twist.Field(7).primes(top).items() if p > 3}
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    work += list(twist.products(P, 2, args.max2, heegner33.conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    c = Counter()
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(P,)) as pool:
        for r in pool.imap_unordered(job, work, chunksize=1):
            for key, v in r.items():
                c[key] = max(c[key], v) if key[0] in ("err", "big") else c[key] + v
    init(P)
    errs = ", ".join(f"X_{j} within {c['err', j]:.1e} up to {c['big', j]:.1e}" for j in JS)
    print(f"# {len(work)} 𝔫; {errs}")
    t = Counter()
    for u in sorted(U):
        for k3 in (False, True):
            key = u, k3
            good = "".join(["z₇", "z̄₇"][i] for i in GOOD[u]) or "none"
            fl = "; ".join(f"X_{j} {c[key, j, 'ok']} of {c[key, j, 'nz']} at the floor {c[key, j, 'at']}, zeros "
                           f"{c[key, j, 'z']}" for j in JS[1:])
            links = ", ".join(f"({j},{j2}) {c[key, j, j2, 'ok']}" for j in JS for j2 in JS if j2 > j)
            ms = ", ".join(f"m = {m}: {c[key, 'm', m]}" for m in (0, 1, 2) if c[key, "m", m])
            print(f"u = {u}, k₃ {'odd' if k3 else 'even'}, good primes {good}, {ms}: floors {fl}; links of "
                  f"{c[key, 0, 1, 'n']}: {links}")
            for j in JS:
                for name in ("ok", "nz", "at", "z"):
                    t[j, name] += c[key, j, name]
                t[j, "classes at"] += c[key, j, "at"] > 0
                for j2 in JS:
                    if j2 > j:
                        for name in ("n", "ok", "b+1", "no m", "same u"):
                            t[j, j2, name] += c[key, j, j2, name]
            for m in (1, 2):
                t["m > 0"] += c[key, "m", m]
            t["values"] += c[key, 0, 1, "n"]
    fl = "; ".join(f"X_{j} {t[j, 'ok']} of {t[j, 'nz']} nonzero, {t[j, 'at']} at the floor, reached in "
                   f"{t[j, 'classes at']} of 32 classes, {t[j, 'z']} zeros" for j in JS[1:])
    print(f"# (137) floors: {fl}")
    for j in JS:
        for j2 in JS:
            if j2 > j:
                odd = f", u for u' {t[j, j2, 'same u']}" if (j2 - j) % 2 else ""
                nom = f", without m {t[j, j2, 'no m']}" if j == 0 else ""
                b = bits(j2 - j)
                print(f"# (137) weights {2 * j + 2} and {2 * j2 + 2}, {b} bit{'s' if b > 1 else ''}: "
                      f"{t[j, j2, 'ok']} of {t[j, j2, 'n']}; controls, one bit more {t[j, j2, 'b+1']}{nom}{odd}")
    print(f"# m > 0 at {t['m > 0']} of {t['values']} values")


if __name__ == "__main__":
    main()
