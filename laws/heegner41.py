"""Laws 134–135: the twists by S-units at d = 7 at weights 4 and 6, their 2-adic floors and a congruence to weight 2.

Notation as in heegner33.py: K = Q(√−7), 𝔫 = 𝔭₁⋯𝔭_k, u one of the 16 units, k₃ the parity, ε the 2-part of φ_u and
D = u w π_𝔫. For j ≥ 0 let φ_u^(j)((β)) = ε(β) (β/𝔫) β^(2j+1), of conductor 𝔣𝔫, and

    X_j(u) = j! (N𝔣 N𝔫)^((2j+1)/4) |L(φ_u^(j), j + 1)| / (π^(j+1) |η(z₇)|^(2(2j+1))),

so X₀(u) = V_u(𝔫). X₁ and X₂ are integers at every 𝔫 computed. With e = [v_√−7(D) even],

    (134)  v₂(X₁(u)) ≥ k + 2 + e,   v₂(X₂(u)) ≥ k + 3 + e,
           v₂(X₁(u)) = k + 2 + e  ⟺  v₂(X₂(−u)) = k + 3 + e

at all 16 units and both parities, each floor reached in every class. Where ε_u is ramified at both primes over 2,
the nine units 2, ±2√−7, −1, −2, z₇, z̄₇, z₇√−7, −z̄₇√−7, and with f_u of (123),

    (135)  v₂(X₀(u)) = k + f_u  ⟺  v₂(X₁(−u)) = k + 2 + e,

so by (123) v₂(X₁(−u)) = k + 2 + e exactly where Sel₂(E_D/K) = E_D[2]. A zero counts as above the floor.

The script computes X_j by the approximate functional equation with the root number from two cuts, at one prime
below --max and at products of two and three below --max2 and --max3, with all choices of conjugates but the first.

Controls: (134) with 1 − e for e, and X₂(u) for X₂(−u); (135) at the other seven units, and X₁(u) for X₁(−u).

usage: uv run --with numpy --with cypari2 python laws/heegner41.py [--max 10000] [--max2 40000] [--max3 200000]
       [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import heegner33
import twist
from heegner38 import ramified2

F_U = {"1": (0, -1), "−1": (2, 1), "z₇·z̄₇": (2, 1), "−1·z₇·z̄₇": (2, 1), "√−7": (0, 1), "−1·√−7": (0, 1),
       "z₇": (2, 1), "z̄₇": (2, 1), "−1·z₇": (1, 0), "−1·z̄₇": (1, 0), "z₇·√−7": (1, 2), "−1·z̄₇·√−7": (1, 2),
       "−1·z₇·√−7": (0, 1), "z̄₇·√−7": (0, 1), "z₇·z̄₇·√−7": (1, 2), "−1·z₇·z̄₇·√−7": (1, 2)}        # (123), by k₃
F = FAMS = U = BOTH = None


def neg(u):
    if u == "1":
        return "−1"
    if u == "−1":
        return "1"
    return u[3:] if u.startswith("−1·") else "−1·" + u


def v2(n):
    return (n & -n).bit_length() - 1


def init(P):
    global F, FAMS, U, BOTH
    F = twist.Field(7)
    U = heegner33.units16()
    assert sorted(U) == sorted(F_U)
    FAMS = {(u, k3): F.family(x, P, k3) for u, x in U.items() for k3 in (False, True)}
    BOTH = {u for u, x in U.items() if ramified2(F, F.chars[F.unit_char(x, P)]) == [1, 1]}


def job(w):
    ps, rs, gens = w
    k = len(ps)
    k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
    names = sorted(U)
    X, err = {}, Counter()
    for j in (0, 1, 2):
        for u, x in zip(names, twist.values(F, list(ps), list(rs), [FAMS[u, k3] for u in names], j=j)):
            X[j, u] = round(x)
            err[j] = max(err[j], abs(x - round(x)))
            err[j, "big"] = max(err[j, "big"], abs(x))
            err[j, "far"] += abs(x - round(x)) > 0.2
    c = Counter()
    for j in (1, 2):
        c["err", j] = err[j]
        c["err", j, "big"] = err[j, "big"]
        c["far", j] = err[j, "far"]
    for u in names:
        e = int(("√−7" in u) + k3) % 2 == 0
        floor = {0: k + F_U[u][k3], 1: k + 2 + e, 2: k + 3 + e}
        at = {j: X[j, u] != 0 and v2(X[j, u]) == floor[j] for j in (0, 1, 2)}
        key = u, k3
        for j in (1, 2):
            x = X[j, u]
            c[key, j, "z"] += x == 0
            if x:
                c[key, j, "nz"] += 1
                c[key, j, "ok"] += v2(x) >= floor[j]
                c[key, j, "at"] += v2(x) == floor[j]
                c[key, j, "1−e"] += v2(x) >= floor[j] + 1 - 2 * e
        m = neg(u)
        at_m = {j: X[j, m] != 0 and v2(X[j, m]) == {1: k + 2 + e, 2: k + 3 + e}[j] for j in (1, 2)}
        c[key, "134 n"] += 1
        c[key, "134 ok"] += at[1] == at_m[2]
        c[key, "134 same u"] += at[1] == at[2]
        c[key, "135 n"] += 1
        c[key, "135 ok"] += at[0] == at_m[1]
        c[key, "135 same u"] += at[0] == at[1]
        c[key, "0 at"] += at[0]
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=10000)
    ap.add_argument("--max2", type=int, default=40000)
    ap.add_argument("--max3", type=int, default=200000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max, args.max2 // 5, args.max3 // 35, 3000) + 1
    P = {p: v for p, v in twist.Field(7).primes(top).items() if p > 3}
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3)):
        work += list(twist.products(P, k, t, heegner33.conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    c = Counter()
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(P,)) as pool:
        for r in pool.imap_unordered(job, work, chunksize=4):
            for key, v in r.items():
                c[key] = max(c[key], v) if key[0] == "err" else c[key] + v
    init(P)
    print(f"# {len(work)} 𝔫; X₁ within {c['err', 1]:.1e} of an integer up to {c['err', 1, 'big']:.1e}, X₂ within "
          f"{c['err', 2]:.1e} up to {c['err', 2, 'big']:.1e}; farther than 0.2 from an integer, {c['far', 1]} and "
          f"{c['far', 2]}")
    keys = sorted({key[0] for key in c if isinstance(key[0], tuple)}, key=str)
    t = Counter()
    for u, k3 in keys:
        key = u, k3
        e = int(("√−7" in u) + k3) % 2 == 0
        side = f"u = {u}, k₃ {'odd' if k3 else 'even'}, e = {int(e)}"
        print(f"(134) {side}: X₁ {c[key, 1, 'ok']} of {c[key, 1, 'nz']} nonzero, at the floor {c[key, 1, 'at']}, "
              f"zeros {c[key, 1, 'z']}; X₂ {c[key, 2, 'ok']} of {c[key, 2, 'nz']}, at the floor {c[key, 2, 'at']}, "
              f"zeros {c[key, 2, 'z']}; floor of X₁(u) ⟺ floor of X₂(−u) {c[key, '134 ok']} of {c[key, '134 n']}; "
              f"controls, 1 − e {c[key, 1, '1−e']} and {c[key, 2, '1−e']}, X₂(u) {c[key, '134 same u']}")
        if u in BOTH:
            print(f"(135) {side}: floor of X₀(u) ⟺ floor of X₁(−u) {c[key, '135 ok']} of {c[key, '135 n']}, X₀ at "
                  f"the floor {c[key, '0 at']}; control, X₁(u) {c[key, '135 same u']}")
        else:
            t["135 other"] += c[key, "135 ok"]
            t["135 other n"] += c[key, "135 n"]
        for name in ("134 ok", "134 n", "134 same u"):
            t[name] += c[key, name]
        for j in (1, 2):
            for name in ("ok", "nz", "at", "z", "1−e"):
                t[j, name] += c[key, j, name]
        if u in BOTH:
            for name in ("135 ok", "135 n", "135 same u"):
                t[name] += c[key, name]
        t["classes"] += 1
        t["classes at 1"] += c[key, 1, "at"] > 0
        t["classes at 2"] += c[key, 2, "at"] > 0
    print(f"# (134): X₁ {t[1, 'ok']} of {t[1, 'nz']} nonzero, {t[1, 'at']} at the floor, {t[1, 'z']} zeros; X₂ "
          f"{t[2, 'ok']} of {t[2, 'nz']}, {t[2, 'at']} at the floor, {t[2, 'z']} zeros; the floor reached in "
          f"{t['classes at 1']} and {t['classes at 2']} of {t['classes']} classes; equivalence {t['134 ok']} of "
          f"{t['134 n']}; controls, 1 − e {t[1, '1−e']} and {t[2, '1−e']}, X₂(u) for X₂(−u) {t['134 same u']}")
    print(f"# (135): {t['135 ok']} of {t['135 n']} at the nine units; controls, the other seven {t['135 other']} of "
          f"{t['135 other n']}, X₁(u) for X₁(−u) {t['135 same u']}")


if __name__ == "__main__":
    main()
