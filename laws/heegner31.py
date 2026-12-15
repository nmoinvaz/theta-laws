"""Laws 120–121: the twists of y² = x³ − x over Q(i) by u π_𝔫, through their (1 + i)-Selmer matrix.

With L, c_ij, s_i, V_u and k₅ as in heegner24.py, let m_i = [(i/𝔭_i) = −1] and α_i = [((1 − i)/𝔭_i) = −1]. The
Selmer matrix S_u over F₂, with one more column than rows, is

    S_u = [L + diag s | s]                         u = i, 1 + i, 1 − i
    S_1 = [L | m]                                  u = 1, k₅ odd
    S_1 = [L | m] with the row [m | Σ α_i] added   u = 1, k₅ even, a symmetric (k + 1) × (k + 1) matrix

and σ = k + 1 − rank S_u. Then

    (120) u = 1, k₅ even:   v₂(V_1) ≥ k + 1,  with equality  ⟺  σ = 1
    (121) every u:          v₂(V_u) ≥ k + f_u + ⌊σ/2⌋

with f_u = 1 at u = 1 ± i and at u = 1, k₅ even, and f_u = 0 at u = i and at u = 1, k₅ odd. At every other u and k₅,
σ = 1 is the condition of (108) and (109); at u = i it holds at k₅ even too, and never at k₅ = 0.

The kernel of S_u is the (1 + i)-Selmer group of the twist in coordinates on λ_1, …, λ_k and one unit: u for u ≠ 1, i
for u = 1. The script checks this at every 𝔫. It builds the Selmer group from the local conditions: d square mod 𝔭_i
where 𝔭_i ∤ d, D/d square where 𝔭_i | d, with D = u π_𝔫, and d in the image of x ↦ x mod squares on y² = x³ − D²x over
Q₂(i), found by a search for points.

Values are computed as in heegner24.py, over the same 𝔫, with 2^(t/4) at u = 1, i and k₅ even of t = 3 and 0.
Controls: for (120), the corner 0 in place of Σ α_i, and rank L = k − 1; for (121), the corank of L + diag s at one
power of 2 each, and σ − 1 in place of ⌊σ/2⌋.

usage: uv run --with numpy --with cypari2 python laws/heegner31.py [--max 50000] [--max2 50000] [--max3 300000]
       [--max4 3000000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter

import gaussian
import heegner24 as H
import twist
from gaussian import leg
from twist import rank2, v2

T4 = {**H.T4, ("i", 1): 0, ("1", 1): 3}
F = {"1+i": 1, "1−i": 1, "i": 0}

G = None
FAMS = None


def init(P):
    global G, FAMS
    G = gaussian.Gauss()
    FAMS = {}
    for u in H.UNITS:
        for sgn, fam in G.family(H.UNITS[u], P).items():
            FAMS[u, sgn] = fam


def job(w):
    ps, rs, gens = w
    sgn = -1 if sum(p % 8 == 5 for p in ps) % 2 else 1
    keys = sorted(key for key in FAMS if key[1] == sgn)
    xs = gaussian.values(G, list(ps), list(rs), [FAMS[key] for key in keys])
    ys = [x * 2 ** (T4[key] / 4) for key, x in zip(keys, xs)]
    return ps, rs, gens, {key[0]: round(y) for key, y in zip(keys, ys)}, max(abs(y - round(y)) for y in ys)


def gm(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def unit_classes():
    """coordinates of (Z[i]/8)* in O*/O*² of Q₂(i): a unit is a square iff it is one mod (1 + i)⁵"""
    us = [(a, b) for a in range(8) for b in range(8) if (a + b) % 2]
    red = {(x % 8, y % 8) for x, y in (gm(u, u) for u in us)}
    red |= {(x % 8, y % 8) for x, y in (gm(h, (5, 4)) for h in red)}        # 5 + 4i ≡ 1 + (1 + i)⁵ mod 8
    basis, span = [], {(1, 0)}
    for u in us:
        if u not in {(x % 8, y % 8) for x, y in (gm(s, h) for s in span for h in red)}:
            basis.append(u)
            span |= {(x % 8, y % 8) for x, y in (gm(s, u) for s in span)}
    coord = {}
    for e in itertools.product((0, 1), repeat=3):
        g = (1, 0)
        for bit, b in zip(e, basis):
            g = gm(g, b) if bit else g
        for h in red:
            x = gm(g, h)
            coord[x[0] % 8, x[1] % 8] = e[0] << 1 | e[1] << 2 | e[2] << 3
    assert len(basis) == 3 and len(coord) == 32
    return basis, coord


BASIS, COORD = unit_classes()


def cls(z):
    """the class of z in K₂*/K₂*² as 4 bits: the valuation at 1 + i mod 2, then the unit"""
    a, b = z
    v = 0
    while (a - b) % 2 == 0:
        a, b, v = (a + b) // 2, (b - a) // 2, v + 1
    return v % 2 | COORD[a % 8, b % 8]


def image(c, R=12, T=7):
    """the image of y² = x³ − D²x over Q₂(i) in K₂*/K₂*², for D of class c, from points x = r/(1 + i)^t"""
    D = (1, 1) if c & 1 else (1, 0)
    for j in range(3):
        D = gm(D, BASIS[j]) if c >> (j + 1) & 1 else D
    D2 = gm(D, D)
    W = {0, cls(D)}
    pw = [(1, 0)]
    for _ in range(2 * T):
        pw.append(gm(pw[-1], (1, 1)))
    for t in range(T):
        for r in itertools.product(range(-R, R + 1), repeat=2):
            if r == (0, 0):
                continue
            r3 = gm(gm(r, r), r)
            y = gm(gm(D2, r), pw[2 * t])
            f = (r3[0] - y[0], r3[1] - y[1])
            if f != (0, 0) and cls(f) ^ (t & 1) == 0:
                W.add(cls(r) ^ (t & 1))
    assert len(W) == 4 and all(a ^ b in W for a in W for b in W), (c, W)
    return [f for f in range(1, 16) if all(bin(f & x).count("1") % 2 == 0 for x in W)]


ANN = None


def local_selmer(ps, rs, gens, u, c, s, m, t):
    """dim of the (1 + i)-Selmer group in ⟨i, 1 + i, λ_j⟩ from the local conditions"""
    k = len(ps)
    D = cls(H.UNITS[u])
    for g in gens:
        D ^= cls(g)
    cols = [cls(g) for g in gens] + [cls((0, 1)), cls((1, 1))]
    rows = []
    for i in range(k):
        row = [c[i][j] for j in range(k)] + [m[i], t[i]]
        row[i] = (sum(c[i]) + s[i]) % 2
        rows.append(row)
    for f in ANN[D]:
        rows.append([bin(f & x).count("1") % 2 for x in cols])
    return k + 2 - rank2(rows)


def matrices(ps, rs, gens, u):
    k = len(ps)
    a, b = H.UNITS[u]
    c = [[int(leg(gens[j][0] + gens[j][1] * rs[i], ps[i]) == -1) if i != j else 0 for j in range(k)] for i in range(k)]
    s = [int(leg(a + b * r, p) == -1) for p, r in zip(ps, rs)]
    m = [int(leg(r, p) == -1) for p, r in zip(ps, rs)]
    t = [int(leg(1 + r, p) == -1) for p, r in zip(ps, rs)]
    al = [int(leg(1 - r, p) == -1) for p, r in zip(ps, rs)]
    Ls = [[(sum(c[i]) + s[i]) % 2 if i == j else c[i][j] for j in range(k)] for i in range(k)]
    if u != "1":
        S = [row + [x] for row, x in zip(Ls, s)]
    else:
        S = [row + [x] for row, x in zip(Ls, m)]
    even = sum(m) % 2 == 0
    if u == "1" and even:
        S0 = S + [m + [0]]
        S = S + [m + [sum(al) % 2]]
    else:
        S0 = None
    return c, s, m, t, Ls, S, S0


def main():
    global ANN
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=50000)
    ap.add_argument("--max2", type=int, default=50000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--max4", type=int, default=3000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    ANN = {c: image(c) for c in range(16)}
    top = max(args.max, args.max2 // 5, args.max3 // 65, args.max4 // 1105, 3000) + 1
    P = gaussian.Gauss().primes(top)
    init(P)
    conds = {key: c for key, (t, c) in FAMS.items()}
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, top_k in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(twist.products(P, k, top_k, H.conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(P,)) as pool:
        rows = pool.map(job, work, chunksize=8)
    print(f"# K = Q(i): {len(rows)} 𝔫, one prime below {args.max:,}, two, three and four below {args.max2:,}, "
          f"{args.max3:,}, {args.max4:,}, all conjugates but the first; values within "
          f"{max(r[4] for r in rows):.1e} of an integer; conductors 2^c, c = "
          + ", ".join(f"{u} {'even' if sg == 1 else 'odd'} {c}" for (u, sg), c in sorted(conds.items())))
    c = Counter()
    for ps, rs, gens, vals, _ in rows:
        k = len(ps)
        k5 = sum(p % 8 == 5 for p in ps)
        for u, V in vals.items():
            cm, s, m, t, Ls, S, S0 = matrices(ps, rs, gens, u)
            sigma = k + 1 - rank2(S)
            c["selmer", local_selmer(ps, rs, gens, u, cm, s, m, t) == sigma] += 1
            f = F.get(u, 1 - k5 % 2)
            z = V == 0
            e = 99 if z else v2(V) - k - f
            key = (u, k5 % 2)
            c[key, "N"] += 1
            c[key, "bound"] += e >= sigma // 2
            c[key, "ctl corank"] += e >= k - rank2(Ls)
            c[key, "ctl sigma-1"] += e >= sigma - 1
            if sigma >= 2:
                c[key, "high"] += 1
                c[key, "high eq"] += e == sigma // 2
                c[key, "high z"] += z
            if u == "1" and k5 % 2 == 0:
                def good(x):
                    return (not z and e >= 0 and (e == 0) == x) or (z and not x)
                c["120", k, "n"] += 1
                c["120", k, "ok"] += good(sigma == 1)
                c["120", k, "eq"] += e == 0
                c["120", k, "zero"] += z
                c["120", k, "k5=0"] += k5 == 0
                c["120 ctl corner"] += good(k + 1 - rank2(S0) == 1)
                c["120 ctl L"] += good(rank2(Ls) == k - 1)
                c["120 N"] += 1
            if u == "i" and k5 % 2 == 0:
                c["i even", "n"] += 1
                c["i even", "ok"] += (not z and e >= 0 and (e == 0) == (rank2(Ls) == k)) or (z and rank2(Ls) < k)
                c["i even", "eq"] += e == 0
                c["i even", "eq k5=0"] += e == 0 and k5 == 0
    print(f"# the kernel of S_u is the local (1 + i)-Selmer group at {c['selmer', True]} of "
          f"{c['selmer', True] + c['selmer', False]} values")
    ks = sorted({x[1] for x in c if len(x) == 3 and x[0] == "120" and x[2] == "n"})
    print("(120) u = 1, k₅ even, v₂ ≥ k + 1, equality ⟺ σ = 1: " + "; ".join(
        f"{k}: {c['120', k, 'ok']} of {c['120', k, 'n']}, at the floor {c['120', k, 'eq']}, zeros "
        f"{c['120', k, 'zero']}, k₅ = 0 at {c['120', k, 'k5=0']}" for k in ks)
        + f"; controls, corner 0 {c['120 ctl corner']}, rank L = k − 1 {c['120 ctl L']} of {c['120 N']}")
    print(f"(109) at u = i, k₅ even, v₂ ≥ k, equality ⟺ det(L + diag s) = 1: {c['i even', 'ok']} of "
          f"{c['i even', 'n']}, at the floor {c['i even', 'eq']}, of them at k₅ = 0 {c['i even', 'eq k5=0']}")
    for u in H.UNITS:
        for par in (0, 1):
            key = (u, par)
            print(f"(121) u = {u}, k₅ {'odd' if par else 'even'}, v₂ ≥ k + {F.get(u, 1 - par)} + ⌊σ/2⌋: "
                  f"{c[key, 'bound']} of {c[key, 'N']}; at σ ≥ 2 attained at {c[key, 'high eq']} of "
                  f"{c[key, 'high']}, zeros {c[key, 'high z']}; controls, corank of L + diag s "
                  f"{c[key, 'ctl corank']}, σ − 1 {c[key, 'ctl sigma-1']}")


if __name__ == "__main__":
    main()
