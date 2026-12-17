"""Law 155: the floors of (77)–(80) over Q(√−2) at every weight from 2 to 2 TOP + 2.

With O = Z[√−2], 𝔫, k₁, k₃, u, ε, the matrices R_s and R̂_z, and f = k₁ + ⌊k₃/2⌋ as in heegner18.py, let

    X_j(u) = j! (2^c N𝔫)^((2j+1)/4) |L(φ_u^(j), j + 1)| / (π^(j+1) (√2 |η(√−2)|²)^(2j+1))

with φ_u^(j)((β)) = ε(β) (β/𝔫) β^(2j+1) and (√−2)^c 𝔫 its conductor, so X₀ = V_u. With δ = 0 at (78) and 1 at (79)
and (80), let

    F_j = 20⌊j/8⌋ + (0, 2, 8, 8, 10, 12, 17, 18)_(j mod 8) at (77),   v₂(j!) at (78), u = 1,
          j + v₂(j!) at (78), u = −1,   ⌈5j/2⌉ + [j odd] at (79),   ⌈5j/2⌉ at (80),

and let E be the j where equality is claimed: all j at (78), j ≢ 2 mod 8 at (77), and even j at (79) and (80). Then

    (155)  v₂(X_j(u)) ≥ f + δ + F_j at every j,  with equality at every j in E  ⟺  the determinant of (77)–(80) is 1

with X_j ≠ 0 where it holds. So a value is at its floor at one weight of E exactly where it is at all of them, and the
Rédei matrix of weight 2 decides it. Off E the floor is not decided by the matrix.

The script computes X_j by fixedpoint.py, at one prime below --max and at products of two and three below --max2 and
--max3, with all choices of conjugates but the first, for j ≤ --top, with more terms and digits past 15. --reuse
takes earlier rows of the same values.

Controls: equality at every j at (77), (79) and (80); the matrices of the controls of heegner18.py, R_0 at (77) and
(78), and R_β at (79) and (80).

usage: uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner52.py [--max 3000] [--max2 2000]
       [--max3 4000] [--top 15] [--jobs 4] [--reuse PKL] [--dump PKL | --load PKL]
"""

import argparse
import math
import multiprocessing
import pickle
from collections import Counter

import cypari2
import mpmath

import fixedpoint
import heegner18 as H
from twist import legtab, v2

TOP = 15
DPS = 120


def vfact(j):
    return sum(j // 2 ** i for i in range(1, j.bit_length() + 1))


LAWS = {
    "(77)": dict(units=("sqrt-2", "-sqrt-2"), k3odd=0, delta=0),
    "(78)": dict(units=("1", "-1"), k3odd=1, delta=0),
    "(79)": dict(units=("sqrt-2", "-sqrt-2"), k3odd=1, delta=1),
    "(80)": dict(units=("1", "-1"), k3odd=0, delta=1),
}


def F(law, u, j):
    if law == "(77)":
        return 20 * (j // 8) + (0, 2, 8, 8, 10, 12, 17, 18)[j % 8]
    if law == "(78)":
        return vfact(j) + (j if u == "-1" else 0)
    if law == "(79)":
        return (5 * j + 1) // 2 + j % 2
    return (5 * j + 1) // 2


def matrix(law, u, bs, control=False):
    if law in ("(77)", "(78)"):
        return H.redei(bs, (lambda P: 0) if control else (lambda P: P["beta"]))
    if law == "(79)":
        return H.redei(bs, (lambda P: P["beta"]) if control else (lambda P: P["alpha"] + P["beta"]))
    if control:
        return H.redei(bs, lambda P: P["beta"])
    return H.bordered(bs, int(u == "-1"))


def init(top):
    global TOP, DPS
    TOP = top
    fixedpoint.S, DPS = (640, 120) if top <= 15 else (1100, 220)
    H.init()


def job(w):
    ps, rs, gens = w
    k3 = sum(p % 8 == 3 for p in ps)
    S = H.series(k3 % 2 == 0)
    fams = [S[u] for u in H.U]
    vals = {j: [abs(x) for x, _ in fixedpoint.sqrt2_values(list(ps), list(rs), fams, j, legtab, DPS)]
            for j in range(TOP + 1)}
    out = []
    for i, u in enumerate(H.U):
        X = {j: vals[j][i] for j in vals}
        n = {j: int(mpmath.nint(x)) for j, x in X.items()}
        err = max(float(abs(X[j] - n[j])) for j in X)
        out.append((ps, rs, gens, u, k3 % 2, n, err))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    ap.add_argument("--max2", type=int, default=2000)
    ap.add_argument("--max3", type=int, default=4000)
    ap.add_argument("--top", type=int, default=15)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--reuse")
    ap.add_argument("--dump")
    ap.add_argument("--load")
    a = ap.parse_args()
    top = a.top
    P = H.split(cypari2.Pari(), max(a.max, 3001))
    work = [((p,), (P[p][0],), ((P[p][1], P[p][2]),)) for p in P if p < a.max]
    work += list(H.products(P, 2, a.max2)) + list(H.products(P, 3, a.max3))
    if a.load:
        rows = pickle.load(open(a.load, "rb"))
    else:
        old = {}
        if a.reuse:
            for r in pickle.load(open(a.reuse, "rb")):
                if len(r[5]) >= top + 1:
                    old.setdefault((r[0], r[1]), []).append((*r[:5], {j: r[5][j] for j in range(top + 1)}, r[6]))
        rows = [r for w in work if (w[0], w[1]) in old for r in old[w[0], w[1]]]
        todo = sorted((w for w in work if (w[0], w[1]) not in old), key=lambda w: -math.prod(w[0]))
        with multiprocessing.Pool(a.jobs, initializer=init, initargs=(top,)) as pool:
            rows += [r for out in pool.imap_unordered(job, todo, chunksize=1) for r in out]
        if a.dump:
            pickle.dump(rows, open(a.dump, "wb"))
    keep = {(w[0], w[1]) for w in work}
    rows = [r for r in rows if (r[0], r[1]) in keep]
    nn = {(r[0], r[1]) for r in rows}
    by_k = Counter(len(p) for p, _ in nn)
    big = max(max(r[5].values()) for r in rows)
    print(f"# K = Q(√−2): {len(nn)} 𝔫, {by_k[1]} one prime below {a.max:,}, {by_k[2]} two below {a.max2:,}, "
          f"{by_k[3]} three below {a.max3:,}, all conjugates but the first; weights 2 to {2 * top + 2}; "
          f"values within {max(r[6] for r in rows):.1e} of an integer up to {float(big):.1e}")
    J = range(top + 1)
    for law, L in LAWS.items():
        for u in L["units"]:
            got = []
            for ps, rs, gens, uu, k3odd, X, err in rows:
                if uu == u and k3odd == L["k3odd"]:
                    bs = [H.bits(p, r, x, y) for p, r, (x, y) in zip(ps, rs, gens)]
                    k1 = sum(P["one"] for P in bs)
                    f = k1 + (len(ps) - k1) // 2 + L["delta"]
                    got.append(([v2(X[j]) - f if X[j] else None for j in J], H.det(matrix(law, u, bs)) % 2,
                                H.det(matrix(law, u, bs, control=True)) % 2))
            fl = [F(law, u, j) for j in J]
            check = {"(77)": [j for j in J if j % 8 != 2], "(78)": list(J)}.get(law, range(0, top + 1, 2))
            c = Counter()
            for e, d, dc in got:
                c["floor"] += all(x is None or x >= fl[j] for j, x in enumerate(e))
                at = [x == fl[j] for j, x in enumerate(e)]
                if all(at[j] for j in check):
                    c["at all"] += 1
                    c["eq"] += d == 1
                    c["ctl"] += dc == 1
                elif not any(at[j] for j in check):
                    c["at none"] += 1
                    c["eq"] += d == 0
                    c["ctl"] += dc == 0
                    c["zero"] += None in e
                c["every j"] += (all(at) and d == 1) or (not any(at) and d == 0)
                if d == 1 and law in ("(79)", "(80)") and None not in e:
                    c["odd const"] += len({e[j] - fl[j] for j in J if j % 2}) == 1
                    c["odd n"] += 1
            reach = sum(any(e[j] == fl[j] for e, _, _ in got) for j in J)
            word = {"(77)": "every j ≢ 2 mod 8", "(78)": "every j"}.get(law, "every even j")
            line = (f"(155) {law} u = {u}: floor {c['floor']} of {len(got)}; at it at {word} {c['at all']}, at none "
                    f"{c['at none']} ({c['zero']} with a zero), mixed {len(got) - c['at all'] - c['at none']}; "
                    f"= det {c['eq']} of {len(got)}; floor reached at {reach} of {top + 1} j; "
                    f"control, the matrix of heegner18.py's control {c['ctl']} of {len(got)}")
            if law != "(78)":
                line += f", at every j {c['every j']} of {len(got)}"
            if law in ("(79)", "(80)"):
                line += f"; with det 1, the same excess at every odd j at {c['odd const']} of {c['odd n']}"
            print(line)

if __name__ == "__main__":
    main()
