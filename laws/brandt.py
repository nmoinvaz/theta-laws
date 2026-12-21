"""Law (211): the transform e of (202), at the lattices L of (209), is a function on a finite graph whose edges are
the p-isogenies, with one Hecke matrix B(p) at each split prime p.

The cyclic lattices of index p^e are the vertices at depth e of the p-isogeny tree, Z² its root, and L ⊃ L′ with
[L : L′] = p an edge. Let e(L) be the raw value, e(L) − e(L_0) of (209) plus e(L_0). Then, with a sign s_e = ±1 at
each depth, the values s·e at the p + 1 neighbours of a vertex v, its p children and its parent, depend only on
s·e(v):

    (211) {s·e(w) : w ~ v} = B(p)_(s·e(v))   as multisets, at every vertex v of depth ≥ 1

with B(p) a matrix over the values whose rows sum to p + 1. Across primes: at n = pq, the values at the q + 1
lattices L_p ∩ L_q inside one L_p of index p are the row of B(q) at e(L_p), up to a sign at each n. The eigenvalues
of B(p) are p + 1 and Hecke eigenvalues a_p of newforms, the forms of (203) and (209) and one more on the vector
odd in the value, whose sign at each p the sign s fixes. Where e(L_0) ≠ 0 the values are that eigenvector, and
the sum over the lattices of index n fixes the sign at every n:

    Σ_{[Z² : L] = n} e(L) = a_n(g)·e(L_0),   g = 27a, the g below with a_5 = 4 and a_3 = 2, and 49a

at even ψ over Q(√−3) and Q(i), on the θ line at odd b over Q(√−2), and at d = 7; elsewhere both sides are 0.
Over Q(√−3) e(L_0) = 2/3, and over Q(i) e(L_0) = χ_8(n): the signed level sets there are forms, with the Eisenstein
series χ_8(n)·σ_1(n) that the basis of (210) lacks. On the θ line over Q(√−2), e(L_0) at a prime p is 2 at p ≡ 3
mod 8 and at p = x² + 32y², else −2, which no character of p gives.


    Q(√−3):  values −1, 0, 1 at odd ψ, B(p) = ((p + 1 − a)/3)·J + a·I, a = a_p(27a); at even ψ e = 2/3 − e_odd²
    Q(i), Q(√−2):  values −c, 0, c, rows (α, β, γ), (β/2, δ, β/2), (γ, β, α), masses 1, 2, 1:
             δ = (p + 1 + μ)/2,  β = (p + 1 − μ)/2,  α, γ = (p + 1 + μ ± 2λ)/4,  μ = a_p(64a),  λ = ±a_p(g)
             g the newform of level 256 with CM by K, rational: a_5 = ±4 over Q(i), a_3 = ±2 over Q(√−2)
    d = 7:  values −1, 1, rows ((p + 1 + λ)/2, (p + 1 − λ)/2) and its reverse, λ = ±a_p(49a)
    the inert d:  the supersingular j mod d with the sign of e; eigenvalues a_p at level d, ±u of the CM form of level
             d², 4p = u² + d·t², and at d = 43 and 67 others of level d², not computed here

Checks: every split p with p² < TOP_TREE at every depth with p^e < TOP_TREE, every line and every b; e(pL′) = e(L′)
with the signs; B(p) in the closed forms above; B(p)·B(q) = B(q)·B(p); every eigenvalue but p + 1 within 2√p, and
among ±a_p of the newforms of LEVELS; at every n = pq < TOP_PAIR, every b, the rows of B(q) and B(p) at the
lattices of index pq; the sum at every n < TOP_PAIR built from split primes and at the prime powers.

Control: at the deepest depth, the value at k ≡ 2g·l for the value at k ≡ g·l, which keeps the values and moves
them off the tree. For the sum, g ⊗ χ for g, with χ = χ_8 over Q(i) and χ_−4 elsewhere.

usage: uv run --with numpy --with cypari2 --with mpmath python laws/brandt.py
"""

import importlib
import itertools
import math
import multiprocessing as mp
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))

import cyclotomic  # noqa: E402
from common import isprime, jacobi  # noqa: E402

TOP_TREE = 3000
TOP_PAIR = 1000
FIELDS = ("Q(√−3)", "Q(i)", "Q(√−2)", 7, 11, 19, 43, 67, 163)
MODULE = {"Q(√−3)": "hexorbits", "Q(i)": "orbits", "Q(√−2)": "sqrt2_orbits"}
LEVELS = {"Q(√−3)": (27,), "Q(i)": (32, 64, 256), "Q(√−2)": (32, 64, 256), 7: (49,)}


def factored(ps, top):
    """every n < top built from the primes ps, as ((p, e), ...)"""
    out = []

    def go(i, n, fac):
        if fac:
            out.append(tuple(fac))
        for j in range(i, len(ps)):
            m, e = n * ps[j], 1
            while m < top:
                go(j + 1, m, fac + [(ps[j], e)])
                m, e = m * ps[j], e + 1
    go(0, 1, [])
    return out


def represents(p, k):
    """whether p = x² + k·y²"""
    return any(math.isqrt(p - k * y * y) ** 2 == p - k * y * y for y in range(math.isqrt(p // k) + 1))


def signed_fit(data, f, line):
    """the signed level sets #{L : e(L) − e(L_0) = v}, fit at the primes on the basis of (210) at level 256 with and
    without χ_8(n)·σ_1(n), and tested at the other n"""
    pts = defaultdict(list)
    for (g, fac), out in data.items():
        if g == f:
            n = math.prod(p ** e for p, e in fac)
            r = out[line][0]
            for v, k in Counter(x - r[0] for x in r).items():
                pts[v].append((n, sum(e for _, e in fac), k))
    vals = sorted(v for v in pts if v)
    ns = sorted({n for n, _, _ in pts[0]})
    for v in vals:
        have = {n for n, _, _ in pts[v]}
        pts[v] += [(n, w, 0) for n, w, _ in pts[0] if n not in have]
        pts[v].sort()
    pari, col = cyclotomic.form_columns(ns, 256, old=True)
    out = []
    for tag, cols in (("with", {n: c + [jacobi(2, n) * int(pari.sigma(n))] for n, c in col.items()}), ("without", col)):
        got = []
        for v in vals:
            x, np_, h, m = cyclotomic.form_fit(pari, cols, pts[v])
            got.append(f"{v}: " + ("no fit" if x is None else f"fit at {np_} primes, holds at {h} of {m} other n"))
        out.append(f"{tag} χ_8(n)σ_1(n) in the basis of (210), " + ", ".join(got))
    return "the signed level sets at even ψ " + "; ".join(out)


def split(f, p):
    if f == "Q(√−3)":
        return p % 6 == 1
    if f == "Q(i)":
        return p % 4 == 1
    if f == "Q(√−2)":
        return p % 8 in (1, 3)
    return p != f and p > 2 and jacobi(-f, p) == 1


def values(job):
    """{line: [raw e at every lattice of index n, in the order of cyclotomic.local, one list per b]}"""
    f, fac = job
    out = defaultdict(list)
    orig = cyclotomic.lattices

    def spy(c, key, parts, ps, alt=None, es=None):
        r = orig(c, key, parts, ps, alt, es)
        if "lattice" in key and r is not None:
            loc = [cyclotomic.local(p, e)[0] for p, e in zip(ps, es)]
            x0, y0 = np.ix_(*[pt[2] for pt in loc]), np.ix_(*[pt[3] for pt in loc])
            v0 = complex(sum(2 * np.sum(A[x0] * A[y0]) * z for A, z in parts))
            out[str(key[-1]) if f in MODULE else "θ"].append([Fraction(round((v0.real + x) * 24), 24) for x in r])
        return r

    cyclotomic.lattices = spy
    try:
        if f in MODULE:
            importlib.import_module(MODULE[f]).lattice_only(fac)
        else:
            import cypari2
            from cm_division import setup
            pari = cypari2.Pari()
            pari.allocatemem(10 ** 9, silent=True)
            setup(pari, f)
            importlib.import_module("theta_orbits").lattice_only((f, fac, complex(pari("E.omega[1]")).real))
    except Exception as err:
        raise RuntimeError(f"{f} {fac}: {err}") from None
    finally:
        cyclotomic.lattices = orig
    return f, tuple(fac), dict(out)


def vertices(p, e, r):
    """{vertex: value} over the cyclic lattices of index p^e, a vertex ('g', g) or ('h', h) as in cyclotomic.local,
    and {vertex of depth e − 2: value at p·L′}, with the root () at e = 2"""
    out, homo = {}, {}
    for (j, g, _, _), x in zip(cyclotomic.local(p, e), r):
        q = p ** (e - 2 * j)
        v = () if q == 1 else ("g", g) if g < q else ("h", g - q)
        if j == 0:
            out[v] = x
        elif j == 1:
            homo[v] = x
    return out, homo


def parent(v, e, p):
    return (v[0], v[1] % p ** (e - 1))


def rows(p, depth, homo, shift=False):
    """the signs s_e and the rows of (211) on the tree at p, from {e: {vertex: value}} at depths 1..top, top ≥ 2,
    testing every vertex of depth 1..top − 1, the root's value that of pZ²; with shift, the control; None when no
    sign fits"""
    top = max(depth)
    if shift:
        depth = dict(depth)
        depth[top] = vertices_shift(p, top, depth[top])
    for s in itertools.product((1, -1), repeat=top - 1):
        s = (1,) + s
        y = {e: {v: s[e - 1] * x for v, x in depth[e].items()} for e in depth}
        kids = {e: defaultdict(Counter) for e in range(1, top)}
        for e in range(1, top):
            for w, x in y[e + 1].items():
                kids[e][parent(w, e + 1, p)][x] += 1
        for root in (s[1] * homo[2][()],):
            got = defaultdict(set)
            for e in range(1, top):
                for v, x in y[e].items():
                    k = kids[e][v].copy()
                    k[root if e == 1 else y[e - 1][parent(v, e, p)]] += 1
                    got[x].add(tuple(sorted(k.items())))
            if all(len(t) == 1 for t in got.values()):
                return s, {x: dict(next(iter(t))) for x, t in got.items()}
    return None


def vertices_shift(p, e, vs):
    return {v: vs[("g", 2 * v[1] % p ** e)] if v[0] == "g" else x for v, x in vs.items()}


def matrix(row):
    vals = sorted(row)
    return vals, np.array([[row[a].get(b, 0) for b in vals] for a in vals], dtype=float)


def forms(levels, top):
    """{p: the set of ±a_p} over every embedding of the newforms of the levels, at the primes up to top"""
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9, silent=True)
    out = defaultdict(set)
    for n in levels:
        for g in pari.mfeigenbasis(pari.mfinit([n, 2], 0)):
            c = pari.mfcoefs(g, top)
            for p in range(2, top + 1):
                if isprime(p):
                    z = c[p]
                    for r in (pari.polroots(pari.charpoly(z)) if str(pari.type(z)) == "t_POLMOD" else [z]):
                        out[p] |= {round(float(pari.real(r)), 6), round(-float(pari.real(r)), 6)}
    return out


def levels(f):
    return LEVELS[f] if f in LEVELS else (f,)


def cm_trace(d, p):
    """±u with 4p = u² + d·t², the a_p of the CM form of level d² up to sign"""
    for t in range(1, int((4 * p / d) ** 0.5) + 1):
        u2 = 4 * p - d * t * t
        u = math.isqrt(u2)
        if u * u == u2:
            return {u, -u}
    return set()


def main():
    global AP27, AP, AN
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9, silent=True)
    ps = [p for p in range(3, TOP_TREE) if isprime(p)]
    AP27 = {p: int(pari.ellap(pari.ellinit([0, 0, 1, 0, -7]), p)) for p in ps}
    AP = {"64a": {p: int(pari.ellap(pari.ellinit([0, 0, 0, -4, 0]), p)) for p in ps},
          "49a": {p: int(pari.ellap(pari.ellinit([1, -1, 0, -2, -1]), p)) for p in ps}}
    AN = {"Q(√−3)": [0] + [int(x) for x in pari.ellan(pari.ellinit([0, 0, 1, 0, -7]), TOP_TREE)],
          7: [0] + [int(x) for x in pari.ellan(pari.ellinit([1, -1, 0, -2, -1]), TOP_TREE)]}
    for k, cm, q, aq in (("Q(i)", -4, 5, 4), ("Q(√−2)", -8, 3, 2)):
        g = [h for h in pari.mfeigenbasis(pari.mfinit([256, 2], 0)) if pari.mfisCM(h) == cm
             and str(pari.type(pari.mfcoefs(h, 3)[3])) == "t_INT" and pari.mfcoefs(h, q)[q] == aq][0]
        AN[k] = [int(x) for x in pari.mfcoefs(g, TOP_TREE)]
        AP[k] = {p: AN[k][p] for p in ps}
    want, plan = set(), {}
    for f in FIELDS:
        ps = [p for p in range(3, int(TOP_TREE ** 0.5) + 1) if isprime(p) and split(f, p)]
        plan[f] = ps
        for p in ps:
            for e in range(1, int(math.log(TOP_TREE, p) + 1e-9) + 1):
                want.add((f, ((p, e),)))
        allp = [p for p in range(3, TOP_PAIR) if isprime(p) and split(f, p)]
        for p, q in itertools.combinations(allp, 2):
            if p * q < TOP_PAIR:
                want |= {(f, ((p, 1), (q, 1))), (f, ((p, 1),)), (f, ((q, 1),))}
        want |= {(f, fac) for fac in factored(allp, TOP_PAIR)}
    data = {}
    with mp.get_context("spawn").Pool(8) as pool:
        jobs = sorted(((f, list(fac)) for f, fac in want), key=lambda j: -math.prod(p ** e for p, e in j[1]))
        for f, fac, out in pool.imap_unordered(values, jobs, chunksize=1):
            data[(f, fac)] = out
    for f in FIELDS:
        a = forms(levels(f), int(TOP_TREE ** 0.5) + 1)
        if f not in LEVELS:
            for p in list(a):
                a[p] |= cm_trace(f, p)
        tot = Counter()
        mats = {}
        for p in plan[f]:
            top = int(math.log(TOP_TREE, p) + 1e-9)
            if top < 2:
                continue
            lines = data[(f, ((p, 1),))].keys()
            for line in lines:
                for bi in range(len(data[(f, ((p, 1),))][line])):
                    vh = {e: vertices(p, e, data[(f, ((p, e),))][line][bi]) for e in range(1, top + 1)}
                    depth, homo = {e: t[0] for e, t in vh.items()}, {e: t[1] for e, t in vh.items()}
                    tot["tree"] += 1
                    got = rows(p, depth, homo)
                    if got is None:
                        continue
                    tot["tree ok"] += 1
                    if {x for r in got[1].values() for x in r} - set(got[1]):
                        tot["incomplete"] += 1
                        continue
                    vals, B = matrix(got[1])
                    mats[(p, line, bi)] = (vals, B)
                    ev = np.linalg.eigvals(B).real
                    tot["sums"] += bool(np.allclose(B.sum(1), p + 1))
                    rest = sorted(ev)[:-1]
                    tot["bound"] += bool(abs(sorted(ev)[-1] - (p + 1)) < 1e-6 and
                                         all(abs(z) <= 2 * p ** 0.5 + 1e-6 for z in rest))
                    known = a[p] | {p + 1}
                    tot["eigen"] += all(min(abs(z - k) for k in known) < 1e-4 for z in ev)
                    tot["control"] += rows(p, depth, homo, shift=True) is not None
                    s = got[0]
                    tot["homothety n"] += sum(len(homo[e]) for e in range(3, top + 1))
                    tot["homothety"] += sum(s[e - 1] * homo[e][v] == s[e - 3] * depth[e - 2][v]
                                            for e in range(3, top + 1) for v in homo[e])
                    if f in ("Q(i)", "Q(√−2)", 7):
                        t = check_cm(f, vals, B, p)
                        tot["cm n"] += 1
                        tot["cm"] += t
                    if f == "Q(√−3)" and line == "1":
                        t = (p + 1 - AP27[p]) // 3
                        tot["27a"] += bool(np.allclose(B, t * np.ones((3, 3)) + AP27[p] * np.eye(3)))
                        tot["27a n"] += 1
        for (p, line, bi), (vals, B) in mats.items():
            for (q, line2, bi2), (vals2, C) in mats.items():
                if p < q and line2 == line and bi2 == bi and vals2 == vals:
                    tot["commute n"] += 1
                    tot["commute"] += bool(np.allclose(B @ C, C @ B))
        pairs = Counter()
        for (g, fac), out in data.items():
            if g != f or len(fac) != 2 or fac[0][1] + fac[1][1] != 2:
                continue
            (p, _), (q, _) = fac
            for line, rs in out.items():
                for r in rs:
                    grid = np.array(r, dtype=object).reshape(p + 1, q + 1)
                    pairs["n"] += 1
                    ok = True
                    for one, two, side in ((p, q, grid), (q, p, grid.T)):
                        good = False
                        for r1 in data[(f, ((one, 1),))][line]:
                            m = defaultdict(set)
                            for v, row in enumerate(side):
                                m[r1[v]].add(tuple(sorted(Counter(row).items())))
                            if all(len(t) == 1 for t in m.values()):
                                good = good or match(m, mats, two, line)
                        ok = ok and good
                    pairs["ok"] += ok
        mom = Counter()
        chi = (lambda n: jacobi(2, n)) if f == "Q(i)" else (lambda n: jacobi(-1, n))
        for (g, fac), out in data.items():
            if g != f:
                continue
            n = math.prod(p ** e for p, e in fac)
            for line, rs in out.items():
                for r in rs:
                    if r[0] == 0:
                        mom["zero n"] += 1
                        mom["zero"] += sum(r) == 0
                    else:
                        mom["n"] += 1
                        mom["ok"] += f in AN and sum(r) == AN[f][n] * r[0]
                        mom["control"] += f in AN and sum(r) == chi(n) * AN[f][n] * r[0]
                        mom["chi8"] += r[0] == jacobi(2, n)
        extra = ""
        if f == "Q(i)":
            extra = "; " + signed_fit(data, f, "0")
        if f == "Q(√−2)":
            rule = [out["θ, b odd"][0][0] == (2 if fac[0][0] % 8 == 3 or represents(fac[0][0], 32) else -2)
                    for (g, fac), out in data.items() if g == f and len(fac) == 1 and fac[0][1] == 1]
            extra = (f"; on the θ line, e(L_0) = 2 at p ≡ 3 mod 8 and p = x² + 32y², else −2, at {sum(rule)} of "
                     f"{len(rule)} primes")
        name = f if f in MODULE else f"Q(√−{f})"
        print(f"{name}: (211) on the tree at {tot['tree ok']} of {tot['tree']} primes p < {int(TOP_TREE ** 0.5)}, "
              f"lines and b; with every row seen at {tot['tree ok'] - tot['incomplete']}, rows "
              f"summing to p + 1 at {tot['sums']}; the eigenvalue p + 1 and the rest within 2√p at {tot['bound']}; "
              f"B(p)B(q) = B(q)B(p) at {tot['commute']} of {tot['commute n']} pairs; eigenvalues among p + 1 and ±a_p "
              f"at levels "
              f"{', '.join(map(str, levels(f)))}{'' if f in LEVELS else f' and of the CM form of level {f * f}'} at "
              f"{tot['eigen']}"
              + (f"; B(p) = ((p + 1 − a)/3)·J + a·I, a of 27a, at {tot['27a']} of {tot['27a n']} at odd ψ"
                 if f == "Q(√−3)" else "")
              + (f"; μ = a_p(64a) and λ = ±a_p of the CM form of level 256 at {tot['cm']} of {tot['cm n']}"
                 if f in ("Q(i)", "Q(√−2)") else f"; λ = ±a_p(49a) at {tot['cm']} of {tot['cm n']}" if f == 7 else "")
              + f"; at n = pq < {TOP_PAIR:,}, the rows at {pairs['ok']} of {pairs['n']} n, lines and b")
        print(f"  e(pL′) = e(L′) with the signs at {tot['homothety']} of {tot['homothety n']} L′; control, 2g for g at "
              f"the deepest depth: rows depend on the value alone at {tot['control']} of {tot['tree ok']}")
        print(f"  Σ e(L) over the lattices of index n, at every n < {TOP_PAIR:,} and p^e < {TOP_TREE:,}, lines and b: "
              f"a_n(g)·e(L_0) at {mom['ok']} of {mom['n']} with e(L_0) ≠ 0, control g ⊗ χ at {mom['control']}; 0 at "
              f"{mom['zero']} of {mom['zero n']} with e(L_0) = 0"
              + (f"; e(L_0) = χ_8(n) at {mom['chi8']} of {mom['n']}" if f == "Q(i)" else "") + extra)
        shown = set()
        for (p, line, bi), (vals, B) in sorted(mats.items(), key=lambda t: (t[0][1], t[0][0], t[0][2])):
            if (line, bi) not in shown and bi == 0:
                shown.add((line, bi))
                print(f"  {line if f in MODULE else ''} p = {p}: values {[str(v) for v in vals]}, rows "
                      + ", ".join("(" + ", ".join(str(int(x)) for x in row) + ")" for row in B))


def check_cm(f, vals, B, p):
    """the closed form of B(p) over Q(i), Q(√−2) and at d = 7"""
    if f == 7:
        return len(vals) == 2 and abs(B[0][0] - B[0][1]) == abs(AP["49a"][p]) and B[0][0] == B[1][1]
    if len(vals) != 3 or vals[0] != -vals[2] or vals[1] != 0:
        return False
    a, b, g = B[0]
    mu, lam = B[1][1] - b, a - g
    shape = np.allclose(B, [[a, b, g], [b / 2, B[1][1], b / 2], [g, b, a]])
    return bool(shape and mu == AP["64a"][p] and abs(lam) == abs(AP[f][p]))


def match(m, mats, q, line):
    """the multisets m[value] are rows of B(q) for some sign, or B(q) is unknown"""
    known = [(vals, B) for (p, ln, _), (vals, B) in mats.items() if p == q and ln == line]
    if not known:
        return True
    for vals, B in known:
        rowset = {tuple(sorted((vals[j], int(B[i][j])) for j in range(len(vals)) if B[i][j])) for i in range(len(vals))}
        for s in (1, -1):
            if all(tuple(sorted((s * x, c) for x, c in t)) in rowset for ts in m.values() for t in ts):
                return True
    return False


if __name__ == "__main__":
    main()
