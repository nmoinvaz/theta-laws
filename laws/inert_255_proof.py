"""The finite steps of the proof of (255) in its Cassels–Tate form at d = 43 and 163, in proofs/inert-255.md.

Let −m run over the fundamental discriminants with d ∤ m and I(m) + s(m) = 0, D = −m, E^(D) the twist, L = Q(E[2]) =
Q(θ) and S = {2, d}. The claim: the Cassels–Tate pairing on the 2-Selmer group of E^(D) is nondegenerate exactly where
#{p | m : p ∈ 𝒮_d} is even. The steps:

  selmer  L(S, 2) with square norm has rank 2, with the class group of L certified, and it is the 2-Selmer group of
          E^(D) in each of the four classes of D in Q₂^×/□: the local images at 2 and d, sampled to their full
          dimension, hold it, and it is positive at the real place, where E(R) is connected. No class of it is
          trivial at 2, d and ∞, and no quadratic field unramified outside S is split at 2, d and ∞.
  alpha   with ξ₁ the class of the point of E^(−m₀) and F = L(√ξ₁): α = χβ has N_{F/L}(α) another nonzero Selmer
          class ξ₂, (α) has odd valuation only at primes over 2, so F(√α)/F is unramified outside 2 and ∞, and
          Q[y]/(P_d) ≅ F(√α). No prime of the index of P_d is inert in L.
  group   on Γ₀ = (V ⊕ V) ⋊ S₃, V the sum-zero vectors of F₂³, the 2-cocycle ξ₁ ∪ ξ₂ of the Weil pairing equals
          the transfer of y₁ ∪ y₂ from the stabilizer of a coordinate, at every pair.
  base    s of ellrank, the rank of Ш[2]/2Ш[4], at the least m of each class, against the count.
  check   s = 2 exactly where the count is even, at every twist with I + s = 0 and m ≤ X.
controls: ξ₁ ∪ ξ₂ alone is no coboundary on Γ₀. α' from rnfisnorm with N(α') = N(α) exactly is unramified outside S,
and its symbol differs from that of α by a character mod 8; with N(α') the class of the second point of E^(−m₀) at
d = 43, a representative off by the square of an element prime to S, F(√α')/F is ramified outside S and the symbol is
that of 𝒮_d at about half the primes.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_255_proof.py [--d 43 163] [--X 2000000]
"""

import argparse
import itertools
import random
import time
from collections import Counter
from multiprocessing import get_context

import cypari2
import numpy as np

from inert_cassels import M0, P_D, X0, f2_solve, norm_square_part, selmer_fields, symbols
from inert_sha import sieve
from inert_weighted import CURVES

V = [v for v in itertools.product((0, 1), repeat=3) if sum(v) % 2 == 0]
S3 = list(itertools.permutations(range(3)))
ID = ((0, 0, 0), (0, 0, 0), (0, 1, 2))


def act(s, x):
    """(σx)_i = x_{σ⁻¹(i)}"""
    inv = [0] * 3
    for i, j in enumerate(s):
        inv[j] = i
    return tuple(x[inv[i]] for i in range(3))


def gmul(g, h):
    return (tuple((a + b) % 2 for a, b in zip(g[0], act(g[2], h[0]))),
            tuple((a + b) % 2 for a, b in zip(g[1], act(g[2], h[1]))), tuple(g[2][h[2][i]] for i in range(3)))


def f2_consistent(rows):
    """whether the system [A | b] has a solution over F₂"""
    A = [r[:] for r in rows]
    n, r = len(A[0]) - 1, 0
    for c in range(n):
        k = next((i for i in range(r, len(A)) if A[i][c]), None)
        if k is None:
            continue
        A[r], A[k] = A[k], A[r]
        for i in range(len(A)):
            if i != r and A[i][c]:
                A[i] = [p ^ q for p, q in zip(A[i], A[r])]
        r += 1
    return not any(row[-1] and not any(row[:-1]) for row in A)


def group_step():
    G = [(a, b, s) for a in V for b in V for s in S3]
    idx = {g: i for i, g in enumerate(G)}
    inv = {g: next(h for h in G if gmul(g, h) == ID) for g in G}
    tr = {i: ((0, 0, 0), (0, 0, 0), next(p for p in S3 if p[0] == i)) for i in range(3)}

    def split(g, i):
        j = g[2][i]
        return j, gmul(inv[tr[j]], gmul(g, tr[i]))

    def omega(g, h):
        return sum(p * q for p, q in zip(g[0], act(g[2], h[1]))) % 2

    def cor(g, h):
        tot = 0
        for i in range(3):
            j, hh = split(h, i)
            gg = split(g, j)[1]
            tot += gg[0][0] * hh[1][0]
        return tot % 2

    def system(f):
        rows = []
        for g in G:
            for h in G:
                r = [0] * len(G)
                for x in (h, gmul(g, h), g):
                    r[idx[x]] ^= 1
                rows.append(r + [f(g, h)])
        return rows

    ok = all(omega(g, h) == cor(g, h) for g in G for h in G)
    ctl = f2_consistent(system(omega))
    print(f"group: |Γ₀| = {len(G)}; ξ₁ ∪ ξ₂ = Cor(y₁ ∪ y₂) at every pair: {ok}; control, ξ₁ ∪ ξ₂ a coboundary on Γ₀: "
          f"{ctl}", flush=True)
    assert ok and not ctl


_NF = {}


def inert_in_l(pari, Lpol, p):
    key = str(Lpol)
    if key not in _NF:
        _NF[key] = pari.nfinit(Lpol)
    return [(int(pr[2]), int(pr[3])) for pr in pari.idealprimedec(_NF[key], p)] == [(1, 3)]


def loc_sq(pari, L, u, v):
    """u is a square in L_w at every w | v, v = 0 for the real place"""
    if v == 0:
        return all(pari.real(pari.subst(u, "t", x)) > 0 for x in pari.polroots(L.nf_get_pol())
                   if abs(pari.imag(x)) < 1e-20)
    return all(int(pari.nfislocalpower(L, pr, u, 2)) for pr in pari.idealprimedec(L, v))


def in_span(pari, L, gens, u, v):
    for r in range(len(gens) + 1):
        for sub in itertools.combinations(gens, r):
            g = u
            for x in sub:
                g = pari.lift(pari.Mod(g * x, L.nf_get_pol()))
            if loc_sq(pari, L, g, v):
                return True
    return False


def local_image(pari, L, a4, a6, D, v, rng):
    """a basis of the image of E_D(Q_v)/2 in ⊕_{w|v} L_w^×/□, E_D: y² = x³ + a4 D² x + a6 D³ with roots Dθ"""
    f = pari(f"x^3 + ({a4 * D * D})*x + ({a6 * D ** 3})")
    want = min(len(pari.polrootspadic(f, v, 30)), 2) + (1 if v == 2 else 0)
    gens = []
    for _ in range(200000):
        if len(gens) == want:
            break
        x = pari(rng.randint(-v ** 6, v ** 6)) * pari(v) ** (2 * rng.randint(-3, 3))
        if rng.random() < 0.5:
            x = x + rng.randint(-50, 50)
        fx = pari.subst(f, "x", x)
        if fx == 0 or not int(pari.issquare(fx + pari(f"O({v}^40)"))):
            continue
        u = pari.lift(pari.Mod(x - D * pari("t"), L.nf_get_pol()))
        if not in_span(pari, L, gens, u, v):
            gens.append(u)
    assert len(gens) == want, (v, D, len(gens), want)
    return gens


def selmer_step(pari, d, Lpol, cell):
    E = pari.ellinit(CURVES[d])
    a4, a6 = -27 * int(E[9]), -54 * int(E[10])
    L = pari.bnfinit(Lpol, 1)
    S = [pr for q in (2, d) for pr in pari.idealprimedec(L, q)]
    gens = [pari.nfbasistoalg(L, u) for u in pari.bnfsunit(L, S)[0]] + list(L.bnf_get_fu()) + [L.bnf_get_tu()[1]]
    for gen, order in zip(L.bnf_get_gen(), L.bnf_get_cyc()):
        if int(order) % 2 == 0:
            gens.append(pari.nfbasistoalg(L, pari.bnfisprincipal(L, pari.idealpow(L, gen, int(order)))[1]))
    gens = [pari.lift(u) for u in gens]
    sel = []
    for r in range(1, len(gens) + 1):
        for sub in itertools.combinations(gens, r):
            u = pari(1)
            for x in sub:
                u = pari.lift(pari.Mod(u * x, Lpol))
            if int(pari.issquare(pari.norm(pari.Mod(u, Lpol)))):
                sel.append(u)
    triv = [u for u in sel if all(loc_sq(pari, L, u, v) for v in (2, d, 0))]
    split = [u for u in (-1, 2, -2, d, -d, 2 * d, -2 * d)
             if u > 0 and int(pari.issquare(pari(u) + pari("O(2^10)")))
             and int(pari.issquare(pari(u) + pari(f"O({d}^10)")))]
    cert = int(pari.bnfcertify(L))
    print(f"selmer, d = {d}: L(S, 2) has rank {len(gens)} (class group {L.bnf_get_cyc()}, certified: {bool(cert)}); "
          f"{len(sel)} nonzero classes "
          f"with square norm; trivial at 2, {d} and ∞: {len(triv)}; quadratic fields unramified outside S and split "
          f"at 2, {d} and ∞: {len(split)}", flush=True)
    assert cert == 1 and len(sel) == 3 and not triv and not split
    rng = random.Random(1)
    classes = {}
    for m in cell:
        key = ("m", m % 8) if m % 2 else ("4n", m // 4 % 8)
        classes.setdefault(key, m)
    assert len(classes) == 4
    for key, m in sorted(classes.items()):
        W = {v: local_image(pari, L, a4, a6, -m, v, rng) for v in (2, d)}
        held = all(loc_sq(pari, L, u, 0) and all(in_span(pari, L, W[v], u, v) for v in (2, d)) for u in sel)
        print(f"  class {key[0]} ≡ {key[1]} (mod 8), m = {m}: local images of dimension {len(W[2])} at 2 and "
              f"{len(W[d])} at {d}; they hold all {len(sel)} classes: {held}", flush=True)
        assert held
    return L, sel, classes


def alpha_step(pari, d, L, sel):
    Lpol, _, xi, rnf, F, basis = selmer_fields(pari, d)
    els = norm_square_part(pari, F, basis)
    P = pari(P_D[d])
    chi = M0[d][1]
    rows, rhs, p = [], [], 3
    while len(rows) < 400:
        p = int(pari.nextprime(p + 1))
        if (6 * d * M0[d][0]) % p == 0 or not inert_in_l(pari, Lpol, p):
            continue
        sy = symbols(pari, F, els, p)
        degs = sorted(int(pari.poldegree(f)) for f in pari.factormod(P, p)[0])
        rows.append(sy[0])
        rhs.append((int(degs == [6, 6]) + (0 if int(pari.kronecker(chi, p)) == 1 else 1)) % 2)
    sol = f2_solve(rows, rhs)
    assert sol is not None
    beta = pari(1)
    for ci, e in zip(sol, els):
        if ci:
            beta = pari.lift(pari.Mod(beta * e, F.nf_get_pol()))
    alpha = pari.lift(pari.Mod(chi * beta, F.nf_get_pol()))
    R = pari.rnfinit(L, pari(f"x^2 - ({xi[0]})"))
    na = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, alpha)))
    Lw = pari.nfinit(pari.subst(Lpol, "t", "w"))

    def is_sq(c):
        return len(pari.nfroots(Lw, pari("x^2") - pari.subst(pari.lift(pari.Mod(c, Lpol)), "t", "w"))) > 0

    which = [i for i, u in enumerate(sel) if is_sq(na * u)]
    xi1 = [i for i, u in enumerate(sel) if is_sq(xi[0] * u)]
    w_ = pari("w")
    Fw = pari.bnfinit(pari.subst(F.nf_get_pol(), "x", w_), 1)
    rel = pari("y") ** 2 - pari.subst(alpha, "x", w_)
    cond = pari.rnfconductor(Fw, rel)
    cprimes = [int(q) for q in pari.factor(pari.idealnorm(Fw, cond[0][0]))[0]]
    fa = pari.idealfactor(F, alpha)
    odd = sorted({int(fa[0][i][0]) for i in range(len(fa[0])) if int(fa[1][i]) % 2})
    same = bool(pari.nfisisom(pari.polredabs(pari.rnfequation(Fw, rel)), P))
    disc = pari.poldisc(P)
    index = [int(q) for q in pari.factor(disc)[0] if (pari.valuation(disc, q) - pari.valuation(pari.nfdisc(P), q)) > 0]
    inert = [q for q in index if q % 2 and inert_in_l(pari, Lpol, q)]
    print(f"alpha, d = {d}: ξ₁ is Selmer class {xi1}; α = {chi}β has N(α) ≡ Selmer class {which}; F(√α)/F has "
          f"conductor of norm {pari.idealnorm(Fw, cond[0][0])}, primes {cprimes}, real places {cond[0][1]}; "
          f"(α) has odd valuation only over {odd}; Q[y]/(P_{d}) ≅ F(√α): {same}; primes of the index of P_{d}: "
          f"{index}, inert in L: {inert}", flush=True)
    assert len(xi1) == 1 and len(which) == 1 and which != xi1 and set(cprimes) <= {2} and set(odd) <= {2}
    assert same and not inert
    return Lpol, xi, rnf, F, alpha, na


def control_step(pari, d, Lpol, xi, rnf, F, na, P):
    """α' from rnfisnorm with N(α') = c exactly, c = N(α) or the class of the second point of E^(−m₀)"""
    T = pari.rnfisnorminit(Lpol, pari(f"x^2 - ({xi[0]})"))
    w_ = pari("w")
    Fw = pari.bnfinit(pari.subst(F.nf_get_pol(), "x", w_), 1)
    chi = M0[d][1]
    for name, c in [("N(α)", na)] + ([("the second point", xi[1])] if len(xi) > 1 else []):
        res = pari.rnfisnorm(T, c, 100)
        a2 = pari.lift(pari.Mod(pari.subst(pari.lift(pari.lift(res[0])), "t", pari.lift(rnf[1])), rnf[0]))
        cond = pari.rnfconductor(Fw, pari("y") ** 2 - pari.subst(a2, "x", w_))
        cprimes = [int(q) for q in pari.factor(pari.idealnorm(Fw, cond[0][0]))[0]]
        agree, tot = Counter(), Counter()
        for p in pari.primes([3, 10 ** 5]):
            p = int(p)
            if (6 * d * M0[d][0]) % p == 0 or not inert_in_l(pari, Lpol, p) or pari.denominator(
                    pari.content(a2)) % p == 0:
                continue
            sy = symbols(pari, F, [a2], p)
            if sy is None:
                continue
            degs = sorted(int(pari.poldegree(f)) for f in pari.factormod(P, p)[0])
            tot[p % 8] += 1
            agree[p % 8] += sy[0][0] == (int(degs == [6, 6]) + (0 if int(pari.kronecker(chi, p)) == 1 else 1)) % 2
        print(f"control, d = {d}: α' from rnfisnorm with N(α') = {name} (quotient {res[1]}) has F(√α')/F ramified "
              f"at {cprimes[:6]}{' …' if len(cprimes) > 6 else ''}; its symbol is that of 𝒮_{d} at "
              + ", ".join(f"{agree[r]} of {tot[r]} primes ≡ {r}" for r in sorted(tot)) + " (mod 8) of the cell to 10^5",
              flush=True)


_st = {}


def init(d):
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    E = pari.ellinit(CURVES[d])
    _st.update(pari=pari, E=E, e=pari.ellrankinit(E), P=pari(P_D[d]))


def work(ms):
    pari, E, e, P = _st["pari"], _st["E"], _st["e"], _st["P"]
    out = []
    for m in ms:
        k = 0
        for p in pari.factor(m if m % 2 else m // 4)[0]:
            k += sorted(int(pari.poldegree(f)) for f in pari.factormod(P, p)[0]) == [6, 6]
        r = pari.ellrank([e, pari.ellinit(pari.elltwist(E, -m))])
        out.append((m, int(r[0]), int(r[1]), int(r[2]), k))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=[43, 163])
    ap.add_argument("--X", type=int)
    ap.add_argument("--workers", type=int, default=4)
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10 ** 9)
    group_step()
    for d in a.d:
        pari.setrand(1)
        X = a.X or X0[d]
        ni, s, w, fund, cls = sieve(pari, d, X)
        cell = [int(m) for m in np.flatnonzero(fund & (ni + s == 0))]
        E = pari.ellinit(CURVES[d])
        Lpol = pari(f"t^3 + ({-27 * int(E[9])})*t + ({-54 * int(E[10])})")
        L, sel, classes = selmer_step(pari, d, Lpol, cell)
        Lpol, xi, rnf, F, alpha, na = alpha_step(pari, d, L, sel)
        control_step(pari, d, Lpol, xi, rnf, F, na, pari(P_D[d]))
        t0 = time.time()
        chunks = [cell[i::a.workers * 8] for i in range(a.workers * 8)]
        res = []
        with get_context("spawn").Pool(a.workers, initializer=init, initargs=(d,)) as pool:
            for part in pool.imap_unordered(work, chunks):
                res.extend(part)
        res.sort()
        byname = {r[0]: r for r in res}
        for key, m in sorted(classes.items()):
            _, r1, r2, sv, k = byname[m]
            print(f"base, d = {d}, class {key[0]} ≡ {key[1]} (mod 8): m = {m}, ellrank [{r1}, {r2}, {sv}], count {k}; "
                  f"s = 2 exactly where the count is even: {(sv == 2) == (k % 2 == 0)}", flush=True)
            assert (sv == 2) == (k % 2 == 0)
        tab = Counter((k % 2, r1, r2, sv) for _, r1, r2, sv, k in res)
        bad = [r for r in res if (r[3] == 2) != (r[4] % 2 == 0)]
        print(f"check, d = {d}: {len(res)} twists with I + s = 0 and m ≤ {X}, {time.time() - t0:.0f} s; "
              + "; ".join(f"count {c}, ellrank [{r1}, {r2}, {sv}]: {v}" for (c, r1, r2, sv), v in sorted(tab.items()))
              + f"; s = 2 exactly where the count is even: {not bad}", flush=True)


if __name__ == "__main__":
    main()
