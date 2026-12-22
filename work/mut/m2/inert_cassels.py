"""Law 255: the 4-part of Ш at the twists of (254) with I + s = 0 at d = 43 and 163.

There every prime of m splits in K with a_p odd and 8 ∤ m, the 2-Selmer group of E^(−m) is (Z/2)² (inert_sha.py), and
#Ш = 4 g₋(m)² by (254) where L ≠ 0. With 𝒮_d the primes p at which P_d mod p is a product of two irreducible sextics,

  g₋(m) ≡ 1 + #{p | m : p ∈ 𝒮_d}  (mod 2).

So Ш[2^∞] = Ш[2] = (Z/2)² where the count is even, and 16 | #Ш or L(E^(−m), 1) = 0 where it is odd.

P_d is built here, then fixed: L = Q(E[2]), ξ the image in L^×/L^×² of the point P of E^(−m₀) that ellrank finds,
with m₀ = 11 at d = 43 and 43 at 163, F = L(√ξ), and β in the 2-Selmer group of F at {2, 3, d}, N(β) a square in Q.
Then the symbol of β at the two primes of F over p does not depend on the prime. β is solved over F₂ from g₋(p) mod 2 at
the primes p ≡ 3 (mod 8) with p ≤ FIT, and P_d defines F(√(χβ)), χ = 2 at 43 and −2 at 163. The law is then tested at
every twist with I + s = 0 and m ≤ X: composite m and the classes m ≡ 7 (mod 8) and m = 4n are held out.

controls: Rédei's symbol of α with N(α) = ξ' for a second class ξ', from rnfisnorm, at d = 43; 𝒮_d against π mod 2^k,
π of norm p in O_K with trace a_p. Also: the roots of the polynomial of F in FK, as FK/K Galois would be needed for
F(√(χβ))K/K to be abelian.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_cassels.py [--d 43 163] [--X 2000000]
"""

import argparse
import time
from collections import Counter

import cypari2
import numpy as np

from inert_sha import GTOP, g_genus_fast, sieve
from inert_weighted import CURVES

M0 = {43: (11, 2), 163: (43, -2)}
X0 = {43: 2 * 10 ** 6, 163: 10 ** 6}
FIT = 10 ** 5
P_D = {43: "y^12 - 4*y^11 + 4*y^10 + 4*y^9 + 4*y^8 - 98*y^7 + 320*y^6 - 570*y^5 + 662*y^4 - 452*y^3 + 270*y^2"
           " - 368*y + 262",
       163: "y^12 - 20*y^10 + 196*y^8 - 2224*y^6 - 3312*y^4 - 688*y^2 + 400"}


def f2_rank(rows):
    rows = [r[:] for r in rows]
    r = 0
    for c in range(len(rows[0]) if rows else 0):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                rows[i] = [x ^ y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def f2_solve(A, b):
    """x with A x = b over F₂, or None"""
    A = [row[:] + [bb] for row, bb in zip(A, b)]
    n = len(A[0]) - 1
    piv, r = [], 0
    for c in range(n):
        k = next((i for i in range(r, len(A)) if A[i][c]), None)
        if k is None:
            continue
        A[r], A[k] = A[k], A[r]
        for i in range(len(A)):
            if i != r and A[i][c]:
                A[i] = [x ^ y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    if any(row[-1] and not any(row[:-1]) for row in A):
        return None
    x = [0] * n
    for i, c in enumerate(piv):
        x[c] = A[i][-1]
    return x


def f2_kernel(rows):
    """basis of the c with Σ cᵢ rowsᵢ = 0"""
    n, m = len(rows), len(rows[0])
    M = [list(rows[i]) + [int(j == i) for j in range(n)] for i in range(n)]
    r = 0
    for c in range(m):
        k = next((i for i in range(r, n) if M[i][c]), None)
        if k is None:
            continue
        M[r], M[k] = M[k], M[r]
        for i in range(n):
            if i != r and M[i][c]:
                M[i] = [x ^ y for x, y in zip(M[i], M[r])]
        r += 1
    return [row[m:] for row in M[r:]]


def selmer_fields(pari, d):
    """L, the classes ξ of the points ellrank finds on E^(−m₀), and F = L(√ξ₁) with its 2-Selmer basis at {2, 3, d}"""
    E = pari.ellinit(CURVES[d])
    a4, a6 = -27 * int(E[9]), -54 * int(E[10])
    m0 = M0[d][0]
    Et = pari.ellinit([0, 0, 0, a4 * m0 * m0, -a6 * m0 ** 3])
    rk = pari.ellrank(Et)
    Lpol = pari(f"t^3 + ({a4})*t + ({a6})")
    L = pari.bnfinit(Lpol, 1)
    xi = [pari(f"{pari.denominator(P[0])} * ({P[0]} + {m0}*t)") for P in rk[3]][::-1]
    rnf = pari.rnfequation(L, pari(f"x^2 - ({xi[0]})"), 1)
    F = pari.bnfinit(rnf[0], 1)
    S = [pr for q in (2, 3, d) for pr in pari.idealprimedec(F, q)]
    basis = [pari.nfbasistoalg(F, u) for u in pari.bnfsunit(F, S)[0]] + list(F.bnf_get_fu()) + [F.bnf_get_tu()[1]]
    for gen, order in zip(F.bnf_get_gen(), F.bnf_get_cyc()):
        if int(order) % 2 == 0:
            basis.append(pari.nfbasistoalg(F, pari.bnfisprincipal(F, pari.idealpow(F, gen, int(order)))[1]))
    basis = [pari.lift(pari.Mod(pari.lift(b) if pari.type(b) == "t_POLMOD" else b, rnf[0])) for b in basis]
    print(f"d = {d}: E^(−{m0}) has ellrank [{int(rk[0])}, {int(rk[1])}, {int(rk[2])}] with {len(rk[3])} point(s); "
          f"L = Q[t]/({Lpol}) of discriminant {pari.nfdisc(Lpol)}; F = L(√ξ) is {pari.polredabs(rnf[0])} of "
          f"discriminant {pari.factor(pari.nfdisc(rnf[0]))}, class group {F.bnf_get_cyc()}", flush=True)
    return Lpol, L, xi, rnf, F, basis


def norm_square_part(pari, F, basis):
    """the products of the basis whose norm to Q is a square, by characters at 60 primes"""
    qs = [int(pari.nextprime(10 ** 5 + 1000 * i)) for i in range(60)]
    rows = []
    for b in basis:
        nb = pari.norm(pari.Mod(b, F.nf_get_pol()))
        nb = nb * pari.denominator(nb) ** 2
        rows.append([0 if pari.kronecker(int(nb), q) == 1 else 1 for q in qs])
    out = []
    for c in f2_kernel(rows):
        if any(c) and f2_rank(out + [c]) == len(out) + 1:
            out.append(c)
    els = []
    for c in out:
        e = pari(1)
        for ci, b in zip(c, basis):
            if ci:
                e = pari.lift(pari.Mod(e * b, F.nf_get_pol()))
        els.append(e)
    return els


def symbols(pari, F, els, p):
    """the symbols of els at the two primes of F of degree 3 over p, or None"""
    dec = [pr for pr in pari.idealprimedec(F, p) if int(pr[3]) == 3]
    if len(dec) != 2:
        return None
    out = []
    for pr in dec:
        mp = pari.nfmodprinit(F, pr)
        out.append([0 if pari.issquare(pari.nfmodpr(F, e, mp)) else 1 for e in els])
    return out


def two_class(m):
    return ("m", m % 8) if m % 2 else ("4n", m // 4 % 8)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=[43, 163])
    ap.add_argument("--X", type=int)
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10 ** 9)
    for d in a.d:
        pari.setrand(1)
        X = a.X or X0[d]
        Lpol, L, xi, rnf, F, basis = selmer_fields(pari, d)
        els = norm_square_part(pari, F, basis)
        g = g_genus_fast(pari, d, X, GTOP[d])
        ni, s, w, fund, cls = sieve(pari, d, X)
        val = np.where(cls == 1, g[1], g[-1])
        cell = [int(m) for m in np.flatnonzero(fund & (ni + s == 0))]
        rows, par, split, fit = [], [], 0, set()
        for m in cell:
            if m % 8 == 3 and m <= FIT and pari.isprime(m) and (6 * d * M0[d][0]) % m:
                fit.add(m)
                sy = symbols(pari, F, els, m)
                split += sy[0] == sy[1]
                rows.append([1] + sy[0])
                par.append(int(val[m]) % 2)
        sol = f2_solve(rows, par)
        print(f"  the fit: {len(rows)} primes m ≡ 3 (mod 8) to {FIT}, {len(els)} products of the basis with N a "
              f"square, symbol matrix of rank {f2_rank(rows)}, the same symbol at both primes over p at {split}; "
              f"g₋(p) mod 2 is a sum of the symbols: {sol is not None}", flush=True)
        beta = pari(1)
        for ci, e in zip(sol[1:], els):
            if ci:
                beta = pari.lift(pari.Mod(beta * e, F.nf_get_pol()))
        w_ = pari("w")
        Fw = pari.bnfinit(pari.subst(F.nf_get_pol(), "x", w_), 1)
        chi = M0[d][1]
        Mpol = pari.polredabs(pari.rnfequation(Fw, pari("y") ** 2 - chi * pari.subst(beta, "x", w_)))
        same = bool(pari.nfisisom(Mpol, pari(P_D[d])))
        cond = pari.rnfconductor(Fw, pari("y") ** 2 - chi * pari.subst(beta, "x", w_))
        print(f"  F(√({chi}β)) = {Mpol}, discriminant {pari.factor(pari.nfdisc(Mpol))}, conductor of norm "
              f"{pari.idealnorm(Fw, cond[0][0])} with real places {cond[0][1]}; the field of P_{d}: {same}", flush=True)
        P = pari(P_D[d])
        cache = {}

        def in_s(p):
            if p not in cache:
                degs = sorted(int(pari.poldegree(f)) for f in pari.factormod(P, p)[0])
                assert degs in ([3, 3, 3, 3], [6, 6]), (p, degs)
                cache[p] = int(degs == [6, 6])
            return cache[p]

        t0 = time.time()
        tab = Counter()
        zeros = Counter()
        for m in cell:
            n = m if m % 2 else m // 4
            k = sum(in_s(int(p)) for p in pari.factor(n)[0])
            ok = (1 + k) % 2 == int(val[m]) % 2
            tab[(two_class(m), "fit" if m in fit else "held out", ok)] += 1
            if val[m] == 0:
                zeros[k % 2] += 1
        held = sum(v for (c, h, ok), v in tab.items() if h == "held out")
        good = sum(v for (c, h, ok), v in tab.items() if h == "held out" and ok)
        print(f"  the law at the {len(cell)} twists with I + s = 0 and m ≤ {X}: held out {good} of {held}; "
              + ", ".join(f"{c[0]} {c[1]} {h}: {v}" for (c, h, ok), v in sorted(tab.items()) if ok)
              + "; failures: " + str(sum(v for (c, h, ok), v in tab.items() if not ok))
              + f"; L = 0 at {sum(zeros.values())}, with an odd count at {zeros[1]}; "
              f"{len(cache)} primes, {sum(cache.values())} in 𝒮; {time.time() - t0:.0f} s", flush=True)
        controls(pari, d, L, Lpol, xi, rnf, F, cell, val, cache)


def controls(pari, d, L, Lpol, xi, rnf, F, cell, val, cache):
    """Rédei's symbol from a norm, at d = 43 where E^(−m₀) has two points; 𝒮_d against π mod 2^k"""
    if len(xi) > 1:
        T = pari.rnfisnorminit(Lpol, pari(f"x^2 - ({xi[0]})"))
        res = pari.rnfisnorm(T, xi[1], 100)
        alpha = pari.lift(pari.Mod(pari.subst(pari.lift(pari.lift(res[0])), "t", pari.lift(rnf[1])), rnf[0]))
        agree = tot = 0
        for m in cell:
            if m % 8 == 3 and pari.isprime(m) and m <= FIT and pari.denominator(pari.content(alpha)) % m:
                sy = symbols(pari, F, [alpha], m)
                tot += 1
                agree += sy[0][0] == int(val[m]) % 2
        print(f"  control, Rédei's symbol of α with N(α) = ξ₂ (rnfisnorm, quotient {res[1]}): equal to g₋(p) mod 2 at "
              f"{agree} of {tot} primes", flush=True)
    fpol = pari.polredabs(rnf[0])
    fk = pari.nfinit(pari.subst(pari.polredbest(pari.polcompositum(fpol, pari(f"x^2 + {d}"))[0]), "x", "w"))
    nr = len(pari.nfroots(fk, fpol))
    print(f"  control, FK over K: the polynomial of F has {nr} of 6 roots in FK, so FK/K is "
          + ("Galois" if nr == 6 else "not Galois and F(√(χβ))K/K not abelian"), flush=True)
    E = pari.ellinit(CURVES[d])
    keys = {}
    for p, v in cache.items():
        ap = int(pari.ellap(E, p))
        b = int(pari.sqrtint((4 * p - ap * ap) // d))
        keys[p] = (ap, b, v)
    for k in (3, 4, 5, 6):
        M = 2 ** k
        tab = {}
        for ap, b, v in keys.values():
            tab.setdefault((ap % M, min(b % M, -b % M)), Counter())[v] += 1
        one = [t for t in tab.values() if len(t) == 1]
        print(f"  control, 𝒮_{d} by (a_p, ±b) mod {M}, π = (a_p + b√−{d})/2: {len(tab)} classes, {len(one)} with one "
              f"value, holding {sum(sum(t.values()) for t in one)} of {len(keys)} primes", flush=True)


if __name__ == "__main__":
    main()
