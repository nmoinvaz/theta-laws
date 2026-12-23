"""Law (261): the 2-Selmer rank of the twists by k inert primes, m = q_1 ⋯ q_k n, at the five d of (190).

Let d = 11, 19, 43, 67, 163, K = Q(√−d), E the curve of conductor d² with CM by O_K, L = Q(E[2]), V = E[2], and
T = {q_1, …, q_k} distinct odd primes inert in K. The family is D = −m, m = q_1 ⋯ q_k n or 4 q_1 ⋯ q_k n, n odd
squarefree, every prime of n inert in L (and the same for D = +m). D is a square at d for k odd and a nonsquare for k
even. The claim, proved in work/inert-261.md: with W = H¹(G_{2,d}, V), A ⊂ W the classes in the line of E at 2 and in
H¹_f(Q_d, E^(D)) at d, a = dim A, φ_q(x) = [x is a nonsquare at the degree-1 prime of L over q] on A,
φ = (φ_q)_{q ∈ T} : A → F₂^k, v = rank φ, Sel_2(E^(D)) is one group for every D of the family, of dimension

  a − v + k − rank M,    M = (Φ ; X) ∈ F₂^{(a + k − v) × k},

where the rows of Φ are the φ(a_j) for a basis a_j of A, and the rows of X are the vectors u(x_σ) ∈ F₂^k, one for
each y = 1_σ in a basis of N = φ(A)^⊥ ⊂ F₂^k: x_σ is a class unramified outside {2, d} ∪ σ, ramified at every prime
of σ, with the conditions of A at 2 and d and none at σ, and u(x)_q = [x is a nonsquare at the degree-1 prime over q]
+ m_q [x is ramified at q], m_q = [f'(θ_1) is a nonsquare in Q_q] for the root θ_1 of the cubic f in Q_q. Where v = 0,
N = F₂^k, σ runs over the singletons, M = C is the symmetric k × k matrix with zero diagonal and entries c(q_i, q_j) of
(258), and the dimension is a + corank C. In general it is the corank of the alternating matrix B = (0 Φ; Φᵀ C) of
size a + k. The steps:

  base     W from L({2, d}, 2), the class group of L certified trivial; the lines at 2 (the four classes of D) and at d
           (E and E^(−1)); A for both parities, a, ξ_E; the lines at q in the coordinates (valuation at the degree-2
           prime, symbol at the degree-1 prime): the image of E^(D)(Q_q)/2 for D = q, q ε has valuation 1 and symbol
           m_q, the unramified line has symbol 1; φ_q(ξ_E) = 0 exactly where P_E ∈ 2E(F_q).
  gens     the classes −1, ε, and generators π of the primes of L over 2, d and each q, give coordinates on
           L(S, 2) = F₂^g. The functionals are the norm, the image mod the line at 2 and at d (by membership in
           the line), and at each q the pair (valuation at the degree-2 prime, symbol at the degree-1 prime).
  law      Sel_2 as the kernel on the relaxed group (direct), as a − v + k − rank M from the classes x_σ of the
           subsets σ (law), and as the corank of B; C is asserted symmetric with zero diagonal.
  check    ellrank at the twist by −m, r₂ + s, for every set of k primes q ≤ Q at the parity of k, at n = 1 and at
           n ≠ 1; at D = +m for the other parity; (257) at k = 1 and the table of (258) at k = 2.
  stats    the law over the sets against the model (φ_q uniform, C uniform alternating) with jackknife errors over the
           primes, against Poonen–Rains, and the matrix c against random symmetric matrices.
  app      L(E^(−m), 1), L / bsd and √(dm) L / Ω from PARI at sets of rank 0 and rank 2.
  stretch  c(q, q') against symmetric features and residue classes, against the splitting of q' in L(√x^(q)), and at the
           two parities.
controls: M with one entry flipped, with the diagonal set to 1, and the rank of (258) applied to the first two primes.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_261.py [--step check|stats|app|stretch]
       [--d 11 ...] [--k 3 4] [--Q 100] [--nsample 1500] [--zonly] [--workers 4]
"""

import argparse
import itertools
import math
import random
import time
from fractions import Fraction
from multiprocessing import get_context

import cypari2
import numpy as np

from inert_255_proof import in_span
from inert_256_fit import local_image, same_class, setup
from inert_257 import CLASSES, arith_step, inert_primes, kummer_class
from inert_weighted import CURVES

DS = (11, 19, 43, 67, 163)
_st = {}


def fund(m):
    return m if m % 4 == 3 else 4 * m


def fund_plus(m):
    return m if m % 4 == 1 else 4 * m


def f2_rank(rows):
    rows = [r for r in rows if r]
    rk = 0
    while rows:
        top = max(rows)
        rows.remove(top)
        rk += 1
        b = top.bit_length() - 1
        rows = [r ^ top if r >> b & 1 else r for r in rows]
        rows = [r for r in rows if r]
    return rk


def f2_solve(rows, rhs, n):
    """a particular solution and a basis of the kernel of the system rows · x = rhs over F₂, x ∈ F₂^n; None if
    inconsistent"""
    aug = [(r, b) for r, b in zip(rows, rhs)]
    piv = {}
    for r, b in aug:
        for c, (pr, pb) in piv.items():
            if r >> c & 1:
                r, b = r ^ pr, b ^ pb
        if r == 0:
            if b:
                return None
            continue
        c = r.bit_length() - 1
        for c2 in list(piv):
            pr, pb = piv[c2]
            if pr >> c & 1:
                piv[c2] = (pr ^ r, pb ^ b)
        piv[c] = (r, b)
    free = [c for c in range(n) if c not in piv]
    part = 0
    for c, (pr, pb) in piv.items():
        if pb:
            part |= 1 << c
    kern = []
    for f in free:
        x = 1 << f
        for c, (pr, pb) in piv.items():
            if pr >> f & 1:
                x |= 1 << c
        kern.append(x)
    return part, kern


def popcount(x):
    return bin(x).count("1")


def f2_inverse(cols, n):
    """the inverse over F₂ of the n × n matrix with the given columns (bitmasks), as a numpy array"""
    rows = [sum((c >> i & 1) << j for j, c in enumerate(cols)) | 1 << (n + i) for i in range(n)]
    for c in range(n):
        piv = next(i for i in range(c, n) if rows[i] >> c & 1)
        rows[c], rows[piv] = rows[piv], rows[c]
        rows = [r ^ rows[c] if i != c and r >> c & 1 else r for i, r in enumerate(rows)]
    return np.array([[r >> (n + j) & 1 for j in range(n)] for r in rows], dtype=np.int64)


def bordered_corank(L):
    """the alternating matrix B = (0 Φ; Φᵀ C) of size a + k, with C any alternating matrix on F₂^k that restricts to the
    form of Step 7 on N: its corank, and whether B is alternating"""
    k, a = len(L["T"]), L["a"]
    cols = list(L["supports"])
    for i in range(k):
        if f2_rank(cols + [1 << i]) > f2_rank(cols):
            cols.append(1 << i)
    assert len(cols) == k
    n = len(L["supports"])
    D = np.zeros((k, k), dtype=np.int64)
    D[:n, :n] = L["C"]
    Q = f2_inverse(cols, k)
    C = Q.T @ D @ Q % 2
    Phi = np.array([[r >> i & 1 for i in range(k)] for r in L["phi"]], dtype=np.int64).reshape(a, k)
    B = np.block([[np.zeros((a, a), dtype=np.int64), Phi], [Phi.T, C]])
    alt = bool((B == B.T).all() and not np.diag(B).any())
    rows = [sum(int(x) << j for j, x in enumerate(r)) for r in B]
    return a + k - f2_rank(rows), alt


class LocalMap:
    """coordinates of a class of L^× modulo squares and modulo a line at v, from membership in the line"""

    def __init__(self, pari, L, line, v):
        self.pari, self.L, self.line, self.v, self.basis = pari, L, line, v, []

    def coords(self, g):
        pari, pol = self.pari, self.L.nf_get_pol()
        for mask in range(1 << len(self.basis)):
            u = g
            for i, b in enumerate(self.basis):
                if mask >> i & 1:
                    u = pari.lift(pari.Mod(u * b, pol))
            if in_span(pari, self.L, self.line, u, self.v):
                return mask
        self.basis.append(g)
        return 1 << (len(self.basis) - 1)


class Engine:
    """L(S, 2) for S = {2, d} ∪ T as F₂^g with explicit functionals, for T inside the pool of inert primes"""

    def __init__(self, pari, d, pool, seed=1):
        self.pari, self.d, self.pool = pari, d, sorted(pool)
        E, a4, a6, Lpol = setup(pari, d)
        self.E, self.a4, self.a6, self.Lpol = E, a4, a6, Lpol
        L = pari.bnfinit(Lpol, 1)
        assert len(L.bnf_get_cyc()) == 0 and int(pari.bnfcertify(L)) == 1
        self.L = L
        rng = random.Random(seed)
        self.line2 = local_image(pari, L, a4, a6, 1, 2, rng)
        for D in CLASSES.values():
            assert all(in_span(pari, L, self.line2, g, 2) for g in local_image(pari, L, a4, a6, D, 2, rng))
        self.lined = {1: local_image(pari, L, a4, a6, 1, d, rng), -1: local_image(pari, L, a4, a6, -1, d, rng)}
        self.maps = {"2": LocalMap(pari, L, self.line2, 2), "d+": LocalMap(pari, L, self.lined[1], d),
                     "d-": LocalMap(pari, L, self.lined[-1], d)}
        self.gens, self.names, self.table = [], [], []
        for u in [pari(-1)] + [pari.lift(pari.nfbasistoalg(L, u)) for u in L.bnf_get_fu()]:
            self.add(u, "unit")
        for p in (2, d):
            for pr in pari.idealprimedec(L, p):
                self.add(self.prime_gen(pr), p)
        assert len(self.gens) == 5
        self.qgens = {}
        for q in self.pool:
            self.qgens[q] = len(self.gens)
            for pr in sorted(pari.idealprimedec(L, q), key=lambda x: int(x[3])):
                self.add(self.prime_gen(pr), q)
        self.m = {q: self.m_q(q) for q in self.pool}

    def prime_gen(self, pr):
        pari, L = self.pari, self.L
        g = pari.lift(pari.nfbasistoalg(L, pari.bnfisprincipal(L, pr, 1)[1]))
        assert abs(int(pari.norm(pari.Mod(g, L.nf_get_pol())))) == int(pari.idealnorm(L, pr))
        return g

    def prime_pair(self, q):
        pari = self.pari
        prs = sorted(pari.idealprimedec(self.L, q), key=lambda x: int(x[3]))
        assert [(int(p[2]), int(p[3])) for p in prs] == [(1, 1), (1, 2)]
        return prs

    def symbols(self, g, q):
        """(v₁, χ₁, v₂, χ₂) of g at the degree-1 and degree-2 primes over q: valuations and symbols of the unit parts"""
        pari, L = self.pari, self.L
        out = []
        for pr in self.prime_pair(q):
            v = int(pari.nfeltval(L, g, pr))
            u = g / pari(q) ** v
            out += [v, 0 if int(pari.nfislocalpower(L, pr, u, 2)) else 1]
        return out[0], out[1], out[2], out[3]

    def add(self, g, tag):
        pari, L = self.pari, self.L
        nrm = int(pari.norm(pari.Mod(g, L.nf_get_pol())))
        row = {"N": nrm, "k2": self.maps["2"].coords(g), "d+": self.maps["d+"].coords(g),
               "d-": self.maps["d-"].coords(g)}
        row["at"] = {q: self.symbols(g, q) for q in self.pool} if hasattr(self, "pool") else {}
        self.gens.append(g)
        self.names.append(tag)
        self.table.append(row)

    def m_q(self, q):
        """m_q = [f'(θ_1) is a nonsquare mod q]: the symbol of the class of the point of order 2 over Q_q at the
        degree-1 prime"""
        pari = self.pari
        fp = pari.lift(pari.Mod(3 * pari("t") ** 2 + self.a4, self.Lpol))
        v1, c1, _, _ = self.symbols(fp, q)
        assert v1 % 2 == 0
        return c1

    def idx(self, T):
        out = list(range(5))
        for q in sorted(T):
            out += [self.qgens[q], self.qgens[q] + 1]
        return out

    def rows(self, T, s, conditions):
        """the functionals as bitmask rows over the generators idx(T); conditions picks the groups"""
        idx = self.idx(T)
        tb = [self.table[i] for i in idx]
        rows = []
        primes = [-1, 2, self.d] + sorted(T)
        for r in primes:
            row = 0
            for j, t in enumerate(tb):
                n = t["N"]
                e = (1 if n < 0 else 0) if r == -1 else self.val(n, r)
                row |= (e & 1) << j
            rows.append(row)
        for key in ("k2",) if s == 0 else ("k2", "d+" if s == 1 else "d-"):
            nb = max([t[key].bit_length() for t in tb] + [0])
            for b in range(nb):
                rows.append(sum((t[key] >> b & 1) << j for j, t in enumerate(tb)))
        for q in conditions:
            rows.append(sum((t["at"][q][1] ^ (self.m[q] & (t["at"][q][2] & 1))) << j for j, t in enumerate(tb)))
        return rows, len(idx)

    @staticmethod
    def val(n, p):
        n = abs(n)
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        return e

    def check_norms(self, T):
        S = {2, self.d} | set(T)
        for i in self.idx(T):
            n = abs(self.table[i]["N"])
            for p in S:
                while n % p == 0:
                    n //= p
            assert n == 1

    def relaxed(self, T, s):
        """a basis of S^T as masks over idx(T): classes of L(S, 2) with square norm and the conditions of A at 2, d"""
        self.check_norms(T)
        rows, n = self.rows(T, s, ())
        sol = f2_solve(rows, [0] * len(rows), n)
        return sol[1]

    def sel(self, T, s):
        rows, n = self.rows(T, s, sorted(T))
        return f2_solve(rows, [0] * len(rows), n)[1]

    def at(self, x, T, q):
        """(v₁, χ₁, v₂) of the class x, a mask over idx(T), at q"""
        idx = self.idx(T)
        v1 = c1 = v2 = 0
        for j, i in enumerate(idx):
            if x >> j & 1:
                a = self.table[i]["at"][q]
                v1 ^= a[0] & 1
                c1 ^= a[1]
                v2 ^= a[2] & 1
        return v1, c1, v2

    def ur(self, x, T, qs):
        """the unramified coordinates u(x)_q = χ₁ + m_q v₂ for q in qs"""
        out = []
        for q in qs:
            v1, c1, v2 = self.at(x, T, q)
            assert v1 == 0
            out.append(c1 ^ (self.m[q] & v2))
        return out

    def lam(self, x, T, qs):
        return [self.at(x, T, q)[2] for q in qs]

    def ramified(self, sig, s):
        """x_σ: a class of S^σ with λ_q = 1 at every q of σ, as a mask over idx(σ); unique modulo A"""
        sig = sorted(sig)
        R = self.relaxed(sig, s)
        lam = [[self.at(r, sig, q)[2] for r in R] for q in sig]
        sol = f2_solve([sum(b << j for j, b in enumerate(row)) for row in lam], [1] * len(sig), len(R))
        assert sol is not None and len(sol[1]) == len(self.relaxed((), s))
        x = 0
        for b in range(len(R)):
            if sol[0] >> b & 1:
                x ^= R[b]
        return x

    def element(self, x, T):
        """the element of L^× of the mask x over idx(T)"""
        u = self.pari(1)
        for j, g in enumerate(self.idx(T)):
            if x >> j & 1:
                u = self.pari.lift(self.pari.Mod(u * self.gens[g], self.Lpol))
        return u

    def law(self, T, s):
        """a, v, M and the data of the classes x_σ: the dimension of Sel_2 as a − v + k − rank M"""
        T = sorted(T)
        k = len(T)
        A = self.relaxed((), s)
        a = len(A)
        phi = []
        for x in A:
            row = 0
            for i, q in enumerate(T):
                v1, c1, v2 = self.at(x, (), q)
                assert v1 == 0 and v2 == 0
                row |= c1 << i
            phi.append(row)
        v = f2_rank(list(phi))
        basis = f2_solve(phi, [0] * a, k)[1] if a else [1 << i for i in range(k)]
        assert len(basis) == k - v
        xrows, sizes, supports = [], [], []
        for y in basis:
            sig = [q for i, q in enumerate(T) if y >> i & 1]
            x = self.ramified(sig, s)
            u = self.ur(x, sig, T)
            xrows.append(sum(b << i for i, b in enumerate(u)))
            sizes.append(len(sig))
            supports.append(y)
        n = len(basis)
        cm = [[popcount(xrows[b] & supports[bb]) & 1 for bb in range(n)] for b in range(n)]
        assert all(cm[b][bb] == cm[bb][b] for b in range(n) for bb in range(n)), cm
        assert all(cm[b][b] == 0 for b in range(n)), cm
        rk = f2_rank(phi + xrows)
        out = dict(a=a, v=v, dim=a - v + k - rk, M=phi + xrows, phi=phi, X=xrows, C=cm, sizes=sizes, T=T,
                   supports=supports)
        out["border"], alt = bordered_corank(out)
        assert alt and out["border"] == out["dim"], (T, out["border"], out["dim"])
        return out


def in_2e(pari, d, P, q):
    """P_E ∈ 2E(F_q): the 2-part of E(F_q) of order q + 1 is cyclic as Frob_q is a transposition of V"""
    if int(pari.denominator(P[0])) % q == 0:
        return True
    Eq = pari.ellinit(CURVES[d], q)
    assert int(pari.ellcard(Eq)) == q + 1
    k = 0
    while (q + 1) >> (k + 1) << (k + 1) == q + 1:
        k += 1
    z = pari.ellmul(Eq, pari([pari.Mod(P[0], q), pari.Mod(P[1], q)]), (q + 1) >> min(1, k))
    return len(z) == 1


def base_step(en):
    """a for both parities, ξ_E, and the lines at q: ℓ_q has a class of valuation 1 at the degree-2 prime and symbol
    m_q at the degree-1 prime, the same for D = q and q ε; the unramified line of E has symbol 1"""
    pari, d = en.pari, en.d
    A = {s: en.relaxed((), s) for s in (1, -1)}
    a = {s: len(A[s]) for s in A}
    assert a[1] == 1 and a[-1] == (2 if d in (43, 163) else 0)
    xi, P = kummer_class(pari, d, en.Lpol)
    Lnf = pari.nfinit(en.Lpol)
    u = en.element(A[1][0], ())
    assert same_class(pari, Lnf, xi, u)
    rng = random.Random(2)
    for q in en.pool:
        eps = next(e for e in range(2, q) if int(pari.kronecker(e, q)) == -1)
        for D in (q, q * eps):
            ln = local_image(pari, en.L, en.a4, en.a6, D, q, rng)
            assert len(ln) == 1
            v1, c1, v2, _ = en.symbols(ln[0], q)
            assert v1 % 2 == 0 and v2 % 2 == 1 and c1 == en.m[q], (q, D, v1, c1, v2, en.m[q])
        for D in (1, eps):
            ln = local_image(pari, en.L, en.a4, en.a6, D, q, rng)
            v1, c1, v2, _ = en.symbols(ln[0], q)
            assert len(ln) == 1 and v1 % 2 == 0 and v2 % 2 == 0 and c1 == 1
    in2e = {q: in_2e(pari, d, P, q) for q in en.pool}
    bad = [q for q in en.pool if (en.law((q,), 1)["v"] == 0) != in2e[q]]
    assert not bad
    print(f"base, d = {d}: a = {a[1]} for k odd (A = ⟨ξ_E⟩, ξ_E = class of the generator) and a = {a[-1]} for k even "
          f"(A = A⁻); at the {len(en.pool)} inert q ≤ {en.Q}: ℓ_q is spanned by a class of valuation 1 at the "
          f"degree-2 prime and symbol m_q at the degree-1 prime, for D = q and q ε, the unramified line has symbol 1; "
          f"m_q = 1 at {sum(en.m.values())}; φ_q(ξ_E) = 0 exactly where P_E ∈ 2E(F_q), exceptions {bad}", flush=True)
    return a, in2e


def init(d, mem):
    pari = cypari2.Pari()
    pari.allocatemem(mem)
    E = pari.ellinit(CURVES[d])
    _st.update(pari=pari, E=E, er=pari.ellrankinit(E), d=d)


def twist_ranks(ms):
    pari, E, er = _st["pari"], _st["E"], _st["er"]
    out = []
    for m in ms:
        F = pari.ellinit(pari.elltwist(E, -m))
        fb = 0
        try:
            r = pari.ellrank([er, F])
        except cypari2.PariError:
            r = pari.ellrank(F)
            fb = 1
        out.append((m, int(r[1]) + int(r[2]), fb))
    return out


def ranks(pool, ms):
    ms = sorted(set(ms))
    chunks = [ms[i::32] for i in range(32)]
    res = [r for part in pool.imap_unordered(twist_ranks, chunks) for r in part]
    return {m: r for m, r, fb in res}, sum(fb for *_, fb in res)


def dim_from(a, v, k, rows):
    return a - v + k - f2_rank(list(rows))


def controls(L, k):
    """the predictions of the three controls from the data of law(T)"""
    a, v, phi, X = L["a"], L["v"], L["phi"], L["X"]
    flip = list(phi) + list(X)
    j = len(phi) if X else 0
    flip[j] ^= 1 << (1 if k > 1 and X else 0)
    diag = list(phi) + [x ^ (y & -y) for x, y in zip(X, L["supports"])]
    return dim_from(a, v, k, flip), dim_from(a, v, k, diag)


def n_list(cell, T, rng, count=3):
    ps = [p for p in cell if p not in T and p < 400]
    ns = [rng.choice(ps) for _ in range(count - 1)] + [rng.choice(ps) * rng.choice(ps)]
    return [n for n in ns if n > 1 and all(n % (p * p) for p in ps[:30])]


def check_k(en, pool, k, sets, cell, a_of, workers_pool, rng, Q, zonly=False):
    s = 1 if k % 2 else -1
    laws = {T: en.law(T, s) for T in sets}
    direct = {T: len(en.sel(T, s)) for T in sets}
    assert all(laws[T]["dim"] == direct[T] for T in sets)
    ms = {T: fund(prod(T)) for T in sets}
    jobs = {}
    for T in sets:
        for n in n_list(cell, T, rng):
            jobs[(T, n)] = fund(prod(T) * n)
    plus = {T: -fund_plus(prod(T)) for T in sets[:400]}
    got, fb1 = ranks(workers_pool, list(ms.values()) + list(jobs.values()) + list(plus.values()))
    law_plus = {T: en.law(T, -s)["dim"] for T in plus}
    bad_plus = [T for T in plus if law_plus[T] != got[plus[T]]]
    assert not bad_plus, bad_plus
    bad = [(T, laws[T]["dim"], got[ms[T]]) for T in sets if laws[T]["dim"] != got[ms[T]]]
    badn = [(T, n, laws[T]["dim"], got[m]) for (T, n), m in jobs.items() if laws[T]["dim"] != got[m]]
    hist = {}
    for T in sets:
        key = (laws[T]["v"], laws[T]["dim"])
        hist[key] = hist.get(key, 0) + 1
    big = max(max(laws[T]["sizes"], default=0) for T in sets)
    assert all(laws[T]["border"] == laws[T]["dim"] for T in sets)
    pair_only = sum(1 for T in sets if k > 2 and en.law(T[:2], -1)["dim"] != got[ms[T]]) if k > 2 else "n/a"
    ctl = {"flip": 0, "diag": 0}
    for T in sets:
        f, g = controls(laws[T], k)
        ctl["flip"] += f != got[ms[T]]
        ctl["diag"] += g != got[ms[T]]
    if k == 1:
        assert all(laws[T]["dim"] == (2 if laws[T]["v"] == 0 else 0) for T in sets)
        print(f"(257), d = {en.d}: k = 1 gives rank 2 exactly where φ_q(ξ_E) = 0 (P_E ∈ 2E(F_q)), 0 elsewhere, at all "
              f"{len(sets)} primes q ≤ {Q}", flush=True)
    if k == 2:
        for T in sets:
            L = laws[T]
            c = L["C"][0][1] if L["v"] == 0 else None
            want = (2 if c == 0 else 0) if L["a"] == 0 else {2: 0, 1: 2}.get(L["v"], 4 if c == 0 else 2)
            assert L["dim"] == want, (T, L["a"], L["v"], c, L["dim"])
        print(f"(258), d = {en.d}: k = 2 reproduces the table of (258) (a, v, c) at all {len(sets)} pairs q ≤ {Q}",
              flush=True)
    zt = ", φ_q = 0 at each prime" if zonly else ""
    print(f"check, d = {en.d}, k = {k}: {len(sets)} sets of primes q ≤ {Q}{zt}, parity {'odd' if s == 1 else 'even'}: "
          f"law = kernel on S^T = r₂ + s at all but {len(bad)}; (v, dimension): {sorted(hist.items())}; classes x_σ "
          f"used have |σ| ≤ {big}; the corank of the alternating matrix (0 Φ; Φᵀ C) of size a + k is the dimension at "
          f"all of them; {len(jobs)} twists by n ≠ 1 (n a prime or a product of two primes of the cell), "
          f"failures {len(badn)}; ellrank fallbacks {fb1}", flush=True)
    print(f"both signs, d = {en.d}, k = {k}: the twists by D = +m (m or 4m, D fundamental) of {len(plus)} of these "
          f"sets have the dimension of the law at the other parity (−s): failures {len(bad_plus)}", flush=True)
    print(f"controls, d = {en.d}, k = {k}, failures of {len(sets)} sets: one entry of M flipped {ctl['flip']}, "
          f"diagonal set to 1 {ctl['diag']}, (258) applied to the first two primes {pair_only}", flush=True)
    assert not bad and not badn and ctl["flip"] > 0 and ctl["diag"] > 0
    return laws, got, ms


def prod(T):
    r = 1
    for q in T:
        r *= q
    return r


def run_d(d, ks, Q, workers, t0, nsample, zonly=False):
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    pari.setrand(1)
    pool = inert_primes(pari, d, Q)
    en = Engine(pari, d, pool)
    en.Q = Q
    arith_step(pari, d, en.Lpol, max(Q, 1000))
    a, in2e = base_step(en)
    from inert_256_fit import cell_prime_table
    _, cell = cell_prime_table(pari, en.E, d, 400)
    cell = sorted(cell)
    rng = random.Random(d)
    results = {}
    with get_context("spawn").Pool(workers, initializer=init, initargs=(d, 4 * 10 ** 8)) as wp:
        for k in ks:
            s = 1 if k % 2 else -1
            zpool = [q for q in pool if en.law((q,), s)["v"] == 0] if zonly else pool
            sets = list(itertools.combinations(zpool, k))
            if len(sets) > nsample:
                sets = sorted(rng.sample(sets, nsample))
            results[k] = check_k(en, pool, k, sets, cell, a, wp, rng, Q, zonly)
    print(f"d = {d} done, {time.time() - t0:.0f} s", flush=True)
    return results




def alt_counts(n):
    """the number of alternating n × n matrices over F₂ of each corank"""
    out = {}
    for r in range(n // 2 + 1):
        num = 1
        for i in range(2 * r):
            num *= 2 ** (n - i) - 1
        den = 1
        for i in range(1, r + 1):
            den *= 2 ** (2 * i) - 1
        out[n - 2 * r] = Fraction(2 ** (r * (r - 1)) * num, den)
    assert sum(out.values()) == 2 ** (n * (n - 1) // 2)
    return out


def model_dist(a, k):
    """dim Sel_2 when each φ_q is uniform in A* = F₂^a, independently, and C is a uniform alternating matrix on N"""
    out = {}
    for cols in itertools.product(range(2 ** a), repeat=k):
        rows = [sum((c >> j & 1) << i for i, c in enumerate(cols)) for j in range(a)]
        v = f2_rank(rows)
        for cor, num in alt_counts(k - v).items():
            key = a - v + cor
            out[key] = out.get(key, 0) + Fraction(num, 2 ** ((k - v) * (k - v - 1) // 2)) / 2 ** (a * k)
    assert sum(out.values()) == 1
    return out


def pr_limit(parity):
    """Poonen–Rains (Prop. 2.6(f)): a_j = c ∏_{i ≤ j} 2/(2^i − 1), c = ∏_{j ≥ 0} (1 + 2^{−j})^{−1}, conditioned on the
    parity of j"""
    c = 1.0
    for j in range(60):
        c /= 1 + 2.0 ** (-j)
    a, p = [], c
    for j in range(40):
        if j:
            p *= 2 / (2 ** j - 1)
        a.append(p)
    tot = sum(x for j, x in enumerate(a) if j % 2 == parity)
    return {j: x / tot for j, x in enumerate(a) if j % 2 == parity and x / tot > 1e-6}


def pr_finite(n):
    """PR Proposition 2.6(c): dim(Z ∩ W) for uniform maximal isotropic Z in a hyperbolic space of dimension 2n is a
    sum of independent Bernoulli variables B_i, Pr(B_i = 1) = 1 / (2^{i−1} + 1); the law conditioned on the parity"""
    dist = {0: Fraction(1)}
    for i in range(1, n + 1):
        p = Fraction(1, 2 ** (i - 1) + 1)
        new = {}
        for j, w in dist.items():
            new[j] = new.get(j, 0) + w * (1 - p)
            new[j + 1] = new.get(j + 1, 0) + w * p
        dist = new
    return dist


def cmatrix(en, s):
    """Z = the q with φ_q = 0 and the symmetric matrix c(q, q') on Z at parity s, from the class x^(q) of S^(q)"""
    Z = [q for q in en.pool if en.law((q,), s)["v"] == 0]
    c = {}
    for q in Z:
        x = en.ramified((q,), s)
        assert en.ur(x, (q,), [q]) == [0]
        for q2 in Z:
            if q2 != q:
                c[q, q2] = en.ur(x, (q,), [q2])[0]
    assert all(c[q, q2] == c[q2, q] for q, q2 in c)
    return Z, c


def corank_fractions(cm, k):
    """the fraction of k-subsets of the index set whose principal submatrix of cm has each corank"""
    n = len(cm)
    idx = np.array(list(itertools.combinations(range(n), k)))
    if k == 2:
        cor = np.where(cm[idx[:, 0], idx[:, 1]] == 0, 2, 0)
    elif k == 3:
        z = (cm[idx[:, 0], idx[:, 1]] | cm[idx[:, 0], idx[:, 2]] | cm[idx[:, 1], idx[:, 2]]) == 0
        cor = np.where(z, 3, 1)
    else:
        e = [cm[idx[:, i], idx[:, j]] for i, j in itertools.combinations(range(4), 2)]
        pf = (e[0] & e[5]) ^ (e[1] & e[4]) ^ (e[2] & e[3])
        z = np.zeros(len(idx), dtype=bool) | ((e[0] | e[1] | e[2] | e[3] | e[4] | e[5]) == 0)
        cor = np.where(pf == 1, 0, np.where(z, 4, 2))
    keys = sorted(alt_counts(k))
    return {j: float(np.mean(cor == j)) for j in keys}


def stats_c(en, s, ks, mc, rng_seed=1):
    Z, c = cmatrix(en, s)
    n = len(Z)
    cm = np.zeros((n, n), dtype=np.int64)
    for i, q in enumerate(Z):
        for j, q2 in enumerate(Z):
            if i != j:
                cm[i, j] = c[q, q2]
    dens = cm.sum() / (n * (n - 1)) if n > 1 else float("nan")
    rs = np.random.RandomState(rng_seed)
    out = [f"parity {'odd' if s == 1 else 'even'}: |Z| = {n} primes q ≤ {max(en.pool)}, c symmetric, density of c = 1 "
           f"{dens:.3f}"]
    for k in ks:
        if n < k + 2:
            continue
        obs = corank_fractions(cm, k)
        draws = []
        for _ in range(mc):
            u = np.triu(rs.randint(0, 2, (n, n)), 1)
            draws.append(corank_fractions(u + u.T, k))
        exact = {j: float(x / 2 ** (k * (k - 1) // 2)) for j, x in alt_counts(k).items()}
        cells = []
        for j in sorted(exact):
            arr = np.array([dr[j] for dr in draws])
            z = (obs[j] - arr.mean()) / max(arr.std(), 1e-12)
            cells.append(f"corank {j}: {obs[j]:.3f} (alt. {exact[j]:.3f}, null {arr.mean():.3f} ± {arr.std():.3f}, "
                         f"z = {z:+.1f})")
        out.append(f"k = {k}, {len(list(itertools.combinations(range(n), k)))} subsets: " + "; ".join(cells))
    return out, Z, c


def stats_d(d, Qs, nsample, mc, ks):
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    pool = inert_primes(pari, d, Qs)
    en = Engine(pari, d, pool)
    rng = random.Random(d)
    assert all(model_dist(1, k) == {j: Fraction(x, 2 ** (k * (k + 1) // 2)) for j, x in alt_counts(k + 1).items()}
               for k in (1, 3, 5))
    print(f"stats, d = {d}: pool of {len(pool)} inert q ≤ {Qs}", flush=True)
    for k in ks:
        s = 1 if k % 2 else -1
        a = len(en.relaxed((), s))
        sets = list(itertools.combinations([q for q in pool if q <= 200], k))
        if len(sets) > nsample:
            sets = sorted(rng.sample(sets, nsample))
        dims = {T: len(en.sel(T, s)) for T in sets}
        keys = sorted(set(dims.values()) | set(model_dist(a, k)))
        mod = model_dist(a, k)
        obs = {j: sum(1 for x in dims.values() if x == j) / len(sets) for j in keys}
        ps = sorted({q for T in sets for q in T})
        jack = {}
        for j in keys:
            th = []
            for p in ps:
                rest = [T for T in sets if p not in T]
                th.append(sum(1 for T in rest if dims[T] == j) / len(rest))
            mean = sum(th) / len(th)
            jack[j] = (((len(th) - 1) / len(th)) * sum((x - mean) ** 2 for x in th)) ** 0.5
        cells = [f"{j}: {obs[j]:.3f} ± {jack[j]:.3f} (model {float(mod.get(j, 0)):.3f})" for j in keys]
        if k == 3 and len(sets) == len(list(itertools.combinations([q for q in pool if q <= 200], 3))):
            z = sum(1 for q in pool if q <= 200 and en.law((q,), 1)["v"] == 0)
            n4 = sum(1 for x in dims.values() if x == 4)
            npool = len({q for T in sets for q in T})
            cells.append(f"dimension 4 needs φ = 0 at all three primes and C = 0: {z} of the {npool} primes have "
                         f"φ_q(ξ_E) = 0, C({z}, 3) / 8 = {math.comb(z, 3) / 8:.1f} sets expected, {n4} observed")
        print(f"stats, d = {d}, k = {k}, a = {a}: {len(sets)} sets, dim Sel_2 (observed ± jackknife over primes, "
              f"model): "
              + "; ".join(cells), flush=True)
    for s in (-1, 1):
        lines, Z, c = stats_c(en, s, (2, 3, 4), mc)
        for ln in lines:
            print(f"stats c, d = {d}, {ln}", flush=True)


def app_init(d, mem):
    pari = cypari2.Pari()
    pari.allocatemem(mem)
    E = pari.ellinit(CURVES[d])
    _st.update(pari=pari, E=E, d=d)


def app_job(args):
    """L(E^(−m), 1), the quotient L / bsd, and √(dm) L / Ω as a rational"""
    m, = args
    try:
        return app_value(m)
    except cypari2.PariError as e:
        return m, None, None, False, None, False, f"PARI error: {str(e)[:80]}"


def app_value(m):
    pari, E, d = _st["pari"], _st["E"], _st["d"]
    Em = pari.ellminimalmodel(pari.ellinit(pari.elltwist(E, -m)))
    L = pari.ellL1(Em, 0)
    q = L / pari.ellbsd(Em)
    R = pari.sqrt(d * m) * L / E.omega()[0]
    r = pari.bestappr(R, 10 ** 8)
    ok = abs(float(R - r)) < 1e-12 * max(1.0, abs(float(R)))
    qi = int(pari.round(q))
    isint = abs(float(q - qi)) < 1e-8 * max(1.0, abs(float(q)))
    return m, float(L), qi, isint, int(pari.valuation(r, 2)) if r else None, ok, str(r)


def application(d, Q, per, workers, bound=10 ** 5):
    """twists with |D| ≤ min(10⁵, 2.8·10⁶ / d): beyond that ellL1 needs a PARI stack above 1.1 GB"""
    bound = min(bound, 28 * 10 ** 5 // d)
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    pool = inert_primes(pari, d, Q)
    en = Engine(pari, d, pool)
    from inert_256_fit import cell_prime_table
    _, cell = cell_prime_table(pari, en.E, d, 400)
    cell = sorted(cell)
    rng = random.Random(d + 7)
    picks = {}
    small = bound
    for k in (1, 2, 3, 4):
        s = 1 if k % 2 else -1
        by = {0: [], 2: []}
        for T in itertools.combinations(pool, k):
            if fund(prod(T)) > bound:
                continue
            dm = len(en.sel(T, s))
            if dm in by:
                by[dm].append(T)
        for dm, lst in by.items():
            rng.shuffle(lst)
            low = [T for T in lst if fund(prod(T)) <= small]
            high = [T for T in lst if fund(prod(T)) > small]
            for T in low[:per[dm]] + high[:2]:
                n = 1
                if rng.random() < 0.4:
                    ps = [p for p in cell if p not in T and fund(prod(T) * p) <= small]
                    if ps:
                        n = rng.choice(ps)
                m = fund(prod(T) * n)
                if m <= bound:
                    picks[m] = (k, dm, T, n)
    t0 = time.time()
    with get_context("spawn").Pool(workers, initializer=app_init, initargs=(d, 11 * 10 ** 8)) as wp:
        res = wp.map(app_job, [(m,) for m in sorted(picks)], chunksize=1)
    rows = {}
    errs = [x for x in res if x[1] is None]
    assert not errs, errs
    for m, L, qi, isint, v2, ok, r in res:
        k, dm, T, n = picks[m]
        rows.setdefault((k, dm), []).append((m, L, qi, isint, v2, ok, r))
    out = {}
    for (k, dm), lst in sorted(rows.items()):
        odd = sum(1 for x in lst if x[3] and x[2] % 2 == 1)
        nz = sum(1 for x in lst if x[1] > 1e-20)
        vals = {}
        for x in lst:
            vals[x[4]] = vals.get(x[4], 0) + 1
        out[k, dm] = (len(lst), nz, odd, vals, all(x[5] for x in lst))
        print(f"application, d = {d}, k = {k}, dim Sel_2 = {dm}: {len(lst)} twists with m ≤ {bound}, "
              f"largest m {max(x[0] for x in lst)}; L(E^(−m), 1) ≠ 0 at {nz}; L / bsd an odd integer at {odd}; "
              f"v₂(√(dm) L / Ω) counts {sorted(vals.items(), key=str)}; √(dm) L / Ω rational at "
              f"{sum(1 for x in lst if x[5])} of {len(lst)}", flush=True)
        if dm == 0:
            assert nz == len(lst) and odd == len(lst) and len(vals) >= 1
        else:
            assert odd < len(lst)
    print(f"application, d = {d}: {len(picks)} twists, {time.time() - t0:.0f} s", flush=True)
    return out


def frob_test(en, Z, c, s, rs, count=120):
    """c(q, q') = 0 exactly when the degree-1 prime over q' splits in L(√x^(q)): checked with the relative extension"""
    pari = en.pari
    done = bad = 0
    pairs = [(q, q2) for q in Z for q2 in Z if q != q2]
    for i in rs.choice(len(pairs), min(count, len(pairs)), replace=False):
        q, q2 = pairs[i]
        u = en.element(en.ramified((q,), s), (q,))
        rnf = pari.rnfinit(en.L, pari("y") ** 2 - u)
        n = len(pari.rnfidealprimedec(rnf, en.prime_pair(q2)[0]))
        done += 1
        bad += (n == 2) != (c[q, q2] == 0)
    print(f"stretch, d = {en.d}, parity {'odd' if s == 1 else 'even'}: the degree-1 prime over q' splits in the sextic "
          f"L(√x^(q)) exactly where c(q, q') = 0, at {done} pairs of Z, exceptions {bad}", flush=True)
    assert not bad


def stretch(d, Q, perms=200, seed=3):
    """c(q, q') against symmetric features of (q, q') and against its residue classes"""
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    pool = inert_primes(pari, d, Q)
    en = Engine(pari, d, pool)
    w2 = en.relaxed((), 0)
    span = f2_rank(en.relaxed((), 1) + en.relaxed((), -1))
    assert f2_rank(w2) == span, (len(w2), span)
    print(f"stretch, d = {d}: the classes of W with the condition at 2 only have dimension {len(w2)}, the dimension of "
          f"A_+ + A_- ({len(en.relaxed((), 1))} and {len(en.relaxed((), -1))})", flush=True)
    P = pari.ellrank(en.E)[3][0]
    g = {q: int(in_2e(pari, d, P, q)) for q in pool}
    rs = np.random.RandomState(seed)
    for s in (-1, 1):
        Z, c = cmatrix(en, s)
        pairs = [(q, q2) for q, q2 in itertools.combinations(Z, 2)]
        if len(pairs) < 60:
            print(f"stretch, d = {d}, parity {'odd' if s == 1 else 'even'}: only {len(pairs)} pairs", flush=True)
            continue
        y = np.array([c[p] for p in pairs], dtype=np.int64)
        frob_test(en, Z, c, s, rs)
        if s == 1:
            Zm, cm = cmatrix(en, -1)
            common = [(q, q2) for q, q2 in pairs if q in Zm and q2 in Zm]
            same = sum(c[p] == cm[p] for p in common)
            print(f"stretch, d = {d}: c at parity odd and parity even on the {len(common)} pairs of primes q, q' ≤ {Q} "
                  f"with φ = 0 at both parities: equal at {same}", flush=True)
            assert same == len(common)

        def kro(a, b):
            return int(pari.kronecker(a, b))

        bits = {"m": lambda q: en.m[q], "q%4": lambda q: int(q % 4 == 3), "(2/q)": lambda q: int(kro(2, q) == -1),
                "(3/q)": lambda q: int(kro(3, q) == -1), "(5/q)": lambda q: int(kro(5, q) == -1),
                "g": lambda q: g[q]}
        feats = {"(q*/q')": np.array([int(kro((-1) ** ((q - 1) // 2) * q, q2) == -1) for q, q2 in pairs])}
        for nm, f in bits.items():
            feats[f"{nm}+{nm}'"] = np.array([f(q) ^ f(q2) for q, q2 in pairs])
            feats[f"{nm}·{nm}'"] = np.array([f(q) & f(q2) for q, q2 in pairs])
        names = list(feats)
        mat = np.array([feats[n] for n in names] + [np.ones(len(pairs), dtype=np.int64)], dtype=bool)
        combos = np.zeros((1, len(pairs)), dtype=bool)
        for f in mat:
            combos = np.vstack([combos, combos ^ f])

        def best_agree(yy):
            ag = (combos == yy.astype(bool)).mean(axis=1)
            ag = np.maximum(ag, 1 - ag)
            return float(ag.max()), int(ag.argmax())

        best = best_agree(y)
        null = [best_agree(rs.permutation(y))[0] for _ in range(20)]
        best = (best[0], best[1])
        used = [(names + ["1"])[j] for j in range(len(mat)) if best[1] >> j & 1]
        single = {n: max(np.mean(feats[n] == y), np.mean(feats[n] != y)) for n in names}
        top = sorted(single.items(), key=lambda kv: -kv[1])[:3]
        print(f"stretch, d = {d}, parity {'odd' if s == 1 else 'even'}: {len(pairs)} pairs of Z, c = 1 at "
              f"{y.mean():.3f}; best F₂-combination of {len(names)} symmetric features agrees at {best[0]:.3f} "
              f"({used}), "
              f"permuted labels {np.mean(null):.3f} ± {np.std(null):.3f}; "
              f"best single features " + ", ".join(f"{n} {v:.3f}" for n, v in top), flush=True)
        for mu in (3, 4, 5, 7, 8, 12, 16, 24, 32, d, 4 * d, 8 * d):
            grp = {}
            for (q, q2), yy in zip(pairs, y):
                key = tuple(sorted((q % mu, q2 % mu)))
                grp.setdefault(key, [0, 0])[yy] += 1
            pur = sum(max(v) for v in grp.values()) / len(pairs)
            nul = []
            for _ in range(perms):
                yp = rs.permutation(y)
                gg = {}
                for (q, q2), yy in zip(pairs, yp):
                    gg.setdefault(tuple(sorted((q % mu, q2 % mu))), [0, 0])[yy] += 1
                nul.append(sum(max(v) for v in gg.values()) / len(pairs))
            z = (pur - np.mean(nul)) / max(np.std(nul), 1e-9)
            if mu in (4, 8, 24, d, 8 * d):
                print(f"stretch, d = {d}, parity {'odd' if s == 1 else 'even'}: classes of (q, q') mod {mu}: "
                      f"{len(grp)} classes, purity {pur:.3f}, permuted {np.mean(nul):.3f} ± {np.std(nul):.3f}, "
                      f"z = {z:+.1f}",
                      flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--step", choices=("check", "stats", "app", "stretch"), default="check")
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--k", type=int, nargs="*", default=[1, 2, 3, 4, 5, 6])
    ap.add_argument("--Q", type=int, default=100)
    ap.add_argument("--nsample", type=int, default=1500)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--zonly", action="store_true", help="check only the sets with φ_q = 0 at every prime (v = 0)")
    a = ap.parse_args()
    t0 = time.time()
    for d in a.d:
        if a.step == "check":
            run_d(d, a.k, a.Q, a.workers, t0, a.nsample, a.zonly)
        elif a.step == "stats":
            if d == a.d[0]:
                for k in (3, 4):
                    fin = pr_finite(k)
                    par = sum(w for j, w in fin.items() if j % 2 == k % 2)
                    print(f"stats PR, k = {k}: Poonen–Rains Prop. 2.6(c) finite law of dim(Z ∩ W), conditioned on "
                          f"parity {k % 2}: " + ", ".join(f"{j}: {float(w / par):.4f}" for j, w in sorted(fin.items())
                                                    if j % 2 == k % 2) + "; random alternating matrix, corank: "
                          + ", ".join(f"{j}: {float(w / 2 ** (k * (k - 1) // 2)):.4f}"
                                      for j, w in sorted(alt_counts(k).items())), flush=True)
                for par in (0, 1):
                    print(f"stats PR, limit k → ∞, parity {par} (Prop. 2.6(f) conditioned): "
                          + ", ".join(f"{j}: {w:.4f}" for j, w in pr_limit(par).items()), flush=True)
            stats_d(d, a.Q, a.nsample, 200, [k for k in a.k if k in (3, 4)])
        elif a.step == "app":
            application(d, a.Q, {0: 20, 2: 6}, min(a.workers, 2))
        else:
            stretch(d, a.Q)
    print(f"total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
