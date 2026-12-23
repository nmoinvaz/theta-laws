"""The local term at 2 of the laws (256), (259), (262): b_2 is a Hilbert symbol at 2 in all three types.

Notation of inert_262.py and proofs/inert-local2.md. For a set T of k inert primes, an entry (i, j) of the pairing
matrix M_c, a basis (ξ, ξ') of the plane ⟨ξ_i, ξ_j⟩ and α ∈ F_ξ(S, 2) with N_{F/L}(α) ≡ ξ', F = L(√ξ), the
coefficient of x_2 = [n ≡ ±3 mod 8] in M_c(i, j) is a_2 = inv_2(ψ_K ∪ b + c* ∪ ξ') at 2 (Φ_2(D, D*) of Step 2 of (262)).
The claim, with 𝔓 a prime of F over 2 and z_0 ∈ F ⊗ L_w with N(z_0) = −d in L_w:

  A   ξ trivial at 2:        b_2 = [(−d, α)_𝔓 = −1] = [v_𝔓(α) odd], the same at both primes over 2;
  B1  ξ' trivial, ξ not:     b_2 = [v_w(Tr_{F/L}(α) + 2η) odd] = [(α, z_0)_𝔓 = −1], η² = N_{F/L}(α);
  B2  neither trivial:       b_2 = [(α, z_0)_𝔓 = −1], F_𝔓(√α)/L_w cyclic of degree 4.

The steps, each with a control (a mutant that must fail), one printed line per set T unless said:

  S_4     the cocycle R = ψ ∪ q∘ξ + c* ∪ ξ of the reduction of type B2 on Γ = V ⋊ S_3 ≅ S_4: a cocycle, no
          coboundary, nor is R + ψ ∪ ψ. Controls: its two terms alone, and c* = ξ, are no cocycles.
  nu      in L_w = Q_2(∛2), ξ the class of discriminant valuation 2: for all classes of u mod w^14 with ξ − u² a
          square, [(ν, z_0)_𝔓 = −1] = [u a unit], ν = ξ + uρ.
  local   per d: 2 is totally ramified in L (e = 3, f = 1), −d ≡ 5 mod 8, so (−d, x)_{L_w} = (−1)^{v_w(x)} at random
          x ∈ L, and (−d, x)_{L_w} = (−d, N x)_{Q_2} (projection formula). Controls: (−1, x)_{L_w} against the
          parity of v_w; (a, x)_{L_w} against (N a, N x)_{Q_2} at random a ∈ L.
  classes per d: L_w^×/□ has 32 classes, 4 of square norm with discriminant valuations 0, 2, 6, 6 of L_w(√x)/L_w, the
          image of E(Q_2)/2 is the class of valuation 2; a nonsquare x with L_w(√x) unramified exists only without
          the norm condition (control: 3000 random x ∈ L).
  eps     per d: the local terms of R at d and at the real place for every S_4-extension that can occur there,
          and the classes of L(S_0, 2), S_0 = {2, d}, that give ε = 0 by reciprocity (Step 6 of the page). Control:
          at d with γ_t of order 2 the term is 1 at half of the cases.
  data    ellrank at the first twists of the classes x = 0 and x = e_2 of T, with n ≤ NMAX: r₂ + s = r at all;
          ellrank(F) in place of ellrank([ellrankinit(E), F]) after a PARI error, counted.
  alpha   per entry a basis (ξ, ξ') with ξ trivial at 2 and α ∈ F_ξ(S, 2) with N(α) ≡ ξ' (as in inert_262.py); the
          valuations of α at the two primes 𝔓, 𝔓' of F over 2 have one parity.
  fit     the unique M_c in each of the two classes with rank(M_c + Σ N_p) = s at all their twists, and
          b_2 = M_{e_2}(i, j) + M_0(i, j). Check: b_2 = [v_𝔓(α) odd] = [(−d, α)_𝔓 = −1] at every entry.
          Controls: (−1, α)_𝔓, (d, α)_𝔓, (2, α)_𝔓 in place of (−d, α)_𝔓; b_2 + 1.
  stretch (--stretch, r = 2) every ordered basis of the plane with an α: types A, B1, B2 at 2, and F_𝔓/L_w ramified
          exactly where ξ is not trivial at 2. B1: the formula above. B2: b_2 = [(α, z_0)_𝔓 = −1] with N(z_0) = −d
          exactly in L_w, and b_2 = [v_w(Tr(αν) + 2η') odd] with ν = ξ + uρ, ρ² = ξ = u² + v² in L_w, u a nonunit,
          η'² = N(αν). Controls: z_0 t_0 with (ξ, t_0)_{L_w} = −1 (norm −d t_0²); u a unit; the formula of B1 applied
          to α; the parity of v_𝔓(α).

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_local2.py --k 3 [--d 11 ...] [--Q 60]
       [--r4 3] [--nmax 8000] [--nmax4 16000] [--ntw 12] [--workers 3] [--stretch] [--pairs259] [--limit N]
"""

import argparse
import itertools
import types
import random
import time
from collections import Counter
from multiprocessing import get_context

from sympy import factorint

import inert_259 as P
import inert_259_kappa as K
import inert_262 as Q
from inert_257 import inert_primes

DS = Q.DS


def local_step(en, rng, count=200):
    """2 is totally ramified in L, −d ≡ 5 mod 8, and the three symbol identities at random x ∈ L"""
    pari, d, L, Lpol = en.pari, en.d, en.L, en.Lpol
    prs = pari.idealprimedec(L, 2)
    assert len(prs) == 1 and int(prs[0][2]) == 3 and int(prs[0][3]) == 1 and d % 8 == 3
    pr = prs[0]
    theta = pari.Mod(pari("t"), Lpol)
    bad = Counter()

    def rand_elt():
        while True:
            x = pari.lift(sum(rng.randint(-9, 9) * theta ** i for i in range(3)))
            if x != 0:
                return x

    for _ in range(count):
        x, a = rand_elt(), rand_elt()
        par = int(pari.nfeltval(L, x, pr)) % 2
        h = int(pari.nfhilbert(L, -d, x, pr) == -1)
        nx = int(pari.norm(pari.Mod(x, Lpol)))
        na = int(pari.norm(pari.Mod(a, Lpol)))
        hq = int(pari.hilbert(-d, nx, 2) == -1)
        bad["unramified: (−d, x) = (−1)^v"] += h != par
        bad["projection: (−d, x)_{L_w} = (−d, N x)"] += h != hq
        bad["control (−1, x)_{L_w} = (−1)^v"] += int(pari.nfhilbert(L, -1, x, pr) == -1) != par
        bad["control (a, x)_{L_w} = (N a, N x)"] += int(pari.nfhilbert(L, a, x, pr) == -1) != int(
            pari.hilbert(na, nx, 2) == -1)
    assert bad["unramified: (−d, x) = (−1)^v"] == 0 and bad["projection: (−d, x)_{L_w} = (−d, N x)"] == 0
    assert bad["control (−1, x)_{L_w} = (−1)^v"] > 0 and bad["control (a, x)_{L_w} = (N a, N x)"] > 0
    return dict(bad)


def primes2(pari, F):
    """the primes of F over 2 with their (e, f)"""
    return [(pr, int(pr[2]), int(pr[3])) for pr in pari.idealprimedec(F, 2)]


def par_v2(pari, F, al):
    """the parities of v_𝔓(α) at the primes over 2, and their (e, f)"""
    return [(int(pari.nfeltval(F, al, pr)) % 2, e, f) for pr, e, f in primes2(pari, F)]


def hilb_at2(pari, F, u, al):
    """[(u, α)_𝔓 = −1] at each prime 𝔓 of F over 2"""
    return [int(pari.nfhilbert(F, u, al, pr) == -1) for pr, e, f in primes2(pari, F)]


def b1_parity(en, fld, al, strict=True):
    """[v_w(Tr α + 2η) odd] with η² = N_{F/L}(α) = e, as the valuation at the primes over 2 of L(√e), both equal;
    strict = False allows a nonsquare e in L_w (one prime, ramified), for the control"""
    pari, L0, Lpol = en.pari, en.L, en.Lpol
    R = fld["R"]
    nrm = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, al)))
    tr = pari.lift(pari.rnfelttrace(R, pari.rnfeltabstorel(R, al)))
    pol = pari("x") ** 2 - nrm
    eq = pari.rnfequation(L0, pol, 1)
    F2 = pari.nfinit(eq[0])
    R2 = pari.rnfinit(L0, pol)
    beta = pari.rnfeltreltoabs(R2, pari.Mod(pari.Mod(tr, Lpol) + 2 * pari.Mod(pari("x"), pol), pol))
    out = set()
    for pr in pari.idealprimedec(F2, 2):
        assert not strict or (int(pr[2]) == 3 and int(pr[3]) == 1)
        out.add(int(pari.nfeltval(F2, pari.lift(beta), pr)) % 2)
    assert len(out) == 1, "the two primes of L(√e) over 2 disagree"
    return out.pop()


def b2_parity(en, fld, tab, e, al, rng, tries=4000, unit=False):
    """type B2: [v_w(Tr(αν) + 2η') odd] with ν = ξ + uρ, ρ² = ξ, ξ = u² + v² in L_w and u integral, a nonunit (a
    unit for the control)"""
    pari, L, Lpol = en.pari, en.L, en.Lpol
    xi = tab[e][0]
    w = pari.idealprimedec(L, 2)[0]
    theta = pari.Mod(pari("t"), Lpol)
    for _ in range(tries):
        u = pari.lift(sum(rng.randint(-20, 20) * theta ** i for i in range(3)))
        if not unit:
            u = u / 2 ** rng.choice([0, 1, 2, 3])
        if u == 0 or (int(pari.nfeltval(L, u, w)) != 0 if unit else int(pari.nfeltval(L, u, w)) <= 0):
            continue
        t = pari.lift(pari.Mod(xi - u * u, Lpol))
        if t != 0 and int(pari.nfeltval(L, t, w)) % 2 == 0 and int(pari.nfislocalpower(L, w, t, 2)):
            break
    else:
        return None
    F = fld["F"]
    nu = pari.rnfeltreltoabs(fld["R"], pari(f"Mod(({xi}) + ({u})*x, x^2 - ({xi}))"))
    return b1_parity(en, fld, pari.lift(pari.Mod(al, F.nf_get_pol()) * pari.Mod(pari.lift(nu), F.nf_get_pol())))


def find_z0(en, fld, xi, seed, prec=9, tries=200000):
    """z0 in F = L(√ξ) with N_{F/L}(z0) = −d·(1 + O(w^prec)), so N(z0) = −d in L_w, and t0 ∈ L with (ξ, t0)_{L_w} = −1
    (z0 t0 has norm −d t0², the control)"""
    pari, L, Lpol, d = en.pari, en.L, en.Lpol, en.d
    w = pari.idealprimedec(L, 2)[0]
    rng = random.Random(seed)
    theta = pari.Mod(pari("t"), Lpol)

    def rnd():
        return pari.lift(sum(rng.randint(-6, 6) * theta ** i for i in range(3)))

    z0 = None
    for _ in range(tries):
        a, b, t = rnd(), rnd(), rnd()
        if t == 0:
            continue
        nm = pari.lift(pari.Mod(a * a - xi * b * b + d * t * t, Lpol))
        if nm != 0 and int(pari.nfeltval(L, nm, w)) - 2 * int(pari.nfeltval(L, t, w)) < prec:
            continue
        ti = pari.lift(1 / pari.Mod(t, Lpol))
        z0 = pari.rnfeltreltoabs(fld["R"], pari(f"Mod((({a}) + ({b})*x) * ({ti}), x^2 - ({xi}))"))
        break
    assert z0 is not None
    while True:
        t0 = rnd()
        if t0 != 0 and int(pari.nfhilbert(L, xi, t0, w)) == -1:
            break
    return z0, pari.rnfeltreltoabs(fld["R"], pari(f"Mod({t0}, x^2 - ({xi}))"))


def sym_P(pari, F, al, z):
    """[(α, z)_{F_𝔓} = −1] at the prime 𝔓 of F over 2 (one prime, ramified)"""
    prs = pari.idealprimedec(F, 2)
    assert len(prs) == 1 and int(prs[0][2]) == 6 and int(prs[0][3]) == 1
    return int(pari.nfhilbert(F, al, z, prs[0]) == -1)


def square_norm_at2(pari, x, Lpol):
    return int(pari.issquare(pari.norm(pari.Mod(x, Lpol)) + pari("O(2^40)")))


def classes_step(en, rng, count=3000):
    """the 32 classes of L_w^×/□ by the symbols against 24 fixed elements of L; 4 have square norm, with
    discriminant valuations 0, 2, 6, 6 of L_w(√x)/L_w; the nonzero class of the image of E(Q_2)/2 is the one of
    valuation 2 (and the images for all four classes of D lie in its line, in the Engine); a nonsquare class
    of L_w(√x) unramified exists only without the norm condition (the class of −d)"""
    pari, L, Lpol = en.pari, en.L, en.Lpol
    w = pari.idealprimedec(L, 2)[0]
    theta = pari.Mod(pari("t"), Lpol)
    trng = random.Random(7)
    tests = [pari.lift(theta), pari(-1)] + [pari.lift(sum(trng.randint(-9, 9) * theta ** i for i in range(3)))
                                            for _ in range(22)]
    tests = [x for x in tests if x != 0]

    def vec(x):
        return tuple(int(pari.nfhilbert(L, x, y, w) == -1) for y in tests)

    def dval(x):
        return int(pari.idealval(L, pari.rnfdisc(L, pari(f"x^2 - ({x})"))[0], w))

    cls = {}
    unram_free = unram_norm = 0
    for _ in range(count):
        x = pari.lift(sum(rng.randint(-9, 9) * theta ** i for i in range(3)))
        if x == 0:
            continue
        v = vec(x)
        sq = square_norm_at2(pari, x, Lpol)
        if v not in cls:
            cls[v] = (x, sq, dval(x), int(pari.nfeltval(L, x, w)) % 2)
        elif v in cls:
            assert cls[v][1] == sq
        if any(v) and dval(x) == 0:
            unram_free += 1
            unram_norm += sq
    assert len(cls) == 32 and sum(c[1] for c in cls.values()) == 4
    kern = sorted(c[2] for c in cls.values() if c[1])
    assert kern == [0, 2, 6, 6] and all(c[3] == 0 for c in cls.values() if c[1])
    if hasattr(en, "line2"):
        vg = vec(en.line2[0])
        assert vg in cls and cls[vg][1] == 1 and cls[vg][2] == 2
    assert unram_free > 0 and unram_norm == 0
    return dict(unram_free=unram_free, kern=kern, cls=cls)


class S4:
    """Γ = V ⋊ S_3 ≅ S_4 with V = F_2², S_3 = GL_2(F_2), ξ(v, A) = v, ψ = sign, q(v) = [v ≠ 0], e the Weil pairing and
    R(g, g') = ψ(g) q(ξ(g')) + e((1 + Ω) ξ(g), g ξ(g')) for Ω of order 3"""

    def __init__(self):
        self.gl = [a for a in itertools.product(itertools.product((0, 1), repeat=2), repeat=2)
                   if (a[0][0] * a[1][1] - a[0][1] * a[1][0]) % 2 == 1]
        self.ident = ((1, 0), (0, 1))
        self.gr = [(v, a) for v in itertools.product((0, 1), repeat=2) for a in self.gl]
        self.idx = {g: i for i, g in enumerate(self.gr)}
        self.one = ((0, 0), self.ident)

    def mm(self, a, b):
        return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2)) % 2 for j in range(2)) for i in range(2))

    def mv(self, a, v):
        return tuple(sum(a[i][k] * v[k] for k in range(2)) % 2 for i in range(2))

    def morder(self, a):
        n, b = 1, a
        while b != self.ident:
            b, n = self.mm(b, a), n + 1
        return n

    def mul(self, g, h):
        return (tuple((x + y) % 2 for x, y in zip(g[0], self.mv(g[1], h[0]))), self.mm(g[1], h[1]))

    def order(self, g):
        n, b = 1, g
        while b != self.one:
            b, n = self.mul(b, g), n + 1
        return n

    def inv(self, g):
        return next(h for h in self.gr if self.mul(g, h) == self.one)

    def pw(self, g, n):
        r = self.one
        for _ in range(n):
            r = self.mul(r, g)
        return r

    def psi(self, g):
        return int(self.morder(g[1]) == 2)

    @staticmethod
    def q(v):
        return int(v != (0, 0))

    @staticmethod
    def e(x, y):
        return (x[0] * y[1] + x[1] * y[0]) % 2

    def omegas(self):
        return [a for a in self.gl if self.morder(a) == 3]

    def cocycle(self, om, c_star=True):
        m = tuple(tuple((self.ident[i][j] + om[i][j]) % 2 for j in range(2)) for i in range(2)) if c_star else om

        def r_psi_q(g, h):
            return self.psi(g) * self.q(h[0])

        def r_cs(g, h):
            return self.e(self.mv(m, g[0]), self.mv(g[1], h[0]))

        return r_psi_q, r_cs

    def is_cocycle(self, r):
        return all((r(h, k) + r(self.mul(g, h), k) + r(g, self.mul(h, k)) + r(g, h)) % 2 == 0
                   for g in self.gr for h in self.gr for k in self.gr)

    def is_coboundary(self, r):
        n = len(self.gr)
        piv = {}
        for g in self.gr:
            for h in self.gr:
                row = 0
                for x in (g, h, self.mul(g, h)):
                    row ^= 1 << self.idx[x]
                v = row | (r(g, h) << n)
                for p, pv in list(piv.items()):
                    if v >> p & 1:
                        v ^= pv
                low = v & ((1 << n) - 1)
                if low == 0:
                    if v >> n & 1:
                        return False
                else:
                    p = low.bit_length() - 1
                    for p2 in list(piv):
                        if piv[p2] >> p & 1:
                            piv[p2] ^= v
                    piv[p] = v
        return True


def s4_step():
    """R is a 2-cocycle on S_4 and no coboundary, nor is R + ψ ∪ ψ, for both cube roots ω; controls: ψ ∪ q∘ξ and
    c* ∪ ξ alone, and c* = ξ, are no cocycles"""
    g4 = S4()
    out = 0
    for om in g4.omegas():
        r1, r2 = g4.cocycle(om)

        def tot(g, h, r1=r1, r2=r2):
            return (r1(g, h) + r2(g, h)) % 2

        def psi2(g, h):
            return g4.psi(g) * g4.psi(h)

        _, r_id = g4.cocycle(g4.ident, c_star=False)
        assert g4.is_cocycle(tot) and not g4.is_coboundary(tot)
        assert not g4.is_coboundary(lambda g, h: (tot(g, h) + psi2(g, h)) % 2)
        assert not g4.is_cocycle(r1) and not g4.is_cocycle(r2)
        assert not g4.is_cocycle(lambda g, h: (r1(g, h) + r_id(g, h)) % 2)
        out += 1
    return out


def eps_local_step(d):
    """the local terms of the cocycle R at d and at the real place, for every S_4-extension that can occur.
    At d (tame, d ≡ 3 mod 4): all (γ_φ, γ_t) ∈ S_4² over (φ̄, τ), τ a transposition of S_3, φ̄ ∈ ⟨τ⟩, with
    γ_φ γ_t γ_φ⁻¹ = γ_t^d; ε_d is the value of φ̂ t̂ φ̂⁻¹ t̂^{−d} in the central extension of class R. At ∞:
    R(γ, γ) for γ of order 2 over a transposition"""
    g4 = S4()
    res = Counter()
    for om in g4.omegas():
        r1, r2 = g4.cocycle(om)

        def rr(g, h, r1=r1, r2=r2):
            return (r1(g, h) + r2(g, h)) % 2

        def lmul(x, y):
            return (g4.mul(x[0], y[0]), (x[1] + y[1] + rr(x[0], y[0])) % 2)

        def lpow(x, n):
            r = (g4.one, 0)
            for _ in range(n):
                r = lmul(r, x)
            return r

        def linv(x):
            return next((g, a) for g in g4.gr for a in (0, 1) if lmul(x, (g, a)) == (g4.one, 0))

        for tau in (a for a in g4.gl if g4.morder(a) == 2):
            for gt in (g for g in g4.gr if g[1] == tau):
                for gp in (g for g in g4.gr if g[1] in (g4.ident, tau)):
                    if g4.mul(g4.mul(gp, gt), g4.inv(gp)) != g4.pw(gt, d):
                        continue
                    lt, lp = (gt, 0), (gp, 0)
                    word = lmul(lmul(lmul(lp, lt), linv(lp)), linv(lpow(lt, d)))
                    assert word[0] == g4.one
                    res[(g4.order(gt), word[1])] += 1
            gam = [g for g in g4.gr if g[1] == tau and g4.order(g) == 2]
            assert gam and all(rr(g, g) == 0 for g in gam)
            res["inf"] += len(gam)
    assert res[(4, 1)] == 0 and res[(4, 0)] > 0 and res[(2, 1)] > 0
    return res


def eps_global(en):
    """a class x of L(S_0, 2), S_0 = {2, d}, of square norm, with L_w(√x)/L_w of discriminant valuation 2 at 2 and
    odd valuation at the prime of L over d of ramification index 2, if there is one"""
    pari, d, L, Lpol = en.pari, en.d, en.L, en.Lpol
    w = pari.idealprimedec(L, 2)[0]
    p2 = next(p for p in pari.idealprimedec(L, d) if int(p[2]) == 2)
    found = []
    for m in range(1, 32):
        x = pari(1)
        for i in range(5):
            if m >> i & 1:
                x = pari.lift(pari.Mod(x * en.gens[i], Lpol))
        n = int(pari.norm(pari.Mod(x, Lpol)))
        if n < 0 or not int(pari.issquare(n)) or int(pari.nfislocalpower(L, w, x, 2)):
            continue
        dv = int(pari.idealval(L, pari.rnfdisc(L, pari(f"x^2 - ({x})"))[0], w))
        if dv == 2 and int(pari.nfeltval(L, x, p2)) % 2 == 1:
            found.append(m)
    return found


def nu_step(rng, m=14):
    """in L_w = Q_2(∛2): ξ the class of square norm with discriminant valuation 2, the class of the image of
    E(Q_2)/2. For every u ∈ O/w^m with ξ − u² a square, ν = ξ + uρ: [(ν, z_0)_𝔓 = −1] = [u a unit], for z_0 with
    N(z_0) = −3 in L_w. val(ξ − u²) ≤ 6 at all of them, so the class of u mod w^m fixes both the condition and the
    symbol"""
    import cypari2

    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    pol = pari("t^3 - 2")
    nf = pari.nfinit(pol)
    en = types.SimpleNamespace(pari=pari, L=nf, Lpol=pol, d=3)
    w = pari.idealprimedec(nf, 2)[0]
    cl = classes_step(en, rng)["cls"]
    th = pari.Mod(pari("t"), pol)
    xs = [x for x, sq, dv, odd in cl.values() if sq and dv == 2]
    assert len(xs) == 1
    v0 = int(pari.nfeltval(nf, xs[0], w))
    xi = pari.lift(pari.Mod(xs[0], pol) / th ** v0)
    assert int(pari.nfeltval(nf, xi, w)) == 0
    R = pari.rnfinit(nf, pari(f"x^2 - ({xi})"))
    fld = dict(R=R)
    z0, _ = find_z0(en, fld, xi, seed=3)
    F = pari.nfinit(pari.rnfequation(nf, pari(f"x^2 - ({xi})"), 1)[0])
    prs = pari.idealprimedec(F, 2)
    assert len(prs) == 1 and int(prs[0][2]) == 6
    nm = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, z0)))
    assert int(pari.nfeltval(nf, nm + 3, w)) >= 9
    cnt = Counter()
    top = 0
    for a, b, c in itertools.product(range(32), range(32), range(16)):
        u = pari.lift(a + b * th + c * th ** 2)
        s = pari.lift(pari.Mod(xi - u * u, pol))
        if s == 0 or int(pari.nfeltval(nf, s, w)) % 2 or not int(pari.nfislocalpower(nf, w, s, 2)):
            continue
        top = max(top, int(pari.nfeltval(nf, s, w)))
        nu = pari.rnfeltreltoabs(R, pari(f"Mod(({xi}) + ({u})*x, x^2 - ({xi}))"))
        f = int(pari.nfhilbert(F, nu, z0, prs[0]) == -1)
        cnt[(int(pari.nfeltval(nf, u, w)) == 0, f)] += 1 if u != 0 else 0
    assert top <= 6 and set(cnt) == {(False, 0), (True, 1)}, (top, cnt)
    return dict(nonunit=cnt[(False, 0)], unit=cnt[(True, 1)], top=top, m=m)


def pick_pairs259(en, qmax=300):
    """the 47 pairs of (259): rank 2 and 4 by q_1 q_2, as inert_259.pick_pairs"""
    pari = en.pari
    qs = inert_primes(pari, en.d, qmax)
    out = []
    for x, y in itertools.combinations(qs, 2):
        g = en.law((x, y), -1)
        if g["dim"] in (2, 4):
            out.append((x * y, x, y, g["dim"], g["v"], g["a"]))
    out.sort()
    l2 = [p for p in out if p[3] == 2]
    l4 = [p for p in out if p[3] == 4]
    dev = l2[:4] + l4[:3]
    fresh = [p for p in l2 if p[1] >= 100][:3] + [p for p in l2 if p[4] == 0 and p[5] == 2 and p not in dev][:1]
    fresh += l4[3:5]
    return [(p[1], p[2]) for p in dev + fresh]


def group_info(en, T):
    """G_T at s = (−1)^{k+1}, r, v, w, and H5: no nonzero class of H¹(G_S, V) trivial on S ∪ {∞}, no u ≠ 1 split"""
    s = Q.sgn(len(T))
    law = en.law(T, s)
    G = en.sel(T, s)
    assert len(G) == law["dim"]
    triv, split = Q.sha_check(en, T)
    assert not triv and not split
    return dict(G=G, r=len(G), v=law["v"], a=law["a"])


def det_field(en, T, tab, e, fcache):
    """Q.field with the PARI generator reset, so that the bnfinit relations, hence the α found, do not depend on the
    calls made before"""
    if e not in fcache:
        en.pari.setrand(1000 + e)
    return Q.field(en, T, tab, e, fcache)


def entry_basis(en, T, tab, engm, fcache, i, j, only_trivial=True):
    """the first admissible (e, x, field, α) for the entry; ξ trivial at 2 first (K.options)"""
    pari = en.pari
    for e, x in K.options(tab, 1 << i, 1 << j):
        if only_trivial and not tab[e][1][0]:
            break
        fld = det_field(en, T, tab, e, fcache)
        sol = Q.norm_solutions(en, T, fld, engm[x])
        if sol is not None:
            part, kern = sol
            al = Q.alpha_of(pari, fld, part)
            ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
            assert ok and even
            return e, x, fld, al, part, kern
    return None


def run_set(en, pool, T, g, a, cache_ns, ntw, nmax):
    """data, alpha and fit at one set T; returns the counters"""
    t0 = time.time()
    pari, d, k = en.pari, en.d, len(T)
    r, G = g["r"], g["G"]
    xs = [en.element(m, T) for m in G]
    tab = K.class_table(pari, en.L, en.Lpol, xs, (2,) + tuple(T))
    engm = {cm: Q.eng_mask(G, cm) for cm in Q.class_masks(r)}
    c0 = (1,) + (1,) * k
    c2 = (5,) + (1,) * k
    ns = [n for n in cache_ns(nmax) if Q.label_of(n, T) in (c0, c2)]
    sel = [n for n in ns if Q.label_of(n, T) == c0][:ntw] + [n for n in ns if Q.label_of(n, T) == c2][:ntw]
    f = {n: Q.fund(Q.prod(T) * n) for n in sel}
    got, fb = Q.ranks(pool, set(f.values()))
    data = {}
    for n in sel:
        r0, r1, s = got[f[n]]
        assert r1 + s == r
        data[n] = s
    primes = sorted({p for n in data for p in factorint(n)})
    fcache = {}
    prs = list(itertools.combinations(range(r), 2))
    chosen, raw, hil, par, sols = {}, {}, {}, {}, {}
    for pr in prs:
        got_o = entry_basis(en, T, tab, engm, fcache, *pr)
        assert got_o is not None, ("no alpha with ξ trivial at 2", T, pr)
        e, x, fld, al, part, kern = got_o
        assert tab[e][1][0]
        F = fld["F"]
        pv = par_v2(pari, F, al)
        assert len(pv) == 2 and all((e_, f_) == (3, 1) for _, e_, f_ in pv) and pv[0][0] == pv[1][0]
        hs = {m: hilb_at2(pari, F, u, al) for m, u in (("−d", -d), ("−1", -1), ("d", d), ("2", 2))}
        assert hs["−d"][0] == hs["−d"][1] == pv[0][0]
        chosen[pr] = (e, x, fld, al)
        sols[pr] = (e, x, fld, part, kern)
        raw[pr] = Q.symbol_vec(pari, F, al, primes)
        hil[pr] = hs
        par[pr] = pv[0][0]
    label = lambda n: Q.label_of(n, T)  # noqa: E731
    classes, Mc, multi = P.fit_law(pari, data, label, Q.coord_of, chosen, r, raw)
    assert multi == 0 and c0 in Mc and c2 in Mc, (T, multi)
    b2 = {pr: Mc[c0][pr] ^ Mc[c2][pr] for pr in prs}
    assert all(b2[pr] == par[pr] for pr in prs), (T, b2, par)
    ctl = Counter()
    nvar = Counter()
    for pr in prs:
        ctl["b_2 + 1"] += b2[pr] ^ 1 != par[pr]
        for m in ("−1", "d", "2"):
            ctl[f"({m}, α)_𝔓 in place of (−d, α)_𝔓"] += hil[pr][m][0] != b2[pr]
        e, x, fld, al = chosen[pr]
        al2 = pari.lift(pari.Mod(2 * al, fld["F"].nf_get_pol()))
        ok, even = Q.valid_alpha(en, T, fld, al2, tab[x][0])
        assert ok and even
        raw2 = dict(raw)
        raw2[pr] = Q.symbol_vec(pari, fld["F"], al2, primes)
        _, Mc2, multi2 = P.fit_law(pari, data, label, Q.coord_of, chosen, r, raw2)
        assert multi2 == 0
        pv2 = par_v2(pari, fld["F"], al2)
        assert pv2[0][0] == pv2[1][0] == par[pr] ^ 1
        b22 = Mc2[c0][pr] ^ Mc2[c2][pr]
        assert b22 == pv2[0][0], (T, pr, b22, pv2)
        nvar["entries with 2α"] += 1
        nvar["2α with b_2 = 1"] += b22
    out = dict(T=T, r=r, entries=len(prs), twists=len(data), fb=fb, ctl=ctl, par=sum(par.values()),
               b2=sum(b2.values()), var=nvar, sec=time.time() - t0)
    if a.allalpha and r == 2:
        out["alphas"] = all_alphas(en, T, tab, sols[(0, 1)], primes, data, label, c0, c2, a.maxalpha)
    if a.stretch and r == 2:
        out["stretch"] = stretch_set(en, T, tab, engm, fcache, data, primes, label, c0, c2)
    return out


def all_alphas(en, T, tab, sol, primes, data, label, c0, c2, cap):
    """every solution α of the norm equation (at most cap): b_2 from the fit against [v_𝔓(α) odd]"""
    pari = en.pari
    e, x, fld, part, kern = sol
    F = fld["F"]
    cnt = Counter()
    for c in range(min(1 << len(kern), cap)):
        bits = part
        for i, kv in enumerate(kern):
            if c >> i & 1:
                bits ^= kv
        al = Q.alpha_of(pari, fld, bits)
        ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
        assert ok and even
        raw = {(0, 1): Q.symbol_vec(pari, F, al, primes)}
        _, Mc, multi = P.fit_law(pari, data, label, Q.coord_of, None, 2, raw)
        assert multi == 0
        b2 = Mc[c0][(0, 1)] ^ Mc[c2][(0, 1)]
        pv = par_v2(pari, F, al)
        cnt["alphas"] += 1
        cnt["b_2 = parity"] += b2 == pv[0][0] == pv[1][0]
    return cnt


def stretch_set(en, T, tab, engm, fcache, data, primes, label, c0, c2):
    """every ordered basis of the plane with an α: the type at 2, b_2 from the fit, and the candidate formulas"""
    pari, d = en.pari, en.d
    rows = []
    for e, x in K.options(tab, 1, 2):
        fld = det_field(en, T, tab, e, fcache)
        sol = Q.norm_solutions(en, T, fld, engm[x])
        if sol is None:
            rows.append(("no alpha", int(tab[e][1][0]), int(tab[x][1][0])))
            continue
        al = Q.alpha_of(pari, fld, sol[0])
        ok, even = Q.valid_alpha(en, T, fld, al, tab[x][0])
        assert ok and even
        F = fld["F"]
        raw = {(0, 1): Q.symbol_vec(pari, F, al, primes)}
        _, Mc, multi = P.fit_law(pari, data, label, Q.coord_of, None, 2, raw)
        assert multi == 0
        b2 = Mc[c0][(0, 1)] ^ Mc[c2][(0, 1)]
        typ = "A" if tab[e][1][0] else "B1" if tab[x][1][0] else "B2"
        pv = par_v2(pari, F, al)
        row = dict(type=typ, b2=b2, par=pv[0][0], same=len({p for p, *_ in pv}) == 1, ef=tuple(sorted({(e_, f_)
                   for _, e_, f_ in pv})), naive=hilb_at2(pari, F, -d, al)[0])
        if typ != "A":
            z0, t0 = find_z0(en, fld, tab[e][0], seed=e)
            row["hs"] = sym_P(pari, F, al, z0)
            row["hs_t0"] = sym_P(pari, F, al, z0 * t0)
        if typ == "B1":
            row["b1"] = b1_parity(en, fld, al)
        if typ == "B2":
            row["b2f"] = b2_parity(en, fld, tab, e, al, random.Random(1))
            row["b2u"] = b2_parity(en, fld, tab, e, al, random.Random(1), tries=12000, unit=True)
            row["b2raw"] = b1_parity(en, fld, al, strict=False)
        rows.append(row)
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--k", type=int, default=3)
    ap.add_argument("--Q", type=int, default=60)
    ap.add_argument("--Qpool", type=int, default=400)
    ap.add_argument("--r4", type=int, default=0)
    ap.add_argument("--nmax", type=int, default=8000)
    ap.add_argument("--nmax4", type=int, default=16000)
    ap.add_argument("--ntw", type=int, default=12, help="twists per class: 12 at r = 2, 3 times this at r = 4")
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--skip", type=int, default=0)
    ap.add_argument("--stretch", action="store_true")
    ap.add_argument("--allalpha", action="store_true", help="r = 2: every solution α of the norm equation")
    ap.add_argument("--maxalpha", type=int, default=64)
    ap.add_argument("--pairs259", action="store_true", help="k = 2: the 47 pairs of (259)")
    a = ap.parse_args()
    t0 = time.time()
    rng = random.Random(1)
    tot = Counter()
    stretch_rows = []
    print(f"S_4: R = ψ ∪ q∘ξ + c* ∪ ξ is a 2-cocycle on V ⋊ S_3 ≅ S_4 and no coboundary, nor is R + ψ ∪ ψ, for "
          f"both cube roots ω ({s4_step()} of 2); the three controls are no cocycles", flush=True)
    nu = nu_step(random.Random(5))
    print(f"ν: in L_w = Q_2(∛2) with ξ the class of discriminant valuation 2, at the {nu['nonunit'] + nu['unit']} "
          f"classes u mod w^{nu['m']} with ξ − u² a square (valuation at most {nu['top']}): [(ν, z_0)_𝔓 = −1] = "
          f"[u a unit] at all; u a nonunit {nu['nonunit']}, a unit {nu['unit']}", flush=True)
    for d in a.d:
        en = Q.engine(d, a.Qpool)
        pari = en.pari
        pari.setrand(1)
        loc = local_step(en, rng)
        print(f"d = {d}: local: 2 totally ramified in L, −d ≡ 5 mod 8; at 200 random x: (−d, x)_{{L_w}} = (−1)^v(x) "
              f"and = (−d, N x)_{{Q_2}}; controls fail at {loc['control (−1, x)_{L_w} = (−1)^v']} and "
              f"{loc['control (a, x)_{L_w} = (N a, N x)']}", flush=True)
        cl = classes_step(en, rng)
        print(f"d = {d}: L_w^×/□ has 32 classes, 4 of square norm, with discriminant valuations {cl['kern']} of "
              f"L_w(√x)/L_w; the generator of the image of E(Q_2)/2 has valuation 2 and the images of the four "
              f"classes of D lie in its line; {cl['unram_free']} of 3000 random x ∈ L have L_w(√x) unramified and "
              f"nonsquare, none of them of square norm", flush=True)
        ep = eps_local_step(d)
        xg = eps_global(en)
        n2 = ep[(2, 0)] + ep[(2, 1)]
        n4 = ep[(4, 0)] + ep[(4, 1)]
        print(f"d = {d}: ε: over (ω, τ, γ_φ, γ_t) at d: γ_t of order 4 gives ε_d = 0 at {ep[(4, 0)]} of {n4}; "
              f"control, γ_t of order 2 gives ε_d = 1 at {ep[(2, 1)]} of {n2}; at ∞, R(γ, γ) = 0 at {ep['inf']} of "
              f"{ep['inf']}; classes x of L(S_0, 2) of square norm, discriminant valuation 2 at 2 and odd valuation at "
              f"the prime of ramification index 2 over d: {xg}", flush=True)
        if a.pairs259:
            sets, extra = [T for T in pick_pairs259(en)], []
            print(f"d = {d}: the pairs of (259): {len(sets)}", flush=True)
        else:
            sets, extra = Q.pick_sets(en, a.k, a.Q, a.r4)
        sets = sets[a.skip:]
        if a.limit:
            sets, extra = sets[:a.limit], extra[:a.limit]
        E = en.E
        ns_cache = {}

        def cache_ns(nmax, E=E, d=d, pari=pari):
            if nmax not in ns_cache:
                ns_cache[nmax] = P.family_ns(pari, E, d, nmax)
            return ns_cache[nmax]

        dt = Counter()
        with get_context("spawn").Pool(a.workers, initializer=Q.ainit, initargs=(d,)) as pool:
            for T in sets + extra:
                g = group_info(en, T)
                if g["r"] < 2:
                    continue
                nmax = a.nmax4 if g["r"] == 4 else a.nmax
                ntw = a.ntw * (3 if g["r"] == 4 else 1)
                res = run_set(en, pool, T, g, a, cache_ns, ntw, nmax)
                dt["sets"] += 1
                dt["entries"] += res["entries"]
                dt["twists"] += res["twists"]
                dt["fb"] += res["fb"]
                dt["par=b2=1"] += res["b2"]
                for key, v in res["var"].items():
                    dt[key] += v
                for key, v in res["ctl"].items():
                    dt[key] += v
                if "alphas" in res:
                    dt["alphas"] += res["alphas"]["alphas"]
                    dt["alphas with b_2 = parity"] += res["alphas"]["b_2 = parity"]
                if "stretch" in res:
                    stretch_rows += [dict(row, d=d, T=T) if isinstance(row, dict) else row for row in res["stretch"]]
                print(f"  d = {d}, T = {T}: r = {res['r']}, {res['entries']} entries, {res['twists']} twists, "
                      f"ellrank(F) fallbacks {res['fb']}; b_2 = [v_𝔓(α) odd] = [(−d, α)_𝔓 = −1] at all, "
                      f"{res['b2']} with b_2 = 1; 2α: {dict(res['var'])}; controls fail {dict(res['ctl'])}"
                      f"{'; all α: ' + str(dict(res['alphas'])) if 'alphas' in res else ''}; {res['sec']:.0f} s",
                      flush=True)
        for key in dt:
            tot[key] += dt[key]
        if dt["entries"] >= 20:
            assert all(dt[f"({m}, α)_𝔓 in place of (−d, α)_𝔓"] > 0 for m in ("−1", "d", "2")), dt
        assert dt["alphas"] == dt["alphas with b_2 = parity"]
        alls = (f"; all {dt['alphas']} solutions α: b_2 = parity at {dt['alphas with b_2 = parity']}"
                if dt["alphas"] else "")
        print(f"d = {d}: {dt['sets']} sets, {dt['entries']} entries, {dt['twists']} twists, failures 0, "
              f"ellrank(F) fallbacks {dt['fb']}, b_2 = 1 at {dt['par=b2=1']}; α → 2α changes b_2 and the parity "
              f"together at {dt['entries with 2α']} entries, b_2 = 1 at {dt['2α with b_2 = 1']}"
              f"{alls}; controls fail at "
              f"{ {k_: v for k_, v in dt.items() if 'α)' in k_ or k_ == 'b_2 + 1'} }; {time.time() - t0:.0f} s",
              flush=True)
    print(f"all: {tot['sets']} sets, {tot['entries']} entries, {tot['twists']} twists, failures 0")
    if stretch_rows:
        typed = [r_ for r_ in stretch_rows if isinstance(r_, dict)]
        noal = [r_ for r_ in stretch_rows if not isinstance(r_, dict)]
        by = Counter()
        for r_ in typed:
            by[(r_["type"], r_["ef"], r_["par"], r_["b2"])] += 1
        print(f"stretch: {len(typed)} bases with α, {len(noal)} without; by (type, (e, f) of F_𝔓/L_w, parity of "
              f"v_𝔓(α), b_2): {dict(sorted(by.items(), key=str))}")
        assert all((r_["ef"] == ((6, 1),)) == (r_["type"] != "A") for r_ in typed)
        b1 = [r_ for r_ in typed if r_["type"] == "B1"]
        print(f"stretch B1: b_2 = [v_w(Tr α + 2η) odd] at {sum(r_['b2'] == r_['b1'] for r_ in b1)} of {len(b1)}; "
              f"= [(α, z_0)_𝔓 = −1] at {sum(r_['b2'] == r_['hs'] for r_ in b1)}; with z_0 t_0 ((ξ, t_0)_{{L_w}} = −1) "
              f"at {sum(r_['b2'] == r_['hs_t0'] for r_ in b1)}; the parity of v_𝔓(α) agrees at "
              f"{sum(r_['b2'] == r_['par'] for r_ in b1)}")
        b2s = [r_ for r_ in typed if r_["type"] == "B2"]
        hit = sum(r_["b2"] == r_["hs"] for r_ in b2s)
        print(f"stretch B2: b_2 = [(α, z_0)_𝔓 = −1] at {hit} of {len(b2s)}; controls, agree at: ε = 1 "
              f"{sum(r_['b2'] == r_['hs'] ^ 1 for r_ in b2s)}; z_0 t_0 in place of z_0 "
              f"{sum(r_['b2'] == r_['hs_t0'] for r_ in b2s)}; the parity of v_𝔓(α) "
              f"{sum(r_['b2'] == r_['par'] for r_ in b2s)}; the formula of B1 applied to α "
              f"{sum(r_['b2'] == r_['b2raw'] for r_ in b2s)}; ν with u a unit: disagree at "
              f"{sum(r_['b2u'] is not None and r_['b2'] != r_['b2u'] for r_ in b2s)} of the "
              f"{sum(r_['b2u'] is not None for r_ in b2s)} bases where one was found; "
              f"b_2 = [v_w(Tr(αν) + 2η') odd], u a nonunit, at {sum(r_['b2'] == r_['b2f'] for r_ in b2s)} "
              f"({sum(r_['b2f'] is None for r_ in b2s)} without a u)")
        assert hit == len(b2s) and all(r_["b2"] == r_["b2f"] for r_ in b1 + b2s if "b2f" in r_)
        assert all(r_["b2"] == r_["hs"] for r_ in b1)
        assert any(r_["b2"] != r_["hs_t0"] for r_ in b2s)
        assert all(r_["b2"] != r_["b2u"] for r_ in b2s if r_["b2u"] is not None)
        assert any(r_["b2"] != r_["par"] for r_ in b2s) and any(r_["b2"] != r_["b2raw"] for r_ in b2s)
    print(f"total {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
