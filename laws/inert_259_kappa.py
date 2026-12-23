"""Law B of (259): c ↦ M_c is affine in the class, from the Cassels–Tate pairing and the CM isogeny of degree d.

Notation of inert_259.py and of proofs/inert-259.md (the proof of Theorem B). A class of the family is c = (n mod 8,
(−n/q1), (−n/q2)) with the coordinates x = (x₁, x₂, x₃, x₄) = ([n ≡ 3 mod 4], [n ≡ ±3 mod 8], [(−n/q1) = −1],
[(−n/q2) = −1]). M_c(i, j) = ⟨ξ_i, ξ_j⟩_D + Σ_{p | n} N_p(i, j) for D in the class (Theorem A). The proof of Theorem B
needs, at each pair, these finite facts and this data:

  hyp     the hypotheses of the two claims: the cubic has no root in Q_2 (V^{G_2} = 0, 2 is totally ramified in L),
          L has one real place (V^{G_∞} = 0), d ≡ 3 mod 8 (O_K/2 = F_4, −d ≡ 5 mod 8),
          q1 and q2 inert in K ((−d/q) = −1), every Selmer class has even valuation at the degree-1 prime of L over
          q1 and q2 (so ψ ∪ ξ = 0 in H²(Q_q, V) for ψ unramified), and D ↦ −dD takes the class x to x + (0, 1, 1, 1)
          (n ↦ −d n).
  fit     one alternating M_c per class with rank(M_c + Σ N_p) = s at all twists of the class (claim: Theorem A).
  claim 1 every entry of M_c is f(n mod 8) + g1(−n/q1) + g2(−n/q2) + const, as a sum of local terms at 2, q1, q2.
  claim 2 every entry is affine in x: f(5u) + f(u) is constant, and g1, g2 are on two points.
  five    the five classes x = 0, e₁, e₂, e₃, e₄ give A, b₁..b₄ of every entry; the other eleven M_c are predicted
          from them, and rank(M_pred + Σ N_p) = s is checked at every twist of those eleven classes.
  law     with the linear part moved into N'_p, rank(M + Σ N'_p) = s at every twist (Law B).
  val     the constants a_{q1}, a_{q2} of an entry from valuations (the stretch of the proof). For an entry (i, j)
          take a basis (ξ, ξ') of the plane ⟨ξ_i, ξ_j⟩ such that at each q_k one of ξ, ξ' is a square in both
          completions of L over q_k, and α ∈ F_ξ(S, 2) with N(α) ≡ ξ'. Then a_{q_k} = [v_𝔔(α) odd] for the primes 𝔔
          of F_ξ over the prime of L of degree 1 over q_k, the entry of M_c being the same pairing in either basis.
          Entries are refit with these α; the valuations equal the fitted b₃, b₄; where ξ is also a square at 2,
          b₂ = [(−d, α)_𝔓 = −1] at the primes 𝔓 over 2; and three base matrices (x = 0, e₁, e₂) predict all sixteen
          M_c where every constant is given by a valuation (e₃, e₄ added otherwise), with the rank law at every
          twist of the predicted classes.
controls: one failing mutant per step (hyp: five changed inputs; claim 1: one class value flipped; claim 2: f(1)
flipped, which stays separable; five: one base matrix flipped; law: M flipped, N_p dropped; val: the parity at the
degree-2 primes, the original α_ij at the entries where neither ξ_i nor its norm class is trivial at q_k, one of the
three base matrices flipped).

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_259_kappa.py [--d 11 ...] [--workers 3]
       [--nmax 4000]
"""

import argparse
import itertools
import time
from collections import Counter
from multiprocessing import get_context

import inert_258 as I
import inert_259 as P
from inert_255_proof import loc_sq
from inert_256_fit import combine, f2_space, norm_square_basis, same_class, setup
from inert_cassels import symbols
from sympy import factorint, primerange

DS = P.DS
GROUPS = ((0, 1), (2,), (3,))
BASE = [(0, 0, 0, 0)] + [tuple(int(i == k) for i in range(4)) for k in range(4)]
BASE3 = BASE[:3]


def kron(a, q):
    return P.kron(a, q)


def coords_of(n, q1, q2):
    return (int(n % 4 == 3), int(n % 8 in (3, 5)), int(kron(-n, q1) < 0), int(kron(-n, q2) < 0))


def no_root_at_2(pol, pari):
    return len(pari.factorpadic(pol, 2, 40)[0]) == 1


def one_real(pol, pari):
    return int(pari.poldisc(pol)) < 0


def inert_in_K(d, q):
    return kron(-d, q) == -1


def even_at_deg1(pari, Lnf, x, q):
    pr = next(p for p in pari.idealprimedec(Lnf, q) if int(p[2]) == 1 and int(p[3]) == 1)
    return int(pari.nfeltval(Lnf, x, pr)) % 2 == 0


def class_shift(d, q1, q2, sign=-1):
    """the coordinates of n and of n* = sign·d·n differ by this vector, for 200 integers n coprime to 2 d q1 q2"""
    out = set()
    for n in range(1, 400, 2):
        if n % d and n % q1 and n % q2:
            a = coords_of(n, q1, q2)
            b = coords_of(sign * d * n, q1, q2)
            out.add(tuple(x ^ y for x, y in zip(a, b)))
    return out


def hypotheses(pari, d, Lpol, Lnf, xs, q1, q2, mutant=None):
    """the list of failed hypotheses; mutant names one changed input"""
    pol = pari("t^3 + t") if mutant == "root in Q_2" else Lpol
    pol2 = pari("t^3 - 3*t + 1") if mutant == "three real places" else Lpol
    dd = 7 if mutant == "d = 7" else d
    qs = [q for q in (q1, q2)]
    if mutant == "q split in K":
        qs = [next(p for p in primerange(3, 400) if kron(-d, p) == 1), q2]
    xl = list(xs)
    if mutant == "odd valuation":
        xl = [pari("t") * 0 + int(next(p for p in (q1, q2))), *xs[1:]]
    sign = 1 if mutant == "n* = d n" else -1
    bad = []
    if not no_root_at_2(pol, pari):
        bad.append("2")
    if not one_real(pol2, pari):
        bad.append("inf")
    if dd % 8 != 3:
        bad.append("d")
    if not all(inert_in_K(d, q) for q in qs):
        bad.append("q")
    if not all(even_at_deg1(pari, Lnf, x, q) for x in xl for q in (q1, q2)):
        bad.append("val")
    if class_shift(d, q1, q2, sign) != {(0, 1, 1, 1)}:
        bad.append("class")
    return bad


def is_sum(h, groups=GROUPS):
    """h: dict x ↦ bit on {0,1}⁴ is f(x₁, x₂) + g(x₃) + k(x₄): every mixed second difference vanishes"""
    pts = list(h)
    for ga, gb in itertools.combinations(groups, 2):
        for x in pts:
            for ya in pts:
                for yb in pts:
                    xa = list(x)
                    xb = list(x)
                    xab = list(x)
                    for k in ga:
                        xa[k] = ya[k]
                        xab[k] = ya[k]
                    for k in gb:
                        xb[k] = yb[k]
                        xab[k] = yb[k]
                    if (h[x] + h[tuple(xa)] + h[tuple(xb)] + h[tuple(xab)]) % 2:
                        return False
    return True


def affine_form(h):
    """(A, b) from the five base classes"""
    zero = (0, 0, 0, 0)
    base = [zero] + [tuple(int(i == k) for i in range(4)) for k in range(4)]
    return h[zero], tuple(h[e] ^ h[zero] for e in base[1:])


def is_affine(h):
    A, b = affine_form(h)
    return all((A + sum(bi * xi for bi, xi in zip(b, x))) % 2 == v for x, v in h.items())


def rank_law(data, prs, vecs, M, r):
    """the number of twists of data with rank(M + Σ_{p | n} N_p) ≠ s"""
    bad = 0
    for n, s in data.items():
        X = dict(M)
        for p in factorint(n):
            for pr in prs:
                X[pr] ^= vecs[pr][p]
        bad += P.alt_rank(X, r) != s
    return bad


def predicted(Mc_by_x, prs):
    """M_c of every class from the five base classes"""
    out = {}
    for x in itertools.product((0, 1), repeat=4):
        M = {}
        for pr in prs:
            h = {e: Mc_by_x[e][pr] for e in Mc_by_x}
            A = h[(0, 0, 0, 0)]
            M[pr] = (A + sum((h[tuple(int(i == k) for i in range(4))] ^ A) * x[k] for k in range(4))) % 2
        out[x] = M
    return out


TN, TF = 4, 8


def tame_group(qmod):
    """Γ = ⟨φ, t | t^4, φ^8, φ t φ⁻¹ = t^q⟩ as pairs (k, a) = t^k φ^a, a finite quotient of the tame group of Q_q"""
    def mul(g, h):
        return ((g[0] + h[0] * pow(qmod, g[1], TN)) % TN, (g[1] + h[1]) % TF)

    els = [(k, a) for k in range(TN) for a in range(TF)]
    inv = {g: next(h for h in els if mul(g, h) == (0, 0)) for g in els}
    return mul, els, inv


def solve_cochain(mul, dom, rhs):
    """every b : dom → F₂ with b(g) + b(h) + b(gh) = rhs(g, h), by elimination"""
    idx = {g: i for i, g in enumerate(dom)}
    piv = {}
    for g in dom:
        for h in dom:
            row, v = 0, rhs(g, h)
            for x in (g, h, mul(g, h)):
                row ^= 1 << idx[x]
            for pbit in sorted(piv, reverse=True):
                if row >> pbit & 1:
                    row ^= piv[pbit][0]
                    v ^= piv[pbit][1]
            if row:
                piv[row.bit_length() - 1] = (row, v)
            elif v:
                return []
    free = [i for i in range(len(dom)) if i not in piv]
    sols = []
    for bits in itertools.product((0, 1), repeat=len(free)):
        x = [0] * len(dom)
        for i, bit in zip(free, bits):
            x[i] = bit
        for pbit in sorted(piv):
            row, v = piv[pbit]
            x[pbit] = v ^ sum(x[i] for i in range(pbit) if row >> i & 1) % 2
        sols.append({g: x[idx[g]] for g in dom})
    return sols


def tame_inv(q8, eta, eta2, mutant=None):
    """the values (b₁(t), inv_q M*_q) over every choice of b' for the classes eta, eta2 = (u, ν, t₂) at q: y₁(φ) = u,
    y₂(t) = t₂, y₂(φ²) = ν, the invariant being the value of the relation word φ t φ⁻¹ t^{-q} in the central extension
    defined by M* = ψ ∪ b + c* ∪ ξ', with c* = (1 + ω)ξ and ω the 3-cycle on V ⊂ F₂³"""
    mul, els, inv = tame_group(q8 % TN)
    phi, t = (0, 1), (1, 0)
    h2 = [g for g in els if g[1] % 2 == 0]

    def chars(c):
        u, nu, t2 = c
        return (lambda g: u * g[1] % 2), (lambda g: (t2 * g[0] + nu * (g[1] // 2)) % 2)

    def vec(c):
        y1, y2 = chars(c)

        def xi(g):
            if g[1] % 2 == 0:
                return (y1(g), y2(g), y2(mul(mul(inv[phi], g), phi)))
            return (y1(g), y2(mul(g, phi)), y2(mul(inv[phi], g)))
        return xi

    def perm(g, v):
        return v if g[1] % 2 == 0 or mutant == "φ trivial on V" else (v[0], v[2], v[1])

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y)) % 2

    xi, xi2 = vec(eta), vec(eta2)
    assert all(sum(xi(g)) % 2 == 0 and sum(xi2(g)) % 2 == 0 for g in els)
    (ya1, ya2), (yb1, yb2) = chars(eta), chars(eta2)
    s1 = solve_cochain(mul, els, lambda g, h: ya1(g) * yb1(h) % 2)
    s2 = solve_cochain(mul, h2, lambda g, h: ya2(g) * yb2(h) % 2)
    out = set()
    for b1 in s1:
        for b2 in s2:
            def b(g):
                if g[1] % 2 == 0:
                    return (b1[g] + b2[g] + b2[mul(mul(inv[phi], g), phi)]) % 2
                return (b1[g] + b2[mul(g, phi)] + b2[mul(inv[phi], g)]) % 2

            assert all((b(g) + b(h) + b(mul(g, h))) % 2 == dot(xi(g), perm(g, xi2(h))) for g in els for h in els)

            def f(g, h):
                c = xi(g) if mutant == "ω dropped" else (lambda v: (v[2], v[0], v[1]))(xi(g))
                return ((g[1] % 2) * b(h) + dot(c, perm(g, xi2(h)))) % 2

            assert all((f(h, k) + f(mul(g, h), k) + f(g, mul(h, k)) + f(g, h)) % 2 == 0
                       for g in els for h in els for k in els[:8]), "not a cocycle"

            def emul(x, y):
                return (mul(x[0], y[0]), (x[1] + y[1] + f(x[0], y[0])) % 2)

            w = emul(emul((phi, 0), (t, 0)), (inv[phi], f(phi, inv[phi])))
            for _ in range(1 if mutant == "t^-1 for t^-q" else q8):
                w = emul(w, (inv[t], f(t, inv[t])))
            assert w[0] == (0, 0)
            out.add((b1[t], w[1]))
    return out


def tame_check():
    """a_q = b₁(t) + τ with τ = 1 exactly in case B2 where ξ is inert at the prime of degree 1 (u = 1), for q mod 8 =
    1, 3, 5, 7; and the number of the three mutants that change the result"""
    zero = (0, 0, 0)
    ok, bad = True, Counter()
    for q8 in (1, 3, 5, 7):
        for u in (0, 1):
            lam = (u, u, 1)
            for case, (e, x) in (("A", (zero, lam)), ("B1", (lam, zero)), ("B2", (lam, lam))):
                tau = int(case == "B2" and u == 1)
                want = {(0, tau), (1, 1 ^ tau)}
                ok &= tame_inv(q8, e, x) == want
                for m in ("ω dropped", "φ trivial on V", "t^-1 for t^-q"):
                    try:
                        bad[m] += tame_inv(q8, e, x, m) != want
                    except AssertionError:
                        bad[m] += 1
    return ok, bad



def class_table(pari, L0, Lpol, xs, places):
    """every nonzero class of the span of xs, by bitmask: its element of L, its triviality at the places, and its
    parity of the valuation at the prime of L of degree 2 over each q_k"""
    tab = {}
    for m in range(1, 2 ** len(xs)):
        u = pari(1)
        for i, x in enumerate(xs):
            if m >> i & 1:
                u = pari.lift(pari.Mod(u * x, Lpol))
        par = []
        for q in places[1:]:
            p2 = next(p for p in pari.idealprimedec(L0, q) if int(p[3]) == 2)
            par.append(int(pari.nfeltval(L0, u, p2)) % 2)
        tab[m] = (u, tuple(int(loc_sq(pari, L0, u, v)) for v in places), tuple(par))
    return tab


def options(tab, mi, mj):
    """the ordered bases (ξ, ξ') of the plane of mi, mj, those with ξ trivial at 2 first"""
    plane = (mi, mj, mi ^ mj)
    out = [(e, x) for e in plane for x in plane if e != x]
    return sorted(out, key=lambda o: (not tab[o[0]][1][0], o))


def field_data(pari, L0, tab, mask, S, primes, cache):
    if mask not in cache:
        eta = tab[mask][0]
        rnf = pari.rnfequation(L0, pari("x") ** 2 - eta, 1)
        F = pari.bnfinit(rnf[0], 1)
        els = norm_square_basis(pari, F, f2_space(pari, F, sorted(S)))
        sy = {p: symbols(pari, F, els, p) for p in primes}
        assert all(v is not None for v in sy.values())
        cache[mask] = dict(F=F, R=pari.rnfinit(L0, pari("x") ** 2 - eta), theta=pari.lift(rnf[1]), els=els, sy=sy)
    return cache[mask]


def solve_option(pari, Lnf, fld, target, primes):
    """α in F(S, 2) with square norm to Q and N_{F/L}(α) ≡ target, and its symbols at the cell primes"""
    F, R = fld["F"], fld["R"]
    for c in itertools.product((0, 1), repeat=len(fld["els"])):
        if not any(c):
            continue
        al = combine(pari, F, fld["els"], c)
        nrm = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, al)))
        if same_class(pari, Lnf, nrm, target):
            vec = {}
            for p in primes:
                a, b = (sum(x * y for x, y in zip(c, sv)) % 2 for sv in fld["sy"][p])
                assert a == b
                vec[p] = a
            return al, vec
    return None


def valuation_bits(pari, L0, F, theta, al, q):
    """the parities of v(α) at the primes of F over the prime of L of degree 1 over q, and over that of degree 2, and
    the number of primes over the first; a prime of F is over the first exactly when it divides z, an element of L
    with v = 1 there and 0 at the other"""
    prs = pari.idealprimedec(L0, q)
    p1 = next(p for p in prs if int(p[3]) == 1)
    p2 = next(p for p in prs if int(p[3]) == 2)
    z = pari.idealchinese(L0, pari.matrix(2, 2, [p1, 1, p2, 1]), pari.vector(2, [0, 1]))
    zf = pari.subst(pari.lift(pari.nfbasistoalg(L0, z)), "t", theta)
    over1, over2, n1 = set(), set(), 0
    for pr in pari.idealprimedec(F, q):
        v = int(pari.nfeltval(F, al, pr)) % 2
        if int(pari.nfeltval(F, zf, pr)) > 0:
            over1.add(v)
            n1 += 1
        else:
            over2.add(v)
    return over1, over2, n1


def constants(pari, L0, tab, F, theta, al, e, x, qs):
    """for the basis (ξ, ξ') = (e, x) and α, at each q_k: the case (A: ξ zero at q, B1: ξ' zero at q, B2: neither),
    the parity of v_𝔔(α), whether F is inert at the prime of degree 1 (n1 = 1), and the correction τ, which is 1 in
    case B2 where F is inert"""
    out = []
    for k, q in enumerate(qs, start=1):
        over1, over2, n1 = valuation_bits(pari, L0, F, theta, al, q)
        assert len(over1) == 1
        case = "A" if tab[e][1][k] else "B1" if tab[x][1][k] else "B2"
        out.append(dict(par=next(iter(over1)), par2=max(over2) if over2 else 0, case=case, inert=int(n1 == 1),
                        tau=int(case == "B2" and n1 == 1)))
    return out


def hilbert_two(pari, d, F, al):
    """[(−d, α)_𝔓 = −1] at the two primes 𝔓 of F over 2 of degree 1, which agree"""
    prs = [pr for pr in pari.idealprimedec(F, 2) if int(pr[2]) == 3 and int(pr[3]) == 1]
    assert len(prs) == 2
    h = {int(pari.nfhilbert(F, -d, al, pr) == -1) for pr in prs}
    assert len(h) == 1
    return h.pop()


def predicted3(byx, prs, aq):
    """M_c of every class from the classes 0, e₁, e₂ and the constants a_{q1}, a_{q2} of each entry"""
    out = {}
    for x in itertools.product((0, 1), repeat=4):
        out[x] = {}
        for pr in prs:
            A = byx[BASE3[0]][pr]
            b1, b2 = byx[BASE3[1]][pr] ^ A, byx[BASE3[2]][pr] ^ A
            out[x][pr] = (A + b1 * x[0] + b2 * x[1] + aq[pr][0] * x[2] + aq[pr][1] * x[3]) % 2
    return out


def check_constants(pari, byx, lin, raw, prs, cons, cls, r):
    """the constants a_q = parity + τ against the fitted linear parts, the three base matrices against all 16 M_c and
    the law at the twists of the other 13 classes, and the mutants without τ, with the parity at the degree-2 primes,
    and with one base matrix flipped"""
    aq = {pr: tuple(c["par"] ^ c["tau"] for c in cons[pr]) for pr in prs}
    fit = {pr: (lin[pr][2], lin[pr][3]) for pr in prs}
    pred = predicted3(byx, prs, aq)
    law = sum(rank_law(cls[x], prs, raw, pred[x], r) for x in cls if x not in BASE3)
    bb = {e: dict(byx[e]) for e in BASE3}
    bb[(1, 0, 0, 0)][prs[0]] ^= 1
    pm = predicted3(bb, prs, aq)
    return dict(ok=aq == fit, pred=all(pred[x] == byx[x] for x in byx), law=law,
                nlaw=sum(len(cls[x]) for x in cls if x not in BASE3),
                law_mut=sum(rank_law(cls[x], prs, raw, pm[x], r) for x in cls if x not in BASE3) > 0,
                no_tau=sum(c["par"] != f for pr in prs for c, f in zip(cons[pr], fit[pr])),
                par2=sum(c["par2"] != f for pr in prs for c, f in zip(cons[pr], fit[pr])),
                cases=Counter((c["case"], "inert" if c["inert"] else "split") for pr in prs for c in cons[pr]))


def stretch(pari, d, Lpol, Lnf, L0, res, data, label, coord, q1, q2, r):
    """the valuation step at one pair: with the α_ij of the proof, and with bases preferring ξ trivial at 2"""
    xs = res["xs"]
    tab = class_table(pari, L0, Lpol, xs, (2, q1, q2))
    primes = sorted({p for n in data for p in factorint(n)})
    S = [2, d, q1, q2]
    qs = (q1, q2)
    cls = {}
    for n in data:
        cls.setdefault(coords_of(n, q1, q2), {})[n] = data[n]
    prs = sorted(res["ent"])
    byx0 = {coord(c): res["Mc"][c] for c in res["Mc"]}
    cons0 = {}
    for pr, (vec, key, (F, els, c)) in res["ent"].items():
        i, j = pr
        mx = (1 << i) ^ (1 << j) if key == "xixj" else 1 << j
        theta = pari.lift(pari.rnfequation(L0, pari("x") ** 2 - xs[i], 1)[1])
        cons0[pr] = constants(pari, L0, tab, F, theta, combine(pari, F, els, c), 1 << i, mx, qs)
    ramified = all(tab[m][2][k - 1] == 1 for m in tab for k in (1, 2) if not tab[m][1][k])
    orig = check_constants(pari, byx0, res["lin"], res["raw"], prs, cons0, cls, r)
    cache, ent, raw, cons, loc = {}, {}, {}, {}, {}
    chosen = Counter()
    for pr in prs:
        i, j = pr
        got = None
        for e, x in options(tab, 1 << i, 1 << j):
            fld = field_data(pari, L0, tab, e, S, primes, cache)
            got = solve_option(pari, Lnf, fld, tab[x][0], primes)
            if got:
                break
        assert got, pr
        al, vec = got
        ent[pr], raw[pr] = (vec, None, None), vec
        cons[pr] = constants(pari, L0, tab, fld["F"], fld["theta"], al, e, x, qs)
        loc[pr] = hilbert_two(pari, d, fld["F"], al) if tab[e][1][0] else None
        chosen["ξ trivial at 2" if tab[e][1][0] else "ξ not trivial at 2"] += 1
    classes, Mc, multi = P.fit_law(pari, data, label, coord, ent, r, raw)
    lin, nok, nent = P.affine_correct(Mc, label, coord, r, label(1))
    new = check_constants(pari, {coord(c): Mc[c] for c in Mc}, lin, raw, prs, cons, cls, r)
    hil = [(loc[pr], lin[pr][1]) for pr in prs if loc[pr] is not None]
    return dict(orig=orig, new=new, multi=multi, nok=nok, nent=nent, hil=sum(a == b for a, b in hil),
                nhil=len(hil), chosen=chosen, ramified=ramified)


def run_pair(pari, pool, d, a4, a6, Lpol, Lnf, L0, ns, q1, q2, r, tag):
    t0 = time.time()
    f = {n: I.fund(q1 * q2 * n) for n in ns}
    got, fb = I.ranks(pool, set(f.values()))
    data = {n: got[f[n]][2] for n in ns}
    assert all(got[f[n]][1] + got[f[n]][2] == r for n in ns)

    def label(n):
        return (n % 8, kron(-n, q1), kron(-n, q2))

    def coord(c):
        return (int(c[0] % 4 == 3), int(c[0] in (3, 5)), int(c[1] < 0), int(c[2] < 0))

    def delta(p):
        return tuple(x ^ y for x, y in zip(coord(label(p)), coord(label(1))))

    res = P.law_family(pari, d, Lpol, Lnf, L0, a4, a6, data, label, coord, delta, [q1, q2], r, P.random.Random(1), -1,
                       [1])
    prs = sorted(res["M"])
    raw = res["raw"]
    Mc = res["Mc"]
    byx = {coord(c): Mc[c] for c in Mc}
    assert len(byx) == 16 and res["multi"] == 0
    hyp = hypotheses(pari, d, Lpol, Lnf, res["xs"], q1, q2)
    hyp_mut = {m: hypotheses(pari, d, Lpol, Lnf, res["xs"], q1, q2, m) for m in
               ("root in Q_2", "three real places", "d = 7", "q split in K", "odd valuation", "n* = d n")}
    sep = sum(is_sum({x: byx[x][pr] for x in byx}) for pr in prs)
    aff = sum(is_affine({x: byx[x][pr] for x in byx}) for pr in prs)
    pred = predicted({e: byx[e] for e in BASE}, prs)
    five_ok = all(pred[x] == byx[x] for x in byx)
    cls = {}
    for n in data:
        cls.setdefault(coords_of(n, q1, q2), {})[n] = data[n]
    base = set(BASE)
    other = {n: s for x, dd in cls.items() if x not in base for n, s in dd.items()}
    law_other = sum(rank_law({n: s for n, s in cls[x].items()}, prs, raw, pred[x], r) for x in cls if x not in base)
    law_B = P.check_law(data, res["vecs"], res["M"], r)
    h = {x: byx[x][prs[0]] for x in byx}
    h1 = dict(h)
    h1[(1, 1, 1, 1)] ^= 1
    h2 = {x: v ^ int(x[:2] == (0, 0)) for x, v in h.items()}
    bb = {e: dict(byx[e]) for e in BASE}
    bb[(1, 0, 0, 0)][prs[0]] ^= 1
    pm = predicted(bb, prs)
    m_five = sum(rank_law(cls[x], prs, raw, pm[x], r) for x in cls if x not in base)
    m_flip = P.check_law(data, res["vecs"], {pr: v ^ 1 for pr, v in res["M"].items()}, r)
    m_drop = sum(P.alt_rank(res["M"], r) != s for s in data.values())
    ctrl = dict(hyp=all(hyp_mut[m] for m in hyp_mut), claim1=not is_sum(h1), claim2=is_sum(h2) and not is_affine(h2),
                five=m_five > 0, law_flip=m_flip > 0, law_drop=m_drop > 0)
    nent = len(prs)
    sv = stretch(pari, d, Lpol, Lnf, L0, res, data, label, coord, q1, q2, r)
    print(f"  {tag} d = {d}, q = ({q1}, {q2}): r = {r}, {len(data)} twists, hypotheses failed {hyp}; entries separable "
          f"(claim 1) {sep} of {nent}, affine (claim 2) {aff} of {nent}; the other 11 M_c predicted from the five base "
          f"classes: {five_ok}, law at their {len(other)} twists, failures {law_other}; Law B at all {len(data)}, "
          f"failures {law_B}; controls fail: {ctrl}; ellrank direct {fb}; {time.time() - t0:.0f} s", flush=True)
    o, nw = sv["orig"], sv["new"]
    print(f"    val: constants of the α_ij of the proof by case {dict(o['cases'])}: a_q = parity of v_𝔔(α) + τ equals "
          f"the fitted b₃, b₄ at all {2 * sv['nent']}: {o['ok']}, three base matrices predict all 16: {o['pred']}, law "
          f"at their {o['nlaw']} twists failures {o['law']}; mutants fail: no τ at {o['no_tau']}, degree-2 parity at "
          f"{o['par2']}, one base matrix flipped {o['law_mut']}; refit with bases preferring ξ trivial at 2 "
          f"{dict(sv['chosen'])}: one M_c per class {sv['multi'] == 0}, affine {sv['nok']} of {sv['nent']}, constants "
          f"{nw['ok']}, three base matrices {nw['pred']}, law failures {nw['law']}; b₂ = Hilbert symbol where ξ is "
          f"trivial at 2: {sv['hil']} of {sv['nhil']}; every class nonzero at q_k has odd valuation at the prime "
          f"of degree 2: {sv['ramified']}", flush=True)
    assert sv["multi"] == 0 and sv["nok"] == sv["nent"] and sv["hil"] == sv["nhil"] and sv["ramified"]
    for c in (o, nw):
        assert c["ok"] and c["pred"] and c["law"] == 0 and c["law_mut"]
    assert not hyp and sep == aff == nent and five_ok and law_other == 0 and law_B == 0 and all(ctrl.values())
    return dict(twists=len(data), other=len(other), ent=nent, ctrl=ctrl, fb=fb, sv=sv)


def pair_section(d, workers, nmax, t0, tot, limit=None):
    I.init(d, 2 * 10 ** 9)
    pari = I._st["pari"]
    pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    Lnf = pari.nfinit(Lpol)
    L0 = pari.bnfinit(Lpol, 1)
    dev, fresh = P.pick_pairs(pari, d, 300)
    nss = {2: P.family_ns(pari, E, d, nmax), 4: P.family_ns(pari, E, d, 2 * nmax)}
    with get_context("spawn").Pool(workers, initializer=I.init, initargs=(d, 7 * 10 ** 8)) as pool:
        for tag, lst in (("dev", dev), ("fresh", fresh)):
            for _, x, y, r, v, c in lst[:limit]:
                R = run_pair(pari, pool, d, a4, a6, Lpol, Lnf, L0, nss[r], x, y, r, tag)
                tot["pairs"] += 1
                tot["twists"] += R["twists"]
                tot["other"] += R["other"]
                tot["entries"] += R["ent"]
                tot["fb"] += R["fb"]
                for k, v in R["ctrl"].items():
                    tot[k] += v
                sv = R["sv"]
                for tag2, c in (("orig", sv["orig"]), ("new", sv["new"])):
                    tot[f"{tag2} constants"] += 2 * sv["nent"]
                    tot[f"{tag2} no_tau"] += c["no_tau"]
                    tot[f"{tag2} par2"] += c["par2"]
                    tot[f"{tag2} twists"] += c["nlaw"]
                    tot[f"{tag2} law_mut"] += c["law_mut"]
                    for k, v in c["cases"].items():
                        tot[f"{tag2} {' '.join(k)}"] += v
                tot["hilbert"] += sv["nhil"]
                tot["entries2"] += sv["nent"]
    print(f"d = {d} pairs done, {time.time() - t0:.0f} s", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="*", default=list(DS))
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--nmax", type=int, default=4000)
    ap.add_argument("--limit", type=int, default=None, help="pairs per list and d, for a quick run")
    a = ap.parse_args()
    t0 = time.time()
    ok, bad = tame_check()
    print(f"tame model: Γ of order {TN * TF}, a_q = b₁(t) + τ in cases A, B1, B2 at q mod 8 = 1, 3, 5, 7 and both "
          f"unit classes of ξ at the prime of degree 1: {ok}; mutants changing the result or the cocycle condition, of "
          f"24 runs each: {dict(bad)}; {time.time() - t0:.0f} s", flush=True)
    assert ok and all(v > 0 for v in bad.values())
    tot = Counter()
    for d in a.d:
        pair_section(d, a.workers, a.nmax, t0, tot, a.limit)
    print(f"total: {tot['pairs']} pairs, {tot['entries']} entries, {tot['twists']} twists, of which {tot['other']} in "
          f"the eleven predicted classes; ellrank direct at {tot['fb']}; controls failing at "
          f"{ {k: tot[k] for k in ('hyp', 'claim1', 'claim2', 'five', 'law_flip', 'law_drop')} } of {tot['pairs']} "
          f"pairs; {time.time() - t0:.0f} s")
    for tag2 in ("orig", "new"):
        cases = {k[len(tag2) + 1:]: v for k, v in tot.items() if k.startswith(tag2 + " ") and k.split(" ")[1] in
                 ("A", "B1", "B2")}
        print(f"val, {tag2}: {tot[tag2 + ' constants']} constants a_q of {tot['entries2']} entries by case {cases}; "
              f"a_q = parity + τ at all; law at {tot[tag2 + ' twists']} twists of the 13 predicted classes; mutants "
              f"failing: no τ at {tot[tag2 + ' no_tau']}, degree-2 parity at {tot[tag2 + ' par2']} constants, one "
              f"base matrix flipped at {tot[tag2 + ' law_mut']} of {tot['pairs']} pairs")
        assert tot[tag2 + " law_mut"] == tot["pairs"] and tot[tag2 + " no_tau"] > 0 and tot[tag2 + " par2"] > 0
    print(f"b₂ is the Hilbert symbol at {tot['hilbert']} entries")
    assert all(tot[k] == tot["pairs"] for k in ("hyp", "claim1", "claim2", "five", "law_flip", "law_drop"))



if __name__ == "__main__":
    main()
