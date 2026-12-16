"""Lemma 11: at d = 7 the Rédei matrices of (83), (84) and (93)–(102) are the z₇- and z̄₇-Selmer matrices.

E_D: y² = x(x − De₂)(x − De₃), e₂ = −10 − z₇, e₃ = −11 + z₇ = ē₂, D = u w π_𝔫 as in heegner33.py. Under
√−7 = i√7 the endomorphism z₇ kills (De₃, 0) and z̄₇ kills (De₂, 0), which part 1 checks on the lattice. So
x − De₂ mod squares is the Kummer map of z₇ and x − De₃ that of z̄₇, sending the other 2-torsion point to D√−7 and
−D√−7. Write d = ε Π μ_j^(x_j), μ_j = (−1)^(t_j) λ_j, ε ∈ ⟨−1, z₇, z̄₇, √−7⟩. Its matrix has:

  - a row per 𝔭_i, d ∈ ⟨δ⟩ with δ = ±D√−7: off the diagonal (μ_j/𝔭_i), the diagonal fixed by row sums s, where
    s_i = [((−1)^T u w κ/𝔭_i) = −1], κ = ±√−7, T = Σ t_j; and the symbols of −1, z₇, z̄₇, √−7, which reciprocity
    makes m = a + a', ℓ = a + b + a', ℓ' = a + a' + b' and a;
  - a row per basis vector of the annihilator of the local image at z₇, z̄₇ and √−7, of orders 4, 2, 2 for z₇ and
    2, 4, 2 for z̄₇; the image comes from heegner33.py's point search, projected to one coordinate.

Part 2 checks all of it against heegner33.selmer at sample 𝔫: dim Sel₂ = 2 dim Sel_(z₇) = 2 dim Sel_(z̄₇), and
dim Sel_(z₇) − 1 = corank R for every line of the page.

Part 3 is the proof for every k. Both matrices are a common core A, the k × k block on the 𝔭_i, and a border whose
columns on the 𝔭_i and rows on the x_j lie in the span of the vectors a, b, a', b', with constant corner. A is only
used through A·1 = s and 1·A = (Σa + 1)a + (Σa' + 1)a' + (Σm)t + T m + s, the second by c_ij + c_ji = a_i a_j +
a'_i a'_j. The moves, valid for every A: border row and column operations; adding all 𝔭-rows to a border row, or
all x-columns to a border column; removing a pivot of the corner whose row is 0 on the x_j or whose column is 0 on
the 𝔭_i; removing a zero column, which adds 1 to the corank. For each line, conjugate and class of the four sums
Σa, Σb, Σa', Σb' mod 2, the script reduces both matrices and finds them equal up to these moves, with one more
zero column on the Selmer side when δ = 0. So dim Sel − 1 = corank R = k + q − δ − rank R.

usage: uv run -q --with numpy --with cypari2 python proofs/two_adic/redei7.py
"""

import itertools
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))

import cypari2                                                           # noqa: E402
import heegner22 as G                                                    # noqa: E402
import heegner33 as H                                                    # noqa: E402
import twist                                                             # noqa: E402
from twist import leg, rank2                                             # noqa: E402

GEN = H.GEN                                                              # −1, z₇, z̄₇, √−7
BASIS = ("a0", "b0", "a1", "b1")                                         # a, b, a', b'
VEC = {"a0": (1, 0, 0, 0), "b0": (0, 1, 0, 0), "a1": (0, 0, 1, 0), "b1": (0, 0, 0, 1), "zero": (0, 0, 0, 0),
       "m": (1, 0, 1, 0), "lz": (1, 1, 1, 0), "lzb": (1, 0, 1, 1)}
SYMB = [VEC["m"], VEC["lz"], VEC["lzb"], VEC["a0"]]                      # (g/𝔭) of g in GEN
LAWS = [(83, "1", "1", True, "zero", "m", (), 0), (84, "1", "1", False, "zero", "a0", (), 0)]
LAWS += [(law, u, ub, k3, t, s, bd, dl) for law, u, ub, k3, f, t, s, bd, dl in G.LAWS]
UNITS = dict(G.UNITS, **{"1": (1, 0)})


def add(u, v):
    return tuple(x ^ y for x, y in zip(u, v))


def dot(u, v):
    return sum(x & y for x, y in zip(u, v)) & 1


def scale(c, u):
    return tuple(c & x for x in u)


def hilb2(c, e):
    """Hilbert symbol on Q₂*/Q₂*², classes as in heegner33.q2cls"""
    v, i, v2, j = c & 1, c >> 1, e & 1, e >> 1
    eps, eps2 = i & 1, j & 1
    om, om2 = (i & 1) ^ (i >> 1), (j & 1) ^ (j >> 1)
    return (eps & eps2) ^ (v & om2) ^ (v2 & om)


def hilbt(c, e, m):
    """tame Hilbert symbol, classes (valuation, residue non-square), (−1)^m the symbol of −1"""
    v, r, v2, r2 = c & 1, c >> 1, e & 1, e >> 1
    return (v & v2 & m) ^ (r & v2) ^ (r2 & v)


def perp(W, n, h):
    out = [e for e in range(1 << n) if all(h(w, e) == 0 for w in W)]
    basis, span = [], {0}
    for e in out:
        if e not in span:
            basis.append(e)
            span |= {x ^ e for x in span}
    return basis


def signature(x):
    return H.cls2(x, 0), H.cls2(x, 1), H.cls7(H.to7(x))


SIG = {}
for _bits in itertools.product((0, 1), repeat=4):
    _y = (1, 0)
    for _bit, _g in zip(_bits, GEN):
        _y = H.km(_y, _g) if _bit else _y
    SIG[signature(_y)] = _bits
assert len(SIG) == 16                                                    # the local classes separate ⟨GEN⟩ mod squares


def bits_of(x):
    """exponents of x mod squares in ⟨−1, z₇, z̄₇, √−7⟩, for x in that group"""
    return SIG[signature(x)]


def images():
    """one-coordinate images: [iso][place][class of D], iso 0 = z₇ (x − De₂), 1 = z̄₇ (x − De₃)"""
    out = [[{}, {}, {}], [{}, {}, {}]]
    for pl in (0, 1):
        for dc in range(8):
            W = H.image2(dc, pl)
            out[0][pl][dc] = {b for _, b in W}
            out[1][pl][dc] = {a ^ b for a, b in W}
    for dc in range(4):
        W = H.image7(dc)
        out[0][2][dc] = {b for _, b in W}
        out[1][2][dc] = {a ^ b for a, b in W}
    sizes = {(iso, pl): {len(W) for W in out[iso][pl].values()} for iso in (0, 1) for pl in range(3)}
    assert sizes == {(0, 0): {4}, (0, 1): {2}, (0, 2): {2}, (1, 0): {2}, (1, 1): {4}, (1, 2): {2}}, sizes
    assert all(H.isgroup({(w, 0) for w in W}) for x in out for y in x for W in y.values())
    return out


def kernels():
    """which 2-torsion point each of z₇, z̄₇ kills, by the lattice of y² = x(x² + 21x + 112)"""
    pari = cypari2.Pari()
    pari("default(realprecision, 40)")
    pari("E7 = ellinit([0, 21, 0, 112, 0]); W7 = E7.omega; "
         "M7 = [real(W7[1]), real(W7[2]); imag(W7[1]), imag(W7[2])]; z7 = (1 + sqrt(-7))/2;")
    pari("lat7(z) = my(c = matsolve(M7, [real(z); imag(z)])[,1]); abs(c[1] - round(c[1])) + abs(c[2] - round(c[2])) "
         "< 1e-20")
    out = pari("vector(3, i, my(h = [W7[1]/2, W7[2]/2, (W7[1] + W7[2])/2][i], P = ellztopoint(E7, h)); "
               "[round(2*real(P[1])), round(imag(P[1])^2 * 4), sign(imag(P[1])), lat7(z7*h), lat7(conj(z7)*h)])")
    got = {(int(r[0]), int(r[1]), int(r[2])): (int(r[3]), int(r[4])) for r in out}
    # e₃ = −11 + z₇ = −21/2 + √−7/2 and e₂ = −21/2 − √−7/2
    assert got == {(0, 0, 0): (0, 0), (-21, 7, 1): (1, 0), (-21, 7, -1): (0, 1)}, got
    return "z₇ kills (De₃, 0) and z̄₇ kills (De₂, 0)"


# part 2: the matrices at sample 𝔫

def selmer1(ps, rs, gens, u, k3odd, img, iso):
    w, wpi = H.twist_unit(gens, k3odd)
    D = H.km(u, wpi)
    kappa = (-1, 2) if iso == 0 else (1, -2)
    basis = list(GEN) + list(gens)
    rows = []
    for pl in (0, 1):
        for e in perp(img[iso][pl][H.cls2(D, pl)], 3, hilb2):
            rows.append([hilb2(H.cls2(g, pl), e) for g in basis])
    for e in perp(img[iso][2][H.cls7(H.to7(D))], 2, lambda c, e: hilbt(c, e, 1)):
        rows.append([hilbt(H.cls7(H.to7(g)), e, 1) for g in basis])
    for j, (p, r) in enumerate(zip(ps, rs)):
        def res(x):
            return int(leg((x[0] + x[1] * r) % p, p) == -1)
        rest = H.km(H.km(u, w), kappa)
        for i, g in enumerate(gens):
            rest = H.km(rest, g) if i != j else rest
        dl = 1 | (res(rest) << 1)
        cl = [res(g) << 1 for g in GEN] + [(1 if i == j else res(g) << 1) for i, g in enumerate(gens)]
        for e in perp({0, dl}, 2, lambda c, e: hilbt(c, e, p % 4 == 3)):
            rows.append([hilbt(c, e, p % 4 == 3) for c in cl])
    assert len(rows) == len(basis)
    return len(basis) - rank2(rows)


def sample(P, F, rng, count, k):
    keys = sorted(P)
    out = []
    while len(out) < count:
        ps = sorted(rng.sample(keys, k))
        prs = []
        for n, p in enumerate(ps):
            r, A, B = P[p]
            if n and rng.random() < 0.5:
                r, A, B = G.conj(p, r, A, B)
            prs.append((p, r, A, B))
        out.append(prs)
    return out


def part2(img):
    F = twist.Field(7)
    P = F.primes(3000)
    rng = random.Random(7)
    A2, A7 = H.tables()
    ident = sel = 0
    for p, (r, A, B) in P.items():
        bt = G.info(F, p, r, A, B)
        assert bt["m"] == bt["a0"] ^ bt["a1"] and bt["lz"] == bt["a0"] ^ bt["b0"] ^ bt["a1"]
        assert bt["lzb"] == bt["a0"] ^ bt["a1"] ^ bt["b1"]
        assert int(leg((-1 + 2 * r) % p, p) == -1) == bt["a0"]
        ident += 1
    counts = {}
    for k, count in ((1, 120), (2, 120), (3, 80), (4, 40)):
        for prs in sample(P, F, rng, count, k):
            ps, rs = [x[0] for x in prs], [x[1] for x in prs]
            gens = [(x[2], x[3]) for x in prs]
            bits = [G.info(F, *x) for x in prs]
            c = [[int(i != j and leg((gens[j][0] + gens[j][1] * rs[i]) % ps[i], ps[i]) == -1) for j in range(k)]
                 for i in range(k)]
            for i, j in itertools.combinations(range(k), 2):
                assert c[i][j] ^ c[j][i] == (bits[i]["a0"] & bits[j]["a0"]) ^ (bits[i]["a1"] & bits[j]["a1"])
            k3odd = sum(p % 4 == 3 for p in ps) % 2 == 1
            for law, u, ub, k3, t, s, bd, dl in LAWS:
                if k3 != k3odd:
                    continue
                for side, name in ((0, u), (1, ub)):
                    sw = (lambda x: G.SWAP[x]) if side else (lambda x: x)
                    R = twist.redei(bits, c, sw(t), sw(s), [(sw(x), sw(y)) for x, y in bd], 1)
                    corank = len(R) - rank2(R) - dl
                    full = H.selmer(ps, rs, gens, UNITS[name], k3odd, A2, A7)
                    s0 = selmer1(ps, rs, gens, UNITS[name], k3odd, img, 0)
                    s1 = selmer1(ps, rs, gens, UNITS[name], k3odd, img, 1)
                    assert full == 2 * s0 == 2 * s1 and s0 - 1 == corank, (law, name, ps, full, s0, s1, corank)
                    S = sums(bits)
                    tt, ss = sw(t), sw(s)
                    assert nullity(page_form(tt, ss, [(sw(x), sw(y)) for x, y in bd], S), bits, c) == corank + dl
                    for iso, sv in ((0, s0), (1, s1)):
                        assert nullity(selmer_form(UNITS[name], k3odd, tt, S, img, iso), bits, c) == sv
                    counts[law] = counts.get(law, 0) + 1
                    sel += 1
    return ident, sel, counts


def sums(bits):
    return tuple(sum(b[n] for b in bits) % 2 for n in BASIS)


def vec(coef, bits):
    return [dot(coef, tuple(b[n] for n in BASIS)) for b in bits]


def nullity(F, bits, c):
    """the corank of the matrix that F stands for, at the bits and symbols of a given 𝔫"""
    k = len(bits)
    m, t, sv = vec(VEC["m"], bits), vec(F.t, bits), vec(F.s, bits)
    A = [[(c[i][j] ^ (m[i] & t[j])) if i != j else 0 for j in range(k)] for i in range(k)]
    for i in range(k):
        A[i][i] = (sum(A[i]) + sv[i]) % 2
    cols = [vec(f, bits) for f in F.Phi]
    rows = [vec(g, bits) for g in F.Psi]
    M = [A[i] + [col[i] for col in cols] for i in range(k)] + [rows[r] + list(F.C[r]) for r in range(len(rows))]
    return k + len(cols) - rank2(M)


# part 3: the formal reduction

class Form:
    """a bordered matrix with formal core: Phi[c] and Psi[r] coefficient vectors in a, b, a', b'"""

    def __init__(self, s, t, S, Phi, Psi, C):
        self.s, self.t, self.S = s, t, S
        self.Phi, self.Psi, self.C = [tuple(x) for x in Phi], [tuple(x) for x in Psi], [list(r) for r in C]
        self.zero = 0
        A, B, A1, B1 = S
        M, T = A ^ A1, dot(t, S)
        self.sigma = add(add(add(scale(A ^ 1, VEC["a0"]), scale(A1 ^ 1, VEC["a1"])),
                             add(scale(M, t), scale(T, VEC["m"]))), s)

    def vrow(self):
        return self.sigma, [dot(f, self.S) for f in self.Phi]

    def vcol(self):
        return self.s, [dot(f, self.S) for f in self.Psi]

    def drop_row(self, r):
        del self.Psi[r]
        del self.C[r]

    def drop_col(self, c):
        del self.Phi[c]
        for row in self.C:
            del row[c]

    def pivot_row(self, r):
        """row r is 0 on the x_j"""
        cols = [c for c, x in enumerate(self.C[r]) if x]
        if not cols:
            self.drop_row(r)
            return
        c = cols[0]
        for r2 in range(len(self.C)):
            if r2 != r and self.C[r2][c]:
                self.C[r2] = [x ^ y for x, y in zip(self.C[r2], self.C[r])]
        f = self.Phi[c]
        self.Phi = [add(g, f) if self.C[r][c2] and c2 != c else g for c2, g in enumerate(self.Phi)]
        self.Phi[c] = (0, 0, 0, 0)
        self.drop_row(r)
        self.drop_col(c)

    def pivot_col(self, c):
        """column c is 0 on the 𝔭_i"""
        rows = [r for r in range(len(self.C)) if self.C[r][c]]
        if not rows:
            self.drop_col(c)
            self.zero += 1
            return
        r = rows[0]
        for c2 in range(len(self.Phi)):
            if c2 != c and self.C[r][c2]:
                for row in self.C:
                    row[c2] ^= row[c]
        g = self.Psi[r]
        self.Psi = [add(h, g) if self.C[r2][c] and r2 != r else h for r2, h in enumerate(self.Psi)]
        self.drop_row(r)
        self.drop_col(c)

    def step(self):
        n = len(self.Psi)
        for size in range(1, n + 1):
            for sub in itertools.combinations(range(n), size):
                for v in (0, 1):
                    x = self.sigma if v else (0, 0, 0, 0)
                    for r in sub:
                        x = add(x, self.Psi[r])
                    if any(x):
                        continue
                    r0 = sub[0]
                    row = [0] * len(self.Phi)
                    if v:
                        row = self.vrow()[1]
                    for r in sub:
                        row = [a ^ b for a, b in zip(row, self.C[r])]
                    self.Psi[r0], self.C[r0] = (0, 0, 0, 0), row
                    self.pivot_row(r0)
                    return True
        n = len(self.Phi)
        for size in range(1, n + 1):
            for sub in itertools.combinations(range(n), size):
                for v in (0, 1):
                    x = self.s if v else (0, 0, 0, 0)
                    for c in sub:
                        x = add(x, self.Phi[c])
                    if any(x):
                        continue
                    c0 = sub[0]
                    col = self.vcol()[1] if v else [0] * len(self.Psi)
                    for c in sub:
                        col = [a ^ self.C[r][c] for r, a in enumerate(col)]
                    self.Phi[c0] = (0, 0, 0, 0)
                    for r in range(len(self.C)):
                        self.C[r][c0] = col[r]
                    self.pivot_col(c0)
                    return True
        return False

    def reduce(self):
        while self.step():
            pass
        return self


def express(target, gens):
    """coefficients of target in gens, which are independent, or None"""
    for co in itertools.product((0, 1), repeat=len(gens)):
        x = (0, 0, 0, 0)
        for c, g in zip(co, gens):
            x = add(x, scale(c, g))
        if x == target:
            return co
    return None


def inv(M):
    n = len(M)
    return rank2([list(r) for r in M]) == n if n else True


def equivalent(F1, F2):
    """F2 from F1 by border operations and the two sums, given independent borders"""
    if (len(F1.Psi), len(F1.Phi)) != (len(F2.Psi), len(F2.Phi)):
        return False
    rows = [express(x, F1.Psi + [F1.sigma]) for x in F2.Psi]
    cols = [express(x, F1.Phi + [F1.s]) for x in F2.Phi]
    if None in rows or None in cols:
        return False
    Hm, eta = [r[:-1] for r in rows], [r[-1] for r in rows]
    Gm, kap = [c[:-1] for c in cols], [c[-1] for c in cols]
    if not (inv(Hm) and inv(Gm)):
        return False
    vr = F1.vrow()[1]
    C1 = [[0] * len(F1.Phi) for _ in F2.Psi]
    for r2, (h, e) in enumerate(zip(Hm, eta)):
        for c in range(len(F1.Phi)):
            C1[r2][c] = (sum(h[r] & F1.C[r][c] for r in range(len(F1.Psi))) + (e & vr[c])) & 1
    vc = [dot(x, F1.S) for x in F2.Psi]
    for r2 in range(len(F2.Psi)):
        for c2, (g, k) in enumerate(zip(Gm, kap)):
            x = (sum(g[c] & C1[r2][c] for c in range(len(F1.Phi))) + (k & vc[r2])) & 1
            if x != F2.C[r2][c2]:
                return False
    return True


def page_form(t, s, bd, S):
    q = len(bd)
    score = VEC[s]
    for x, _ in bd:
        score = add(score, VEC[x])
    J = [[1 if b != b2 else (dot(VEC[y], S) ^ ((q - 1) & 1)) for b2 in range(q)] for b, (_, y) in enumerate(bd)]
    return Form(score, VEC[t], S, [VEC[x] for x, _ in bd], [VEC[y] for _, y in bd], J)


def selmer_form(u, k3odd, t, S, img, iso):
    A, B, A1, B1 = S
    T = dot(VEC[t], S)
    w = ((1, -2) if A % 2 == 0 else (-1, 2)) if k3odd else ((1, 0) if A % 2 == 0 else (-1, 0))
    wb = [0, 0, 0, 0] if not k3odd else [0, 0, 0, 1]
    if (k3odd and A % 2 == 0) or (not k3odd and A % 2 == 1):
        wb[0] ^= 1
    ub = bits_of(u)
    kap = (0, 0, 0, 1) if iso == 0 else (1, 0, 0, 1)
    g = add(add(add(ub, wb), kap), (T, 0, 0, 0))
    s = (0, 0, 0, 0)
    for bit, v in zip(g, SYMB):
        s = add(s, scale(bit, v))
    uw = H.km(u, w)
    assert bits_of(uw) == add(ub, tuple(wb))

    def unitcls(eps, om):
        return {(0, 0): 0, (1, 1): 1, (0, 1): 2, (1, 0): 3}[eps, om] << 1
    dcl = [H.cls2(uw, 0) ^ unitcls(A, B), H.cls2(uw, 1) ^ unitcls(A1, B1), H.cls7(H.to7(uw))]
    tv = VEC[t]
    Psi, C = [], []
    for pl in (0, 1):
        lam = add(VEC["a0" if pl == 0 else "a1"], tv), VEC["b0" if pl == 0 else "b1"]
        for e in perp(img[iso][pl][dcl[pl]], 3, hilb2):
            eps, v = (e >> 1) & 1, e & 1
            Psi.append(add(scale(eps, lam[0]), scale(v, lam[1])))
            C.append([hilb2(H.cls2(x, pl), e) for x in GEN])
    for e in perp(img[iso][2][dcl[2]], 2, lambda c, e: hilbt(c, e, 1)):
        Psi.append(scale(e & 1, tv))
        C.append([hilbt(H.cls7(H.to7(x)), e, 1) for x in GEN])
    return Form(s, tv, S, list(SYMB), Psi, C)


def transpose(F):
    """the transposed matrix: its core is R(t', 1·A) with a and a' swapped in t, by c_ij + c_ji = a_i a_j + a'_i a'_j"""
    assert F.t in (VEC["a0"], VEC["a1"])
    t2 = (F.t[2], F.t[1], F.t[0], F.t[3])
    C = [[F.C[r][c] for r in range(len(F.Psi))] for c in range(len(F.Phi))]
    return Form(F.sigma, t2, F.S, F.Psi, F.Phi, C)


def dual(img):
    """dim Sel_(z₇) = dim Sel_(z̄₇): the z₇ matrix with t = a against the transposed z̄₇ matrix with t = a'"""
    n = 0
    for law, u, ub, k3, t, s, bd, dl in LAWS:
        for name in sorted({u, ub}):
            for S in itertools.product((0, 1), repeat=4):
                if (S[0] ^ S[2]) != int(k3):
                    continue
                for iso in (0, 1):
                    F1 = selmer_form(UNITS[name], k3, "a0", S, img, iso)
                    F2 = transpose(selmer_form(UNITS[name], k3, "a1", S, img, 1 - iso))
                    assert F1.s == F2.s and F1.t == F2.t
                    F1.reduce()
                    F2.reduce()
                    assert equivalent(F1, F2) and F1.zero == F2.zero, (law, name, S, iso)
                    n += 1
    return n


def part3(img):
    out, cases = [], 0
    for law, u, ub, k3, t, s, bd, dl in LAWS:
        for side, name in ((0, u), (1, ub))[:1 if u == ub else 2]:
            sw = (lambda x: G.SWAP[x]) if side else (lambda x: x)
            tt, ss, bb = sw(t), sw(s), [(sw(x), sw(y)) for x, y in bd]
            used = set()
            for S in itertools.product((0, 1), repeat=4):
                if (S[0] ^ S[2]) != int(k3):
                    continue
                R = page_form(tt, ss, bb, S).reduce()
                hit = None
                for iso in (0, 1):
                    F = selmer_form(UNITS[name], k3, tt, S, img, iso)
                    if F.s != page_form(tt, ss, bb, S).s:
                        continue
                    F.reduce()
                    if equivalent(F, R) and F.zero - R.zero == 1 - dl:
                        hit = iso
                        break
                assert hit is not None, (law, name, S)
                used.add("z₇" if hit == 0 else "z̄₇")
                cases += 1
            out.append(f"({law}) u = {name}, k₃ {'odd' if k3 else 'even'}: dim Sel − 1 = corank R at all 8 classes "
                       f"of the sums, by Sel_{'/'.join(sorted(used))}")
    return cases, out


def part4(img, rng, count=400):
    """random bits and symbols with c_ij + c_ji = a_i a_j + a'_i a'_j: the reduction must hold at all of them"""
    n = 0
    for law, u, ub, k3, t, s, bd, dl in LAWS:
        for side, name in ((0, u), (1, ub)):
            sw = (lambda x: G.SWAP[x]) if side else (lambda x: x)
            tt, ss, bb = sw(t), sw(s), [(sw(x), sw(y)) for x, y in bd]
            done = 0
            while done < count:
                k = rng.randint(1, 7)
                bits = [{x: rng.randint(0, 1) for x in BASIS} for _ in range(k)]
                S = sums(bits)
                if S[0] ^ S[2] != int(k3):
                    continue
                c = [[0] * k for _ in range(k)]
                for i, j in itertools.combinations(range(k), 2):
                    c[i][j] = rng.randint(0, 1)
                    c[j][i] = c[i][j] ^ (bits[i]["a0"] & bits[j]["a0"]) ^ (bits[i]["a1"] & bits[j]["a1"])
                want = nullity(page_form(tt, ss, bb, S), bits, c) + 1 - dl
                got = [nullity(F, bits, c) for F in (selmer_form(UNITS[name], k3, tt, S, img, iso) for iso in (0, 1))
                       if F.s == page_form(tt, ss, bb, S).s]
                assert got and all(g == want for g in got), (law, name, bits, c)
                pair = [nullity(selmer_form(UNITS[name], k3, "a0", S, img, iso), bits, c) for iso in (0, 1)]
                assert pair[0] == pair[1] == want, (law, name, bits, c, pair)
                done += 1
                n += 1
    return n


def controls(img):
    """the formal match with s toggled by m, the last border dropped, or t toggled between 0 and a"""
    out = {}
    for name, change in (("s + m", lambda t, s, bd: (t, "m" if s == "zero" else None, bd)),
                         ("last border dropped", lambda t, s, bd: (t, s, bd[:-1]) if bd else None),
                         ("t toggled", lambda t, s, bd: ("zero" if t != "zero" else "a0", s, bd))):
        ok = total = 0
        for law, u, ub, k3, t, s, bd, dl in LAWS:
            new = change(t, s, bd)
            if new is None or new[1] is None:
                continue
            t2, s2, bd2 = new
            for S in itertools.product((0, 1), repeat=4):
                if (S[0] ^ S[2]) != int(k3):
                    continue
                R = page_form(t2, s2, bd2, S).reduce()
                hit = False
                for iso in (0, 1):
                    F = selmer_form(UNITS[u], k3, t2, S, img, iso)
                    if F.s == page_form(t2, s2, bd2, S).s:
                        F.reduce()
                        hit |= equivalent(F, R) and F.zero - R.zero == 1 - dl
                ok += hit
                total += 1
        out[name] = (ok, total)
    return out


def main():
    print(kernels())
    img = images()
    print("one-coordinate images of orders 4, 2, 2 (z₇) and 2, 4, 2 (z̄₇) at z₇, z̄₇, √−7, at every class of D")
    ident, sel, counts = part2(img)
    print(f"m = a + a', ℓ = a + b + a', ℓ' = a + a' + b', (√−7/𝔭) = (−1)^a at all {ident} split p < 3000; "
          f"c_ij + c_ji = a_i a_j + a'_i a'_j at every pair below")
    print(f"dim Sel₂ = 2 dim Sel_(z₇) = 2 dim Sel_(z̄₇) and dim Sel_(z₇) − 1 = corank R at all {sel} cases of 360 𝔫 "
          f"with k = 1 to 4, per law: {dict(sorted(counts.items()))}")
    cases, out = part3(img)
    for line in out:
        print(line)
    print(f"# Lemma 11: {cases} formal cases, every line, conjugate and class of (Σa, Σb, Σa', Σb') mod 2")
    print(f"dim Sel_(z₇) = dim Sel_(z̄₇): the z₇ matrix and the transposed z̄₇ matrix agree formally at all "
          f"{dual(img)} cases")
    n = part4(img, random.Random(11))
    print(f"at {n} random bits and symbols, k = 1 to 7, the matrices of R, Sel_(z₇) and Sel_(z̄₇) have the coranks "
          f"the reduction gives")
    for name, (ok, total) in controls(img).items():
        print(f"control, {name}: a formal match at {ok} of {total} cases")


if __name__ == "__main__":
    main()
