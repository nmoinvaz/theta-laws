"""Lemma 12: over Q(√−3) the matrices M and M̂ of (111)–(115) are the 2-Selmer matrix over F₄ = O/2.

E_D: y² = x³ + D³, D = u w π_𝔫 as in heegner34.py, with 2-torsion e_i = −D ζ^(i−1), ζ = ω². The 2-descent gives
X_i = x − e_i mod squares, and [ζ](x, y) = (ζx, y) acts by (X₁, X₂) ↦ (X₁X₂, X₁). So d = X₂ + w X₁, w ∈ F₄ with
w² = w + 1, makes Sel₂ ⊂ K(S, 2) ⊗ F₄ an F₄-subspace, and each local image an F₄-subspace. With the Hilbert symbol
( , )_v, H(d, e) = Σ (b, b')_v d_b e_b'² is a nondegenerate sesquilinear form, and d lies in an image W exactly
where H(d, e) = 0 for e in an F₄-basis of its annihilator. Write d = Σ g ⊗ x_g over g = −1, 2, √−3, λ_j:

  - at 𝔭_i the image is spanned by δ(T₁) = (3D², −D(1 − ζ)), so the row is Σ_(j≠i) c_ij x_j + ρ_i x_i + (ε/𝔭_i) = 0
    with ρ_i = Σ_(j≠i) c_ij + s_i + w m_i, s_i = [(−uw√−3/𝔭_i) = −1], since 1 − ζ = ζ²√−3 and (3/𝔭_i) = (−1)^(m_i);
  - the symbols of −1, 2, √−3 at 𝔭_i are m, ℓ', ℓ. A primary λ is 1 mod √−3, as χ₀(λ) = 1 forces on (O/12)*, so a
    square at √−3. By reciprocity its symbols at 2 with −1, 2, √−3 are m, ℓ', ℓ, which fix its class there:
    cls₂(λ) = m·[8] + ℓ·[2] + ℓ'·[12] in heegner34's coordinates. Its symbol with a second one is then
    m_j ℓ_i + m_i ℓ_j + m_i m_j, which is c_ij + c_ji;
  - at 2 and √−3 the images have F₄-dimension 2 and 1, orders 16 and 4 by Schaefer's Lemma 3.8, found by heegner34's
    point search.

So the Selmer matrix is a core A, A_ij = c_ij with row sums s + w m, and a border in the span of m, ℓ, ℓ' with
constant corner, a function of u and the sums Σm, Σℓ, Σℓ' mod 2. A is used only through A·1 = s + w m and
1·A = s + w m + (Σℓ + Σm + 1) m + (Σm) ℓ, by c_ij + c_ji = m_j ℓ_i + m_i ℓ_j + m_i m_j. The moves of Lemma 11, over F₄,
and the Frobenius x ↦ x², reduce it to the page's M or M̂ with one zero column more, for every line and class of the
sums. So dim_F₄ Sel₂ − 1 = corank M.

usage: uv run -q --with numpy --with cypari2 python proofs/two_adic/redei3.py
"""

import itertools
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))

import cypari2                                                           # noqa: E402
import eisenstein                                                        # noqa: E402
import heegner26 as G                                                    # noqa: E402
import heegner34 as H                                                    # noqa: E402
from twist import leg                                                    # noqa: E402

pari = cypari2.Pari()
MUL, INV = G.MUL, G.INV
W, W2 = G.W, G.W2                                                        # w and w² = 1 + w
FROB = [0, 1, 3, 2]
GEN = H.GEN                                                              # −1, 2, √−3
NAMES = ("m", "l", "l2")
VEC = {"m": (1, 0, 0), "l": (0, 1, 0), "l2": (0, 0, 1), "zero": (0, 0, 0), "l2m": (1, 0, 1), "ll2": (0, 1, 1),
       "lml2": (1, 1, 1)}
SYMB = [VEC["m"], VEC["l2"], VEC["l"]]                                   # (g/𝔭) of g in GEN
LAMBDA2 = {"m": 8, "l": 2, "l2": 12}                                     # cls₂ of a primary λ, by its bits
UNITS = G.UNITS
LAWS = G.LAWS


def fmul(a, b):
    return MUL[a][b]


def vadd(u, v):
    return tuple(x ^ y for x, y in zip(u, v))


def vscale(c, u):
    return tuple(MUL[c][x] for x in u)


def vdot(u, S):
    out = 0
    for x, s in zip(u, S):
        out ^= MUL[x][s]
    return out


def rank4(M):
    M = [list(r) for r in M]
    rk = 0
    ncol = len(M[0]) if M else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(M)) if M[i][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        iv = INV[M[rk][c]]
        M[rk] = [MUL[iv][x] for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c]:
                f = M[i][c]
                M[i] = [x ^ MUL[f][y] for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk


# local symbols

pari("K3 = nfinit(t^2 - t + 1); P2 = idealprimedec(K3, 2)[1]; P3 = idealprimedec(K3, 3)[1];")


def elt(x):
    return f"({x[0]} + ({x[1]})*t)"


def rep3(c):
    x = (-1, 2) if c & 1 else (1, 0)                                     # √−3 = −1 + 2ω
    return H.km(x, (-1, 0)) if c >> 1 else x


HIL2 = [[int(pari(f"nfhilbert(K3, {elt(H.rep2(a))}, {elt(H.rep2(b))}, P2)") == -1) for b in range(16)]
        for a in range(16)]
HIL3 = [[int(pari(f"nfhilbert(K3, {elt(rep3(a))}, {elt(rep3(b))}, P3)") == -1) for b in range(4)] for a in range(4)]
assert all(H.cls2(H.rep2(c)) == c for c in range(16)) and all(H.cls3(H.to3(rep3(c))) == c for c in range(4))


def tame(m):
    return [[(a & b & 1 & m) ^ ((a >> 1) & b & 1) ^ ((b >> 1) & a & 1) for b in range(4)] for a in range(4)]


def f4vec(pair, n):
    """X₂ + w X₁ as an F₄-vector on the n bits of K_v*/K_v*²"""
    c1, c2 = pair
    return tuple(((c2 >> b) & 1) ^ MUL[W][(c1 >> b) & 1] for b in range(n))


def herm(d, e, hil):
    out = 0
    n = len(d)
    for b in range(n):
        for b2 in range(n):
            if hil[1 << b][1 << b2] and d[b] and e[b2]:
                out ^= MUL[d[b]][MUL[e[b2]][e[b2]]]
    return out


def span4(vs):
    out = {tuple([0] * len(vs[0]))} if vs else set()
    for v in vs:
        out = {vadd(x, vscale(c, v)) for x in out for c in range(4)}
    return out


def perp(Wv, n, hil):
    """an F₄-basis of the annihilator of Wv under H"""
    allv = [e for e in itertools.product(range(4), repeat=n) if all(herm(w, e, hil) == 0 for w in Wv)]
    basis, sp = [], {tuple([0] * n)}
    for e in allv:
        if e not in sp:
            basis.append(e)
            sp = span4(basis)
    assert len(sp) == len(allv)
    return basis


def coeff(c, e, hil):
    """H(c ⊗ 1, e), the coefficient of a global g of class c"""
    n = len(e)
    return herm(tuple((c >> b) & 1 for b in range(n)), e, hil)


def images():
    out2, out3 = {}, {}
    for c in range(16):
        Wp = H.image2(c)
        assert len(Wp) == 16 and all(((a ^ b), a) in Wp for a, b in Wp)           # an F₄-subspace of dimension 2
        out2[c] = {f4vec(x, 4) for x in Wp}
    for c in range(4):
        Wp = H.image3(c)
        assert len(Wp) == 4 and all(((a ^ b), a) in Wp for a, b in Wp)
        out3[c] = {f4vec(x, 2) for x in Wp}
    return out2, out3


def signature(x):
    return H.cls2(x), H.cls3(H.to3(x))


SIG = {}
for _bits in itertools.product((0, 1), repeat=3):
    _y = (1, 0)
    for _bit, _g in zip(_bits, GEN):
        _y = H.km(_y, _g) if _bit else _y
    SIG[signature(_y)] = _bits
assert len(SIG) == 8


# part 2: the matrix at sample 𝔫

def selmer4(ps, rs, gens, u, k3odd, img):
    w, wpi = H.twist_unit(gens, k3odd)
    D = H.km(u, wpi)
    basis = list(GEN) + list(gens)
    rows = []
    for e in perp(img[0][H.cls2(D)], 4, HIL2):
        rows.append([coeff(H.cls2(g), e, HIL2) for g in basis])
    for e in perp(img[1][H.cls3(H.to3(D))], 2, HIL3):
        rows.append([coeff(H.cls3(H.to3(g)), e, HIL3) for g in basis])
    zeta = H.ZETA
    for j, (p, r) in enumerate(zip(ps, rs)):
        def res(x):
            return int(leg((x[0] + x[1] * r) % p, p) == -1)
        rest = H.km(u, w)
        for i, g in enumerate(gens):
            rest = H.km(rest, g) if i != j else rest
        x2 = H.km(H.km((-1, 0), rest), H.ks((1, 0), zeta))               # −D(1 − ζ)/λ_j
        tor = (res((3, 0)) << 1, 1 | (res(x2) << 1))                    # δ(T₁) = (3D², −D(1 − ζ))
        hil = tame(p % 4 == 3)
        Wv = span4([f4vec(tor, 2)])
        cl = [res(g) << 1 for g in GEN] + [(1 if i == j else res(g) << 1) for i, g in enumerate(gens)]
        for e in perp(Wv, 2, hil):
            rows.append([coeff(c, e, hil) for c in cl])
    assert len(rows) == len(basis)
    return len(basis) - rank4(rows)


def sample(P, rng, count, k):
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


def bitvecs(prs):
    m = [int(p % 12 == 7) for p, r, A, B in prs]
    ell = [int(A % 4 == 3) for p, r, A, B in prs]
    l2 = [int(leg(2, p) == -1) for p, r, A, B in prs]
    return {"m": m, "l": ell, "l2": l2}


def part1():
    """the local classes of a primary λ, from χ₀ and the Hilbert symbols at 2"""
    E = eisenstein.Eisen()
    n = 0
    for A, B in itertools.product(range(24), repeat=2):
        if (A * A + A * B + B * B) % 2 and (A * A + A * B + B * B) % 3 and abs(E.chi0[A, B] - 1) < 1e-9:
            assert (A - B) % 3 == 1                                          # ω ≡ −1 mod √−3
            n += 1
    units = [c for c in range(16) if c & 1 == 0]
    for bits in itertools.product((0, 1), repeat=3):
        want = 0
        for bit, name in zip(bits, NAMES):
            want ^= LAMBDA2[name] if bit else 0
        sym = dict(zip(NAMES, bits))
        hits = [c for c in units if [HIL2[c][H.cls2(g)] for g in GEN] == [sym["m"], sym["l2"], sym["l"]]]
        assert hits == [want], (bits, hits)
    for b1, b2 in itertools.product(itertools.product((0, 1), repeat=3), repeat=2):
        c1 = c2 = 0
        for x, y, name in zip(b1, b2, NAMES):
            c1 ^= LAMBDA2[name] if x else 0
            c2 ^= LAMBDA2[name] if y else 0
        m1, l1, _ = b1
        m2, l2, _ = b2
        assert HIL2[c1][c2] == (m2 & l1) ^ (m1 & l2) ^ (m1 & m2)
    return n


def part2(img):
    P = eisenstein.Eisen().primes(3000)
    for p, (r, A, B) in P.items():
        bv = bitvecs([(p, r, A, B)])
        want = 0
        for n in NAMES:
            want ^= LAMBDA2[n] if bv[n][0] else 0
        assert H.cls2((A, B)) == want and H.cls3(H.to3((A, B))) == 0
        assert [int(leg((g[0] + g[1] * r) % p, p) == -1) for g in GEN] == [bv["m"][0], bv["l2"][0], bv["l"][0]]
    A2, _, A3 = H.tables()
    rng = random.Random(3)
    n, counts = 0, {}
    for k, count in ((1, 120), (2, 120), (3, 80), (4, 40)):
        for prs in sample(P, rng, count, k):
            ps, rs, gens = [x[0] for x in prs], [x[1] for x in prs], [(x[2], x[3]) for x in prs]
            bv = bitvecs(prs)
            c = [[int(i != j and leg((gens[j][0] + gens[j][1] * rs[i]) % ps[i], ps[i]) == -1) for j in range(k)]
                 for i in range(k)]
            for i, j in itertools.combinations(range(k), 2):
                assert c[i][j] ^ c[j][i] == (bv["m"][j] & bv["l"][i]) ^ (bv["m"][i] & bv["l"][j]) ^ \
                    (bv["m"][i] & bv["m"][j])
            k3odd = sum(bv["m"]) % 2 == 1
            S = tuple(sum(bv[x]) % 2 for x in NAMES)
            assert H.twist_unit(gens, k3odd)[0] == twist_sign(S)
            for law, u, odd, g0, s, b in LAWS:
                if odd != k3odd:
                    continue
                bits = dict(bv, zero=[0] * k, l2m=[x ^ y for x, y in zip(bv["m"], bv["l2"])],
                            ll2=[x ^ y for x, y in zip(bv["l"], bv["l2"])],
                            lml2=[x ^ y ^ z for x, y, z in zip(bv["l"], bv["m"], bv["l2"])])
                bd = None if b is None else (bits[b[0]], bits[b[1]], b[2])
                Mx = G.matrix(c, bits[s], bv["m"], bd)
                corank = len(Mx) - rank4(Mx)
                full = H.selmer(ps, rs, gens, UNITS[u], k3odd, A2, A3)
                s4 = selmer4(ps, rs, gens, UNITS[u], k3odd, img)
                assert full == 2 * s4 and s4 - 1 == corank, (law, u, ps, full, s4, corank)
                assert nullity(page_form(s, b, S), bv, c) == corank
                assert nullity(selmer_form(UNITS[u], odd, S, img), bv, c) == s4
                counts[law] = counts.get(law, 0) + 1
                n += 1
    return n, counts


# part 3: the formal reduction over F₄

class Form:
    """a bordered matrix over F₄ with core A_ij = c_ij and row sums s, borders in the span of m, ℓ, ℓ'"""

    def __init__(self, s, S, Phi, Psi, C):
        self.s, self.S = tuple(s), S
        self.Phi, self.Psi, self.C = [tuple(x) for x in Phi], [tuple(x) for x in Psi], [list(r) for r in C]
        self.zero = 0
        M, L, L2 = S
        self.sigma = vadd(self.s, ((L ^ M ^ 1), M, 0))

    def frob(self):
        F = Form(tuple(FROB[x] for x in self.s), self.S, [tuple(FROB[x] for x in f) for f in self.Phi],
                 [tuple(FROB[x] for x in g) for g in self.Psi], [[FROB[x] for x in r] for r in self.C])
        return F

    def vrow(self):
        return self.sigma, [vdot(f, self.S) for f in self.Phi]

    def vcol(self):
        return self.s, [vdot(g, self.S) for g in self.Psi]

    def drop_row(self, r):
        del self.Psi[r]
        del self.C[r]

    def drop_col(self, c):
        del self.Phi[c]
        for row in self.C:
            del row[c]

    def pivot_row(self, r):
        cols = [c for c, x in enumerate(self.C[r]) if x]
        if not cols:
            self.drop_row(r)
            return
        c = cols[0]
        iv = INV[self.C[r][c]]
        self.C[r] = [MUL[iv][x] for x in self.C[r]]
        for r2 in range(len(self.C)):
            if r2 != r and self.C[r2][c]:
                f = self.C[r2][c]
                self.C[r2] = [x ^ MUL[f][y] for x, y in zip(self.C[r2], self.C[r])]
        f = self.Phi[c]
        self.Phi = [vadd(g, vscale(self.C[r][c2], f)) if c2 != c else g for c2, g in enumerate(self.Phi)]
        self.drop_row(r)
        self.drop_col(c)

    def pivot_col(self, c):
        rows = [r for r in range(len(self.C)) if self.C[r][c]]
        if not rows:
            self.drop_col(c)
            self.zero += 1
            return
        r = rows[0]
        iv = INV[self.C[r][c]]
        for row in self.C:
            row[c] = MUL[iv][row[c]]
        for c2 in range(len(self.Phi)):
            if c2 != c and self.C[r][c2]:
                f = self.C[r][c2]
                for row in self.C:
                    row[c2] ^= MUL[f][row[c]]
        g = self.Psi[r]
        self.Psi = [vadd(h, vscale(self.C[r2][c], g)) if r2 != r else h for r2, h in enumerate(self.Psi)]
        self.drop_row(r)
        self.drop_col(c)

    def step(self):
        n = len(self.Psi)
        for co in itertools.product(range(4), repeat=n):
            if not any(co):
                continue
            for v in range(4):
                x = vscale(v, self.sigma)
                for c, g in zip(co, self.Psi):
                    x = vadd(x, vscale(c, g))
                if any(x):
                    continue
                r0 = next(i for i, c in enumerate(co) if c)
                row = [MUL[v][y] for y in self.vrow()[1]]
                for c, r in zip(co, self.C):
                    row = [a ^ MUL[c][b] for a, b in zip(row, r)]
                self.Psi[r0], self.C[r0] = (0, 0, 0), row
                self.pivot_row(r0)
                return True
        n = len(self.Phi)
        for co in itertools.product(range(4), repeat=n):
            if not any(co):
                continue
            for v in range(4):
                x = vscale(v, self.s)
                for c, f in zip(co, self.Phi):
                    x = vadd(x, vscale(c, f))
                if any(x):
                    continue
                c0 = next(i for i, c in enumerate(co) if c)
                col = [MUL[v][y] for y in self.vcol()[1]]
                for c, ci in zip(co, range(n)):
                    col = [a ^ MUL[c][self.C[r][ci]] for r, a in enumerate(col)]
                self.Phi[c0] = (0, 0, 0)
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
    for co in itertools.product(range(4), repeat=len(gens)):
        x = (0, 0, 0)
        for c, g in zip(co, gens):
            x = vadd(x, vscale(c, g))
        if x == target:
            return co
    return None


def equivalent(F1, F2):
    if (len(F1.Psi), len(F1.Phi)) != (len(F2.Psi), len(F2.Phi)):
        return False
    rows = [express(x, F1.Psi + [F1.sigma]) for x in F2.Psi]
    cols = [express(x, F1.Phi + [F1.s]) for x in F2.Phi]
    if None in rows or None in cols:
        return False
    Hm, eta = [r[:-1] for r in rows], [r[-1] for r in rows]
    Gm, kap = [c[:-1] for c in cols], [c[-1] for c in cols]
    if (Hm and rank4(Hm) < len(Hm)) or (Gm and rank4(Gm) < len(Gm)):
        return False
    vr = F1.vrow()[1]
    C1 = []
    for h, e in zip(Hm, eta):
        row = [MUL[e][x] for x in vr]
        for hr, r in zip(h, F1.C):
            row = [a ^ MUL[hr][b] for a, b in zip(row, r)]
        C1.append(row)
    vc = [vdot(x, F1.S) for x in F2.Psi]
    for r2 in range(len(F2.Psi)):
        for c2, (g, k) in enumerate(zip(Gm, kap)):
            x = MUL[k][vc[r2]]
            for gc, y in zip(g, C1[r2]):
                x ^= MUL[gc][y]
            if x != F2.C[r2][c2]:
                return False
    return True


def page_form(s, b, S):
    sc = vadd(VEC[s], (W, 0, 0))                                         # s + w m
    if b is None:
        return Form(sc, S, [], [], [])
    x, y, e = b
    sc = vadd(sc, VEC[x])
    return Form(sc, S, [VEC[x]], [VEC[y]], [[e ^ vdot(VEC[y], S)]])


def twist_sign(S):
    """w with w π_𝔫 ≡ 1 mod 4, as π_𝔫 ≡ (−1)^Σℓ (1 + 2ω)^Σm mod 4"""
    M, L, L2 = S
    return ((1, -2) if L % 2 == 0 else (-1, 2)) if M else ((1, 0) if L % 2 == 0 else (-1, 0))


def selmer_form(u, k3odd, S, img):
    M, L, L2 = S
    w = twist_sign(S)
    uw = H.km(u, w)
    g = SIG[signature(H.km(H.km((-1, 0), uw), (-1, 2)))]                 # −uw√−3
    s = (0, 0, 0)
    for bit, v in zip(g, SYMB):
        s = vadd(s, vscale(bit, v))
    s = vadd(s, (W, 0, 0))
    pi2 = (LAMBDA2["m"] if M else 0) ^ (LAMBDA2["l"] if L else 0) ^ (LAMBDA2["l2"] if L2 else 0)
    Psi, C = [], []
    for e in perp(img[0][H.cls2(uw) ^ pi2], 4, HIL2):
        Psi.append(tuple(coeff(LAMBDA2[n], e, HIL2) for n in NAMES))
        C.append([coeff(H.cls2(x), e, HIL2) for x in GEN])
    for e in perp(img[1][H.cls3(H.to3(uw))], 2, HIL3):
        Psi.append((0, 0, 0))
        C.append([coeff(H.cls3(H.to3(x)), e, HIL3) for x in GEN])
    return Form(s, S, list(SYMB), Psi, C)


def nullity(F, bv, c):
    k = len(c)

    def vec(coef):
        return [vdot(coef, tuple(bv[n][i] for n in NAMES)) for i in range(k)]
    sv = vec(F.s)
    A = [[c[i][j] if i != j else 0 for j in range(k)] for i in range(k)]
    for i in range(k):
        x = sv[i]
        for j in range(k):
            x ^= A[i][j]
        A[i][i] = x
    cols = [vec(f) for f in F.Phi]
    rows = [vec(g) for g in F.Psi]
    Mx = [A[i] + [col[i] for col in cols] for i in range(k)] + [rows[r] + list(F.C[r]) for r in range(len(rows))]
    return k + len(cols) - rank4(Mx)


def part3(img):
    out, cases = [], 0
    for law, u, odd, g0, s, b in LAWS:
        frob = 0
        for S in itertools.product((0, 1), repeat=3):
            if S[0] != int(odd):
                continue
            R = page_form(s, b, S)
            F = selmer_form(UNITS[u], odd, S, img)
            if F.s != R.s:
                F = F.frob()
                frob += 1
            assert F.s == R.s, (law, u, S)
            R.reduce()
            F.reduce()
            assert equivalent(F, R) and F.zero - R.zero == 1, (law, u, S)
            cases += 1
        out.append(f"({law}) u = {u}, k₃ {'odd' if odd else 'even'}: dim Sel − 1 = corank at all 4 classes of the "
                   f"sums, {frob} of them after x ↦ x²")
    return cases, out


def part4(img, rng, count=600):
    n = 0
    for law, u, odd, g0, s, b in LAWS:
        done = 0
        while done < count:
            k = rng.randint(1, 7)
            bv = {x: [rng.randint(0, 1) for _ in range(k)] for x in NAMES}
            S = tuple(sum(bv[x]) % 2 for x in NAMES)
            if S[0] != int(odd):
                continue
            c = [[0] * k for _ in range(k)]
            for i, j in itertools.combinations(range(k), 2):
                c[i][j] = rng.randint(0, 1)
                c[j][i] = c[i][j] ^ (bv["m"][j] & bv["l"][i]) ^ (bv["m"][i] & bv["l"][j]) ^ (bv["m"][i] & bv["m"][j])
            assert nullity(selmer_form(UNITS[u], odd, S, img), bv, c) == nullity(page_form(s, b, S), bv, c) + 1
            done += 1
            n += 1
    return n


def controls(img):
    out = {}
    for name, change in (("ω m dropped", "drop"), ("s toggled", "toggle"), ("M for M̂", "border")):
        ok = total = 0
        for law, u, odd, g0, s, b in LAWS:
            if change == "border" and b is None:
                continue
            for S in itertools.product((0, 1), repeat=3):
                if S[0] != int(odd):
                    continue
                R = page_form("l" if (change == "toggle" and s == "zero") else
                              ("zero" if change == "toggle" else s), None if change == "border" else b, S)
                if change == "drop":
                    R = Form(vadd(R.s, (W, 0, 0)), S, R.Phi, R.Psi, R.C)
                hit = False
                for F in (selmer_form(UNITS[u], odd, S, img),):
                    for G2 in (F, F.frob()):
                        if G2.s == R.s:
                            R2 = Form(R.s, S, R.Phi, R.Psi, R.C).reduce()
                            hit |= equivalent(G2.reduce(), R2) and G2.zero - R2.zero == 1
                ok += hit
                total += 1
        out[name] = (ok, total)
    return out


def main():
    img = images()
    print("local images: F₄-subspaces of orders 16 at 2 and 4 at √−3, at every class of D")
    print(f"χ₀(β) = 1 gives β ≡ 1 mod √−3 at all {part1()} classes of (O/24)*; the unit class at 2 with symbols "
          f"(m, ℓ', ℓ) against (−1, 2, √−3) is m·[8] + ℓ·[2] + ℓ'·[12], and two such have symbol m₂ℓ₁ + m₁ℓ₂ + m₁m₂")
    n, counts = part2(img)
    print("primary λ: cls₂ = m·[8] + ℓ·[2] + ℓ'·[12], a square at √−3, and (−1, 2, √−3 / 𝔭) = (m, ℓ', ℓ), at every "
          "split p < 3000; c_ij + c_ji = m_j ℓ_i + m_i ℓ_j + m_i m_j at every pair below")
    print(f"dim Sel₂ = 2 dim_F₄ Sel₂ and dim_F₄ Sel₂ − 1 = corank M at all {n} cases of 360 𝔫 with k = 1 to 4, per "
          f"law: {dict(sorted(counts.items()))}")
    cases, out = part3(img)
    for line in out:
        print(line)
    print(f"# Lemma 12: {cases} formal cases, every line and class of (Σm, Σℓ, Σℓ') mod 2")
    print(f"at {part4(img, random.Random(12))} random bits and symbols, k = 1 to 7, the Selmer matrix has the corank "
          f"of the page's plus 1")
    for name, (ok, total) in controls(img).items():
        print(f"control, {name}: a formal match at {ok} of {total} cases")


if __name__ == "__main__":
    main()
