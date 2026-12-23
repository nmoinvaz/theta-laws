"""The level 4d² of the weighted counts of (190), by the Weil representation, at d = 11, 19, 43, 67 and 163.

For a form Q on L = Z³ with Gram matrix G, a prime q ∤ 4d, a linear form μ and a vector v isotropic mod q, the count
S(qm) is the m-th coefficient of F = Θ_w | U(q) = Σ_{x ∈ L, q | Q(x)} w(x) e((Q(x)/q) z), with
w(x) = (μ(x)/d) ω(x mod q). The steps:

  weil     K₀ = {y ∈ qL : μ(y) ≡ 0 mod d} with the form Q/q is an even lattice with F = Σ_γ v(γ) θ_{K₀+γ}, v supported
           on L/K₀ ⊂ D = K₀'/K₀, v = v_q ⊗ v'' for D = D_q ⊕ D'', D_q = (L/qL, Q/q) and v_q = ω·1_{Q ≡ 0}. This
           checks, for the forms of the proof and for every class of the genus,
             D has order 2^a q³ d^b and D_q has order q³;
             the level of K₀ is q·l'' with l'' | 4d², so D'' has level l'' | 4d²;
             v_q is fixed by ρ_{D_q}(T) and ρ_{D_q}(S), exactly in Z[ζ_q];
           and proves F ∈ M_3/2(Γ0(4d²)) with the theta multiplier (proofs/inert-190.md, "The level 4d²").
           Controls: the indicator of the cone Q ≡ 0 mod q, ω with one sign changed, and a linear character on the cone
           are not fixed.
  numeric  without the theory: G(γz)/θ(γz)³ = G(z)/θ(z)³ at z = −δ/c + i/c for γ = (a b; c δ) with c = 4d² (and
           2·4d², 3·4d² at d ≤ 67, q ∤ k), outside Γ0(4d²q²), from the series of F and of θ. Controls: the same
           series with ω replaced by a linear character on the cone, and by ω with one sign changed.

  character ρ_D(Ã)ᵀ v = λ(A) v for A ∈ Γ0(4d²), computed from a word of A in S̃, T̃ on D = D_q ⊕ D_2 ⊕ D_d (Jordan
           pieces at d, D_d by FFT), without Lemma 5.13, and ψ(A) = λ(A) φ_A(τ)³ / (θ(Aτ)/θ(τ))³ = 1, i.e. the
           character of F/θ³ on Γ0(4d²) is trivial. Controls: v_q = cone indicator, ω with one sign changed, a linear
           character on the cone, the dual representation, the weight (k/d) replaced by 1, and A ∈ Γ0(2d²) ∖ Γ0(4d²).
           Also every class of the genus at d ≤ 67. Skipped for q > 11.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_190_level.py --d 11
       [--step weil|numeric|character]
"""

import argparse
import itertools
import math
import time
from fractions import Fraction

import cypari2
import numpy as np

from inert_190_proof import AUX, COMBOS, done, level, sublattice
from inert_weighted import EXPLICIT, counts, genus, gram, isotropic, legendre, points, unit_form


def table(G, v, q, kind="omega", flip=None):
    """weights on (Z/q)³ in the order of itertools.product: ω·1_{Q ≡ 0 mod q}, or the cone indicator, with the sign of
    the flip-th point of the support changed"""
    Ga, v = np.array(G, dtype=np.int64), np.array(v, dtype=np.int64)
    P = np.array(list(itertools.product(range(q), repeat=3)), dtype=np.int64)
    cone = (np.einsum("ni,ij,nj->n", P, Ga, P) // 2) % q == 0
    ip = (P @ Ga @ v) % q
    k = next(i for i in range(3) if v[i] % q)
    Lq = np.array([legendre(i, q) for i in range(q)], dtype=np.int64)
    w = Lq[ip]
    on = ip == 0
    w[on] = Lq[(P[on, k] * pow(int(v[k]), -1, q)) % q]
    if kind == "cone":
        w = np.ones_like(w)
    elif kind == "linear":
        u = next(np.array(e) for e in itertools.product(range(2), repeat=3)
                 if (np.array(e) @ Ga @ np.array(e) // 2) % q)
        w = Lq[(P @ Ga @ u) % q]
    w = np.where(cone, w, 0)
    if flip is not None:
        w[np.flatnonzero(w)[flip]] *= -1
    return P, w


def fixed_by_S(G, P, w, q):
    """ρ(S) v = v for D_q = ((Z/q)³, Q/q), exactly: conj(Σ_x ζ^Q(x)) · Σ_δ ζ^(−B(γ,δ)) v(δ) = q³ v(γ) in Z[ζ_q] for
    every γ, where elements are polynomials mod ζ^q − 1 and equality in Z[ζ_q] is equality up to a constant vector"""
    Ga = np.array(G, dtype=np.int64)
    Qv = (np.einsum("ni,ij,nj->n", P, Ga, P) // 2) % q
    cg = np.bincount((-Qv) % q, minlength=q).astype(np.int64)
    circ = np.array([[cg[(k - j) % q] for j in range(q)] for k in range(q)], dtype=np.int64)
    supp = np.flatnonzero(w)
    for lo in range(0, len(P), 2000):
        B = (P[lo:lo + 2000] @ Ga @ P[supp].T) % q
        W = np.stack([((B == (-j) % q) * w[supp]).sum(1) for j in range(q)], axis=1)
        diff = W @ circ.T
        diff[:, 0] -= q ** 3 * w[lo:lo + 2000]
        if not (diff == diff[:, :1]).all():
            return False
    return True


def milgram(G, P, q):
    """the Witt invariant exponent k with Σ_x e(Q(x)/q) = √(q³) e(k/8), from the norm and the numerical sum"""
    Ga = np.array(G, dtype=np.int64)
    s = np.exp(2j * np.pi * ((np.einsum("ni,ij,nj->n", P, Ga, P) // 2) % q) / q).sum() / q ** 1.5
    k = round(float(np.angle(s)) * 4 / np.pi) % 8
    assert abs(s - np.exp(2j * np.pi * k / 8)) < 1e-9
    return k


def structure(pari, G, mu, d, q):
    """the Gram matrix of K₀, its determinant, level, and the level l'' of its non-q part"""
    G0 = sublattice(pari, G, mu, d, q)
    assert all(x % q == 0 for r in G0 for x in r) and all(G0[i][i] % (2 * q) == 0 for i in range(3))
    GK = [[x // q for x in r] for r in G0]
    det = int(pari.matdet(gram(pari, GK)))
    fac = {int(p): int(e) for p, e in zip(*pari.factor(det))}
    assert set(fac) <= {2, q, d} and fac[q] == 3
    N = level(pari, GK)
    assert N % q == 0 and N % (q * q) != 0
    return det, fac, N, N // q


def check_form(pari, d, q, G, mu, v):
    """the finite conditions of the theorem on one form; also returns the Witt exponent of D_q"""
    assert int(pari.matdet(gram(pari, G))) % q and math.gcd(q, 2 * d) == 1
    _, fac, N, lq = structure(pari, G, mu, d, q)
    assert (4 * d * d) % lq == 0
    P, w = table(G, v, q)
    assert fixed_by_S(G, P, w, q)
    return fac, N, milgram(G, P, q)


def controls(pari, d, q, G, v):
    """whether the cone indicator, ω with one sign changed, and the character (⟨u, x⟩/q) of a non-isotropic u on the
    cone are fixed by ρ(S)"""
    return tuple(fixed_by_S(G, *table(G, v, q, kind, flip), q)
                 for kind, flip in (("cone", None), ("omega", 0), ("linear", None)))


FORMS_19_Q3 = [
    ([[18, -8, -6], [-8, 88, 28], [-6, 28, 154]], (18, 11, 13), (1, 0, 0)),
    ([[10, -2, -4], [-2, 122, 16], [-4, 16, 184]], (10, 17, 15), (1, 0, 1)),
    ([[8, -4, -4], [-4, 154, -36], [-4, -36, 192]], (8, 15, 15), (0, 0, 1)),
    ([[58, -8, -6], [-8, 64, -28], [-6, -28, 74]], (1, 11, 13), (1, 0, 1)),
    ([[42, -2, -14], [-2, 58, 26], [-14, 26, 106]], (4, 17, 5), (1, 0, 0)),
    ([[42, -16, -14], [-16, 64, -20], [-14, -20, 106]], (4, 3, 5), (1, 0, 0)),
    ([[24, -4, -4], [-4, 26, -12], [-4, -12, 368]], (5, 15, 15), (1, 0, 0)),
    ([[16, -4, -4], [-4, 58, 20], [-4, 20, 248]], (16, 15, 15), (1, 1, 0)),
]

ROWS, CLASSES = {}, {}


def classes(pari, d):
    if d not in CLASSES:
        CLASSES[d] = genus(pari, d)
    return CLASSES[d]


def proof_rows(pari, d, q):
    if (d, q) not in ROWS:
        ROWS[d, q] = proof_rows_(pari, d, q)
    return ROWS[d, q]


def proof_rows_(pari, d, q):
    """(G, μ, v) of the forms in the proof's combinations: FORMS_19_Q3 are those of `solved` in inert_190_proof.py
    (867 s); at d = 163 the first classes of the genus, as the combinations are found in inert_190_proof.py by a
    16 minute run"""
    if d in EXPLICIT and EXPLICIT[d]["q"] == q:
        rows = [r for cls in (1, -1) for r in EXPLICIT[d]["forms"][cls]]
    elif (d, q) == (19, 3):
        return FORMS_19_Q3
    elif d in COMBOS:
        rows = [r for cls in (1, -1) for r in COMBOS[d][cls]]
    elif d == 163:
        return [(G, unit_form(G, d), isotropic(G, q)) for G in classes(pari, d)[:20]]
    else:
        raise ValueError((d, q))
    return [r[:3] for r in rows]


def step_weil(pari, d, q):
    t0 = time.time()
    rows = proof_rows(pari, d, q)
    print(f"weil: d = {d}, q = {q}: {len(rows)} forms of the proof's combinations", flush=True)
    seen = {}
    for G, mu, v in rows:
        fac, N, k = check_form(pari, d, q, G, mu, v)
        seen[(N, k, tuple(sorted(fac.items())))] = seen.get((N, k, tuple(sorted(fac.items()))), 0) + 1
    for (N, k, fac), n in sorted(seen.items()):
        print(f"  {n} forms: level of K₀ = {N} = {q}·{N // q}, {N // q} | {4 * d * d}; det K₀ = "
              f"{' '.join(f'{p}^{e}' for p, e in fac)}; Σ e(Q/q) = √{q ** 3} e({k}/8); v_q fixed by ρ(S) and ρ(T)",
              flush=True)
    G, mu, v = rows[0]
    ctl = controls(pari, d, q, G, v)
    assert not any(ctl)
    print(f"  controls on the first form, v_q = cone indicator, ω with one sign changed, (⟨u, x⟩/{q}) on the cone, "
          f"u not isotropic: fixed by ρ(S): {ctl}", flush=True)
    cl = classes(pari, d)
    levels, bad = {}, 0
    for G in cl:
        mu, v = unit_form(G, d), isotropic(G, q)
        if int(pari.matdet(gram(pari, G))) % q == 0:
            continue
        fac, N, k = check_form(pari, d, q, G, mu, v)
        levels[N] = levels.get(N, 0) + 1
        bad += any(controls(pari, d, q, G, v))
    assert bad == 0
    print(f"  all {sum(levels.values())} classes of the genus of level 4d² and rank 1 mod d, with their own μ and an "
          f"isotropic v: the same conditions hold; levels of K₀: {dict(sorted(levels.items()))}; controls fixed at "
          f"{bad}", flush=True)
    done("weil", t0)


def weighted_counts(X, G, mu, d, q, w, top):
    """Σ_{Q(x) = q m} (μ(x)/d) w(x mod q), m ≤ top, for the weight table w of table()"""
    Ga = np.array(G, dtype=np.int64)
    Q = np.einsum("ni,ij,nj->n", X, Ga, X) // 2
    keep = (Q % q == 0) & (Q <= q * top)
    X, Q = X[keep], Q[keep]
    Ld = np.array([legendre(i, d) for i in range(d)], dtype=np.int64)
    idx = ((X % q) * np.array([q * q, q, 1])).sum(1)
    S = np.zeros(top + 1, dtype=np.int64)
    np.add.at(S, Q // q, Ld[(X @ np.array(mu, dtype=np.int64)) % d] * w[idx])
    return S


def theta_and_series(S, z, c):
    """Σ S(m) e(m z) for z with Re z = x/c: exact reduction of the phase, and θ(z) = Σ e(n² z)"""
    m = np.arange(len(S), dtype=np.int64)
    num = round(z.real * c)
    F = (S * np.exp(2j * np.pi * (((m * num) % c) / c + 1j * z.imag * m))).sum()
    n = np.arange(-int(4 * math.sqrt(c)) - 5, int(4 * math.sqrt(c)) + 6, dtype=np.int64)
    th = np.exp(2j * np.pi * (((n * n * num) % c) / c + 1j * z.imag * n * n)).sum()
    return F, th


def step_numeric(pari, d, q):
    t0 = time.time()
    rows = proof_rows(pari, d, q)
    for k in [k for k in ((1, 2, 3) if d <= 67 else (1,)) if k % q]:
        c = 4 * d * d * k
        delta = next(t for t in (3, 5, 7, 9, 11) if math.gcd(t, c) == 1)
        b = next(b for b in range(1, delta + 1) if (1 + b * c) % delta == 0)
        a = (1 + b * c) // delta
        assert a * delta - b * c == 1 and c % (q * q) != 0
        z = complex(-delta / c, 1 / c)
        gz = (a * z + b) / (c * z + delta)
        top = int(5.2 * c)
        tested = 0
        for G, mu, v in [rows[0]] + rows[:0:-1]:
            tested += numeric_form(pari, d, q, G, mu, v, z, gz, top, c, (a, b, delta))
            if tested == min(2, len(rows)):
                break
        assert tested
    done("numeric", t0)


def numeric_form(pari, d, q, G, mu, v, z, gz, top, c, gamma):
    X = points(pari, G, q * top)
    print(f"numeric: d = {d}, q = {q}, γ = ({gamma[0]} {gamma[1]}; {c} {gamma[2]}), z = {z:.3e}, γz = {gz:.3e}, series "
          f"to m = {top}, {len(X)} lattice points, G = {G}", flush=True)
    res = {}
    if not weighted_counts(X, G, mu, d, q, table(G, v, q)[1], top).any():
        print("  the counts of this class are zero: skipped", flush=True)
        return False
    for name, kind, flip in (("ω", "omega", None), ("(⟨u, x⟩/q) on the cone", "linear", None),
                             ("ω, one sign changed", "omega", 0)):
        P, w = table(G, v, q, kind, flip)
        S = weighted_counts(X, G, mu, d, q, w, top)
        if name == "ω":
            ref = counts(X, G, d, mu, q, v, 300)
            assert (ref == S[:301]).all()
        Fz, tz = theta_and_series(S, z, c)
        Fg, tg = theta_and_series(S, gz, c)
        ratio = (Fg / tg ** 3) / (Fz / tz ** 3)
        res[name] = ratio
        print(f"  {name}: F(γz)/θ(γz)³ ÷ F(z)/θ(z)³ = {ratio:.12f}   (|F(z)| = {abs(Fz):.4g})", flush=True)
    assert abs(res["ω"] - 1) < 1e-8 and all(abs(r - 1) > 1e-3 for k, r in res.items() if k != "ω")
    return True


def val_at(x, p):
    x = Fraction(x)
    if x == 0:
        return 10 ** 9
    n, m, k = x.numerator, x.denominator, 0
    while n % p == 0:
        n //= p
        k += 1
    while m % p == 0:
        m //= p
        k -= 1
    return k


def mod_at(x, m):
    x = Fraction(x)
    return (x.numerator * pow(x.denominator, -1, m)) % m


def mat_mul(A, B):
    return [[sum(Fraction(A[i][k]) * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def mat_t(A):
    return [list(r) for r in zip(*A)]


def k0_basis(pari, mu, d, q):
    """columns: a basis of K₀ in the coordinates of L, the lattice whose Gram matrix `sublattice` returns"""
    k = next(i for i in range(3) if mu[i] % d)
    gens = [[q * d if i == j else 0 for j in range(3)] for i in range(3)]
    for j in range(3):
        if j != k:
            g = [0, 0, 0]
            g[j], g[k] = q, (-mu[j] * pow(mu[k], -1, d) * q) % (q * d)
            gens.append(g)
    B = pari.mathnf(pari.matrix(3, len(gens), [gens[c][r] for r in range(3) for c in range(len(gens))]))
    return [[int(B[i, j]) for j in range(3)] for i in range(3)]


def jordan(GK, p):
    """a basis of K₀ ⊗ Z_(p), p odd, orthogonal for GK: columns C and the diagonal of the Gram matrix"""
    C = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]

    def gram_of(C):
        return mat_mul(mat_t(C), mat_mul(GK, C))

    for s in range(3):
        M = gram_of(C)
        _, i, j = min(((val_at(M[i][j], p), i, j) for i in range(s, 3) for j in range(i, 3)),
                      key=lambda t: (t[0], t[1] != t[2]))
        if i != j:
            for r in range(3):
                C[r][i] += C[r][j]
        for r in range(3):
            C[r][s], C[r][i] = C[r][i], C[r][s]
        M = gram_of(C)
        for t in range(s + 1, 3):
            f = M[s][t] / M[s][s]
            for r in range(3):
                C[r][t] -= f * C[r][s]
    M = gram_of(C)
    assert all(M[i][j] == 0 for i in range(3) for j in range(3) if i != j)
    return C, [M[i][i] for i in range(3)]


class DensePiece:
    """a discriminant form given by its tables B and q, with ρ(T) and ρ(S) as in Borcherds §4"""

    def __init__(self, B, Q):
        self.Q = Q
        n = len(Q)
        self.sigma = np.exp(-2j * np.pi * Q).sum() / math.sqrt(n)
        self.S = self.sigma / math.sqrt(n) * np.exp(-2j * np.pi * B)

    def apply(self, V, letter, dual=False):
        if letter[0] == "T":
            return V * np.exp(2j * np.pi * letter[1] * self.Q * (-1 if dual else 1))[:, None]
        return (self.S.conj() if dual else self.S) @ V


class CyclicPiece:
    """Z/m with B(k, k') = w k k'/m and q(k) = w k²/(2m), m odd; the Fourier transform by FFT"""

    def __init__(self, m, w):
        k = np.arange(m, dtype=np.int64)
        self.m = m
        self.Q = (((k * k) % m) * w * pow(2, -1, m) % m) / m
        self.sigma = np.exp(-2j * np.pi * self.Q).sum() / math.sqrt(m)
        self.perm = (w * k) % m

    def apply(self, V, letter, dual=False):
        if letter[0] == "T":
            return V * np.exp(2j * np.pi * letter[1] * self.Q * (-1 if dual else 1))[:, None]
        F = np.fft.ifft(V, axis=0) * self.m if dual else np.fft.fft(V, axis=0)
        return (self.sigma.conjugate() if dual else self.sigma) / math.sqrt(self.m) * F[self.perm]


def word(A):
    """A ∈ SL₂(Z) as a product of letters ("T", n) = T^n and ("S",), left to right"""
    a, b, c, d = A
    out = []
    while c != 0:
        k = (2 * a + c) // (2 * c)
        out.append(("T", k))
        a, b = a - k * c, b - k * d
        out.append(("S",))
        a, b, c, d = c, d, -a, -b
    if a == -1:
        out += [("S",), ("S",)]
        a, b, d = 1, -b, 1
    assert a == 1 and d == 1
    out.append(("T", b))
    return out


def word_value(w):
    M = [[1, 0], [0, 1]]
    for lt in w:
        L = [[0, -1], [1, 0]] if lt[0] == "S" else [[1, lt[1]], [0, 1]]
        M = [[sum(M[i][k] * L[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    return M


def branch(w, tau):
    """φ_A(τ) for Ã = S̃ or T̃^n multiplied along w, with (A, f)(B, g) = (AB, f(Bτ) g(τ))"""
    pts = [tau]
    for lt in reversed(w):
        pts.append(-1 / pts[-1] if lt[0] == "S" else pts[-1] + lt[1])
    pts = pts[::-1]
    out = 1
    for j, lt in enumerate(w):
        if lt[0] == "S":
            out *= np.sqrt(pts[j + 1])
    return out


def theta_at(num, c, y):
    n = np.arange(-(6 * int(math.sqrt(c)) + 10), 6 * int(math.sqrt(c)) + 11, dtype=np.int64)
    return np.exp(2j * np.pi * (((num * n * n) % c) / c + 1j * y * n * n)).sum()


class Weil:
    """D = D_q ⊕ D_2 ⊕ D_d of K₀ with v = v_q ⊗ e_0 ⊗ v_d, and ρ_D(Ã)ᵀ v for A ∈ SL₂(Z) from a word of A"""

    def __init__(self, pari, d, q, G, mu, v, kind="omega", flip=None):
        self.d, self.q = d, q
        B = k0_basis(pari, mu, d, q)
        GK = mat_mul(mat_t(B), mat_mul([[Fraction(x, q) for x in r] for r in G], B))
        assert all(x.denominator == 1 for r in GK for x in r)
        flat = [int(x) for r in GK for x in r]
        det = int(pari.matdet(pari.matrix(3, 3, flat)))
        self.a2 = val_at(det, 2)
        P, w = table(G, v, q, kind, flip)
        Ga = np.array(G, dtype=np.int64)
        self.Dq = DensePiece(((P @ Ga @ P.T) % q) / q, ((np.einsum("ni,ij,nj->n", P, Ga, P) // 2) % q) / q)
        self.vq = w.astype(complex)
        C, g = jordan(GK, d)
        self.exps = [val_at(x, d) for x in g]
        t = [0, 0, 0]
        kk = next(i for i in range(3) if mu[i] % d)
        t[kk] = pow(q * mu[kk], -1, d)
        self.pieces, self.line = [], []
        for i, e in enumerate(self.exps):
            if e == 0:
                continue
            m = d ** e
            self.pieces.append(CyclicPiece(m, mod_at(Fraction(d) ** e / g[i], m)))
            f = [sum(Fraction(B[r][s]) * C[s][i] for s in range(3)) for r in range(3)]
            pair = sum(t[r] * Fraction(G[r][s]) * f[s] for r in range(3) for s in range(3))
            self.line.append(mod_at(pair, m))
            for j in range(3):
                xj = sum(Fraction(G[j][s]) * f[s] for s in range(3)) / q
                assert mod_at(xj - mu[j] * pair, m) == 0
        s = sum(pc.Q[k] for pc, k in zip(self.pieces, self.line)) % 1
        assert min(s, 1 - s) < 1e-9
        self.D2, self.zero2 = self.two_part(pari, flat, det // 2 ** self.a2)

    def two_part(self, pari, flat, odd):
        H = pari.mathnf(pari.matrix(3, 3, flat))
        Hm = [[int(H[i, j]) for j in range(3)] for i in range(3)]
        Hinv = pari.matrix(3, 3, [x for r in Hm for x in r]) ** -1

        def red(n):
            c = Hinv * pari.matrix(3, 1, [int(x) for x in n])
            fl = [int(pari.floor(c[i, 0])) for i in range(3)]
            return tuple(int(n[i]) - sum(Hm[i][j] * fl[j] for j in range(3)) for i in range(3))

        gens = [tuple(odd if i == j else 0 for j in range(3)) for i in range(3)]
        zero = red((0, 0, 0))
        seen, frontier = {zero}, [zero]
        while frontier:
            frontier = [y for y in {red(tuple(a + b for a, b in zip(x, g))) for x in frontier for g in gens}
                        if y not in seen]
            seen.update(frontier)
        els = sorted(seen)
        assert len(els) == 2 ** self.a2
        Gi = pari.matrix(3, 3, flat) ** -1
        Gi = [[Fraction(int(pari.numerator(Gi[i, j])), int(pari.denominator(Gi[i, j]))) for j in range(3)]
              for i in range(3)]

        def pair(x, y):
            return sum(x[i] * Gi[i][j] * y[j] for i in range(3) for j in range(3))

        return (DensePiece(np.array([[float(pair(x, y) % 1) for y in els] for x in els]),
                           np.array([float((pair(x, x) / 2) % 1) for x in els])), els.index(zero))

    def act(self, A, dual=False, chi=None):
        """ρ(Ã)ᵀ v = λ v ?  returns the three scalars and the residuals"""
        w = word(A)
        assert word_value(w) == [[A[0], A[1]], [A[2], A[3]]]
        d, info = self.d, {}
        V = self.vq[:, None].astype(complex)
        for lt in w:
            V = self.Dq.apply(V, lt, dual)
        cq = (self.vq.conj() @ V[:, 0]) / (self.vq.conj() @ self.vq)
        info["q"] = np.abs(V[:, 0] - cq * self.vq).max()
        V2 = np.zeros((len(self.D2.Q), 1), complex)
        V2[self.zero2, 0] = 1
        for lt in w:
            V2 = self.D2.apply(V2, lt, dual)
        c2 = V2[self.zero2, 0]
        info["2"] = np.abs(V2[:, 0]).sum() - abs(c2)
        ks = np.arange(1, d)
        outs = []
        for pc, gk in zip(self.pieces, self.line):
            m = pc.m
            V = np.zeros((m, len(ks)), complex)
            V[(ks * gk) % m, np.arange(len(ks))] = 1
            for lt in w:
                V = pc.apply(V, lt, dual)
            outs.append((m, gk, V))
        info["monomial"] = max(np.sort(np.abs(V), axis=0)[:-1].max() for _, _, V in outs)
        chi = chi or (lambda k: legendre(int(k), d))
        dinv = pow(A[3], -1, d)
        lam, placed = [], True
        for col, k in enumerate(ks):
            j, tot = (dinv * k) % d, 1
            for m, gk, V in outs:
                pos = int(np.abs(V[:, col]).argmax())
                tot *= V[pos, col]
                placed &= pos == (j * gk) % m
            lam.append(tot * chi(k) / chi(j))
        lam = np.array(lam)
        info["d"] = np.abs(lam - lam[0]).max() + (0 if placed else 1)
        return cq, c2, lam[0], info


def psi_of(W, A, **kw):
    """ψ(A) = λ(A) φ_A(τ)³ / (θ(Aτ)/θ(τ))³ at τ = −δ/c + i/|c|, with ρ(Ã)ᵀ v = λ v; and whether v is an eigenvector"""
    cq, c2, cd, info = W.act(A, **kw)
    a, b, c, dl = A
    sg, cc = (1 if c > 0 else -1), abs(c)
    tau = complex(-dl / c, 1 / cc)
    phi = branch(word(A), tau)
    assert abs(phi ** 2 - (c * tau + dl)) < 1e-9 * abs(c * tau + dl)
    j = theta_at(a * sg, cc, 1 / cc) / theta_at(-dl * sg, cc, 1 / cc)
    ok = max(info.values()) < 1e-8
    return cq * c2 * cd * phi ** 3 / j ** 3, ok, info


def make_A(c, dl):
    a = pow(dl, -1, abs(c))
    return a, (a * dl - 1) // c, c, dl


def step_character(pari, d, q, nforms=2, sweep=True):
    """ρ_D(Ã)ᵀ v = λ(A) v for A ∈ Γ0(4d²), and λ(A) φ³ = (θ(Aτ)/θ(τ))³, i.e. F/θ³ is Γ0(4d²)-invariant"""
    t0 = time.time()
    if q > 11:
        print(f"character: q = {q} skipped, D_q has {q ** 3} elements")
        return
    N = 4 * d * d
    rows = proof_rows(pari, d, q)[:nforms]
    mats = [make_A(c, t) for c, t in ((N, 3), (N, 5), (2 * N, 7), (3 * N, 5), (-N, 7), (N * q, 9), (N, 13))
            if math.gcd(c, t) == 1]
    for G, mu, v in rows:
        W = Weil(pari, d, q, G, mu, v)
        res = [psi_of(W, A) for A in mats]
        worst = max(abs(ps - 1) for ps, _, _ in res)
        assert all(ok for _, ok, _ in res) and worst < 1e-8
        print(f"character: d = {d}, q = {q}, G = {G}: det K₀ = 2^{W.a2} · q³ · d^{sum(W.exps)}, Jordan exponents at d "
              f"{W.exps}; {len(mats)} matrices A ∈ Γ0(4d²) with c in {sorted({A[2] for A in mats})}: v is an "
              f"eigenvector of ρ(Ã)ᵀ in all three parts and |ψ(A) − 1| ≤ {worst:.1e}", flush=True)
    G, mu, v = rows[0]
    W = Weil(pari, d, q, G, mu, v)
    delta = next(t for t in range(3, 60, 2) if legendre(t, d) == -1 and math.gcd(t, N) == 1)
    A = make_A(N, delta)
    ctl = [("v_q = cone indicator", psi_of(Weil(pari, d, q, G, mu, v, "cone"), A)),
           ("v_q with one sign changed", psi_of(Weil(pari, d, q, G, mu, v, "omega", 0), A)),
           ("v_q = linear character on the cone", psi_of(Weil(pari, d, q, G, mu, v, "linear"), A)),
           ("dual representation", psi_of(W, A, dual=True)),
           ("weight (k/d) replaced by 1", psi_of(W, A, chi=lambda k: 1)),
           ("A ∈ Γ0(2d²) ∖ Γ0(4d²), A = (… 2d² 3)", psi_of(W, make_A(2 * d * d, 3)))]
    for name, (ps, ok, info) in ctl:
        assert not (ok and abs(ps - 1) < 1e-8), name
        print(f"  control {name}: eigenvector {ok}, ψ = {ps:.4f}", flush=True)
    print(f"  controls at A = {A}, δ = {delta} a non-residue mod d, unless stated", flush=True)
    if sweep and d <= 67:
        seen = {}
        for G in classes(pari, d):
            if int(pari.matdet(gram(pari, G))) % q == 0:
                continue
            W = Weil(pari, d, q, G, unit_form(G, d), isotropic(G, q))
            res = [psi_of(W, make_A(c, t)) for c, t in ((N, 3), (2 * N, 5), (3 * N, 7)) if math.gcd(c, t) == 1]
            good = all(ok and abs(ps - 1) < 1e-8 for ps, ok, _ in res)
            seen[W.a2, tuple(W.exps), good] = seen.get((W.a2, tuple(W.exps), good), 0) + 1
        assert all(k[2] for k in seen)
        print(f"  all classes of the genus, three matrices each, by (2-exponent of det K₀, Jordan exponents at d): "
              f"{dict(sorted((k[:2], n) for k, n in seen.items()))}: all pass", flush=True)
    done("character", t0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=11, choices=(11, 19, 43, 67, 163))
    ap.add_argument("--q", type=int)
    ap.add_argument("--step", choices=("weil", "numeric", "character"))
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9, 8 * 10 ** 9)
    q = a.q or AUX[a.d]
    if a.step in (None, "weil"):
        step_weil(pari, a.d, q)
    if a.step in (None, "numeric"):
        step_numeric(pari, a.d, q)
    if a.step in (None, "character"):
        step_character(pari, a.d, q)


if __name__ == "__main__":
    main()
