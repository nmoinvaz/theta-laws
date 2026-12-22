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
        k = a // c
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
        worst = max(abs(psi_of(W, A)[0] - 1) for A in mats)
        assert all(psi_of(W, A)[1] for A in mats) and worst < 1e-8
        print(f"character: d = {d}, q = {q}, G = {G}: det K₀ = 2^{W.a2} · q³ · d^{sum(W.exps)}, Jordan exponents at d "
              f"{W.exps}; {len(mats)} matrices A ∈ Γ0(4d²) with c = {sorted({A[2] for A in mats})}: v is an eigenvector "
              f"of ρ(Ã)ᵀ in all three parts and |ψ(A) − 1| ≤ {worst:.1e}", flush=True)
    G, mu, v = rows[0]
    W = Weil(pari, d, q, G, mu, v)
    delta = next(t for t in range(3, 60, 2) if legendre(t, d) == -1 and math.gcd(t, N) == 1)
    A = make_A(N, delta)
    ctl = [("v_q = cone indicator", psi_of(Weil(pari, d, q, G, mu, v, "cone"), A)),
           ("v_q with one sign changed", psi_of(Weil(pari, d, q, G, mu, v, "omega", 0), A)),
           ("v_q = linear character on the cone", psi_of(Weil(pari, d, q, G, mu, v, "linear"), A)),
           ("dual representation", psi_of(W, A, dual=True)),
           ("weight (k/d) replaced by 1", psi_of(W, A, chi=lambda k: 1)),
           ("A ∈ Γ0(2d²) ∖ Γ0(4d²)", psi_of(W, make_A(2 * d * d, 3)))]
    for name, (ps, ok, info) in ctl:
        assert not (ok and abs(ps - 1) < 1e-8), name
        print(f"  control {name}, A = {A}: eigenvector {ok}, ψ = {ps:.4f}", flush=True)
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


