"""Independent test of the Weil action on v for K0, A in Gamma0(4d^2), without Lemma 5.13.

rho_D(A~)^T v = lambda(A) v, computed from a word of A in S~, T~ on D = D_q + D_2 + D_d (Jordan pieces over Z_(d)),
then psi(A) = lambda(A) phi_A(tau)^3 / (theta(A tau)/theta(tau))^3, which must be 1.
"""
import argparse
import itertools
import math
import sys
from fractions import Fraction

import cypari2
import numpy as np

sys.path.insert(0, "/home/sprite/w12/laws")
from inert_190_level import proof_rows, table  # noqa: E402
from inert_190_proof import sublattice  # noqa: E402
from inert_weighted import legendre  # noqa: E402


def e(x):
    return np.exp(2j * np.pi * x)


def val(x, p):
    x = Fraction(x)
    n, m, k = x.numerator, x.denominator, 0
    if n == 0:
        return 10 ** 9
    while n % p == 0:
        n //= p
        k += 1
    while m % p == 0:
        m //= p
        k -= 1
    return k


def modp(x, m):
    x = Fraction(x)
    return (x.numerator * pow(x.denominator, -1, m)) % m


def k0_basis(pari, G, mu, d, q):
    k = next(i for i in range(3) if mu[i] % d)
    gens = [[q * d if i == j else 0 for j in range(3)] for i in range(3)]
    for j in range(3):
        if j != k:
            v = [0, 0, 0]
            v[j], v[k] = q, (-mu[j] * pow(mu[k], -1, d) * q) % (q * d)
            gens.append(v)
    B = pari.mathnf(pari.matrix(3, len(gens), [gens[c][r] for r in range(3) for c in range(len(gens))]))
    return [[int(B[i, j]) for j in range(3)] for i in range(3)]


def matmul(A, B):
    return [[sum(Fraction(A[i][k]) * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def jordan(GK, p):
    """columns c_i (rational, denominators prime to p) with c_i^T GK c_j = 0 (i != j), and the diagonal"""
    C = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]

    def gram_of(C):
        return matmul(transpose(C), matmul(GK, C))

    for s in range(3):
        M = gram_of(C)
        best = min(((val(M[i][j], p), i, j) for i in range(s, 3) for j in range(i, 3)), key=lambda t: (t[0], t[1] != t[2]))
        _, i, j = best
        if i != j and val(M[i][i], p) > val(M[i][j], p) and val(M[j][j], p) > val(M[i][j], p):
            for r in range(3):
                C[r][i] += C[r][j]
        elif i != j:
            i = i if val(M[i][i], p) <= val(M[j][j], p) else j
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


class Piece:
    """cyclic Z/m with q(k) = a k^2 / (2m) mod 1 (a unit mod m, m odd) or an explicit table"""

    def __init__(self, B, Q, sigma=None):
        self.B, self.Q = B, Q
        n = len(Q)
        self.n = n
        self.T = e(Q)
        G = np.exp(-2j * np.pi * Q).sum() / math.sqrt(n)
        self.sigma = G
        self.Smat = G / math.sqrt(n) * e(-B)

    def apply(self, V, letter, dual=False):
        if letter[0] == "T":
            ph = np.exp(2j * np.pi * letter[1] * self.Q * (-1 if dual else 1))
            return V * ph[:, None]
        S = self.Smat.conj() if dual else self.Smat
        return S @ V


def cyclic_piece(m, w):
    k = np.arange(m, dtype=np.int64)
    B = ((np.outer(k, k) % m) * w % m) / m
    Q = (((k * k) % m) * w * pow(2, -1, m) % m) / m
    return Piece(B, Q)


def word(A):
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


def word_matrix(w):
    M = [[1, 0], [0, 1]]
    for l in w:
        L = [[0, -1], [1, 0]] if l[0] == "S" else [[1, l[1]], [0, 1]]
        M = [[sum(M[i][k] * L[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    return M


def phi_of(w, tau):
    """product of principal square roots along the word, in the group law (A,f)(B,g) = (AB, f(B tau) g(tau))"""
    val_ = 1
    pts = [tau]
    for l in reversed(w):
        pts.append(-1 / pts[-1] if l[0] == "S" else pts[-1] + l[1])
    pts = pts[::-1]
    for j, l in enumerate(w):
        t = pts[j + 1]
        if l[0] == "S":
            val_ *= np.sqrt(t)
    return val_


def theta(x_num, c, y, nmax):
    n = np.arange(-nmax, nmax + 1, dtype=np.int64)
    return np.exp(2j * np.pi * (((x_num * n * n) % c) / c + 1j * y * n * n)).sum()


class Setup:
    def __init__(self, pari, d, q, G, mu, v, kind="omega", flip=None):
        self.d, self.q = d, q
        B = k0_basis(pari, G, mu, d, q)
        Gq = [[Fraction(x, q) for x in r] for r in G]
        GK = matmul(transpose(B), matmul(Gq, B))
        assert all(x.denominator == 1 for r in GK for x in r)
        det = round(float(pari.matdet(pari.matrix(3, 3, [int(x) for r in GK for x in r]))))
        self.det = det
        r = det
        a2 = 0
        while r % 2 == 0:
            r //= 2
            a2 += 1
        self.a2 = a2
        self.facts = (a2, det // (2 ** a2))
        P, w = table(G, v, q, kind, flip)
        Ga = np.array(G, dtype=np.int64)
        Bq = ((P @ Ga @ P.T) % q) / q
        Qq = (((np.einsum("ni,ij,nj->n", P, Ga, P) // 2) % q) / q)
        self.Dq = Piece(Bq, Qq)
        self.vq = w.astype(complex)
        # Jordan pieces at d
        C, g = jordan(GK, d)
        es = [val(x, d) for x in g]
        self.es = es
        self.pieces = []
        self.comp = []
        t = [0, 0, 0]
        kk = next(i for i in range(3) if mu[i] % d)
        t[kk] = pow(mu[kk], -1, d)
        t = np.array(t)
        for i, ei in enumerate(es):
            if ei == 0:
                continue
            m = d ** ei
            u = Fraction(g[i]) / Fraction(d) ** ei
            w_ = modp(1 / u, m)
            self.pieces.append(cyclic_piece(m, w_))
            fi = matmul(B, [[C[r][i]] for r in range(3)])
            fi = [fi[r][0] for r in range(3)]
            y0 = q * t
            pair = sum(Fraction(int(y0[r])) * sum(Fraction(G[r][s]) * fi[s] for s in range(3)) for r in range(3)) / q
            self.comp.append(modp(pair, m))
        # check Q(g) = 0 and order d
        qs = sum(pc.Q[k] for pc, k in zip(self.pieces, self.comp)) % 1
        assert min(qs, 1 - qs) < 1e-9, qs
        # 2-part by enumeration
        self.D2 = self.two_part(pari, GK, det, a2)

    def two_part(self, pari, GK, det, a2):
        odd = det // (2 ** a2)
        M = pari.matrix(3, 3, [int(x) for r in GK for x in r])
        H = pari.mathnf(M)
        Hm = [[int(H[i, j]) for j in range(3)] for i in range(3)]
        Hinv = pari.matrix(3, 3, [int(x) for r in Hm for x in r]) ** -1

        def red(n):
            c = Hinv * pari.matrix(3, 1, [int(x) for x in n])
            fl = [int(pari.floor(c[i, 0])) for i in range(3)]
            return tuple(int(n[i]) - sum(Hm[i][j] * fl[j] for j in range(3)) for i in range(3))

        gens = [tuple(odd if i == j else 0 for j in range(3)) for i in range(3)]
        seen = {red((0, 0, 0))}
        frontier = list(seen)
        while frontier:
            nxt = []
            for x in frontier:
                for g in gens:
                    y = red(tuple(a + b for a, b in zip(x, g)))
                    if y not in seen:
                        seen.add(y)
                        nxt.append(y)
            frontier = nxt
        els = sorted(seen)
        assert len(els) == 2 ** a2, (len(els), a2)
        Gi = pari.matrix(3, 3, [int(x) for r in GK for x in r]) ** -1
        Gi = [[Fraction(int(pari.numerator(Gi[i, j])), int(pari.denominator(Gi[i, j]))) for j in range(3)]
              for i in range(3)]

        def pair(x, y):
            return sum(x[i] * Gi[i][j] * y[j] for i in range(3) for j in range(3))

        n = len(els)
        Bm = np.array([[float(pair(x, y) % 1) for y in els] for x in els])
        Qm = np.array([float((pair(x, x) / 2) % 1) for x in els])
        pc = Piece(Bm, Qm)
        self.zero2 = els.index(red((0, 0, 0)))
        return pc

    def run(self, A, dual=False, vd=None):
        """lambda_q, lambda_2, lambda_d (None if not an eigenvector), residual info"""
        w = word(A)
        assert word_matrix(w) == [[A[0], A[1]], [A[2], A[3]]]
        d = self.d
        info = {}
        V = self.vq[:, None].astype(complex)
        for l in w:
            V = self.Dq.apply(V, l, dual)
        V = V[:, 0]
        cq = (self.vq.conj() @ V) / (self.vq.conj() @ self.vq)
        info["q_resid"] = np.abs(V - cq * self.vq).max()
        V2 = np.zeros((len(self.D2.Q), 1), complex)
        V2[self.zero2, 0] = 1
        for l in w:
            V2 = self.D2.apply(V2, l, dual)
        c2 = V2[self.zero2, 0]
        info["two_resid"] = np.abs(V2[:, 0] - c2 * np.eye(len(V2))[self.zero2]).max()
        ks = np.arange(1, d)
        res = []
        for pc, gk in zip(self.pieces, self.comp):
            m = len(pc.Q)
            V = np.zeros((m, len(ks)), complex)
            for col, k in enumerate(ks):
                V[(k * gk) % m, col] = 1
            for l in w:
                V = pc.apply(V, l, dual)
            res.append((m, gk, V))
        mono = max(np.abs(np.sort(np.abs(V), axis=0)[:-1]).max() for _, _, V in res)
        info["mono_resid"] = mono
        delta = A[3]
        dinv = pow(delta, -1, d)
        lam = []
        for col, k in enumerate(ks):
            tot = 1
            ok = True
            j = (dinv * k) % d
            for m, gk, V in res:
                pos = int(np.abs(V[:, col]).argmax())
                tot *= V[pos, col]
                ok &= pos == (j * gk) % m
            lam.append((tot * legendre(k, d) / legendre(j, d), ok))
        arr = np.array([x for x, _ in lam])
        info["pos_ok"] = all(o for _, o in lam)
        info["d_spread"] = np.abs(arr - arr[0]).max()
        return cq, c2, arr[0], info


def psi(S, A, **kw):
    cq, c2, cd, info = S.run(A, **kw)
    lam = cq * c2 * cd
    a, b, c, dl = A
    sg, cc = (1 if c > 0 else -1), abs(c)
    tau = complex(-dl / c, 1 / cc)
    w = word(A)
    phi = phi_of(w, tau)
    atau = (a * tau + b) / (c * tau + dl)
    assert abs(phi ** 2 - (c * tau + dl)) < 1e-9 * abs(c * tau + dl)
    nmax = int(6 * math.sqrt(cc)) + 10
    th_t = theta(-dl * sg, cc, 1 / cc, nmax)
    th_a = theta(a * sg, cc, 1 / cc, nmax)
    jt = th_a / th_t
    return lam * phi ** 3 / jt ** 3, lam, info, (cq, c2, cd), np.sqrt(c * tau + dl), phi


def make_A(c, dl):
    a = pow(dl, -1, abs(c))
    b = (a * dl - 1) // c
    return (a, b, c, dl)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=11)
    ap.add_argument("--forms", type=int, default=1)
    a = ap.parse_args()
    d = a.d
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    q = {11: 7, 19: 3, 43: 7, 67: 7, 163: 7}[d]
    rows = proof_rows(pari, d, q)[: a.forms]
    for G, mu, v in rows:
        print("form", G, mu, v, flush=True)
        S = Setup(pari, d, q, G, mu, v)
        print(" det K0 = 2^%d * %d, Jordan exponents at d: %s, comp %s" % (S.a2, S.facts[1], S.es, S.comp), flush=True)
        for c, dl in [(4 * d * d, 3), (4 * d * d, 5), (4 * d * d * 2, 7), (4 * d * d * 3, 5), (-4 * d * d, 7), (4 * d * d * q, 9)]:
            if math.gcd(c, dl) != 1:
                continue
            A = make_A(c, dl)
            ps, lam, info, parts, sp, phi = psi(S, A)
            print(f" A={A}: psi={ps:.10f} lam={lam:.6f} parts q={parts[0]:.4f} 2={parts[1]:.4f} d={parts[2]:.4f} "
                  f"phi/sqrt={phi / sp:.0f} resid={ {k: (round(float(x), 9) if not isinstance(x, bool) else x) for k, x in info.items()} }",
                  flush=True)


if __name__ == "__main__":
    main()
