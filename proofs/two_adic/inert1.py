"""Lemma 14: at d = 43, 163 and u = 1, the 2-Selmer group of the twist where exactly one 𝔭_i splits in L.

Notation as in laws/heegner35.py, with u = 1 and D = w π_𝔫. Let 𝔭 = 𝔭_i split in L as 𝔓₁𝔓₂𝔓₃, 𝔓_m = σ^(m−1)𝔓₁, with
ϖ a generator of 𝔓₁ with N(ϖ) = λ_i and ϖ_m = σ^(m−1)ϖ. The other 𝔭_j are inert in L and drop out, as in Lemma 7:
the norm condition kills λ_j, and the condition at 𝔭_j follows from the norm. So Sel₂ lies in the span of the
{2, √−d}-units of L and ϖ₁, ϖ₂, ϖ₃, and it is cut out by the norm, the images at 2 and √−d, which depend on the
classes of D there, and the image at 𝔭 of the three points D ρ with ρ = θ, σθ, σ²θ.

At 𝔓_m every symbol is a Hilbert symbol at the one prime 𝔔 of L over 2, by reciprocity, except three:
  - (ϖ_l/𝔓_m) is the spin s = (σϖ/𝔓) at l = m + 1 and s + (ϖ, σ²ϖ)_𝔔 at l = m + 2;
  - D/ϖ_m = w Π' ∏_(l≠m) ϖ_l, with Π' = ∏_(j≠i) λ_j ∈ K, so X = (Π'/𝔭) enters;
  - the generators of the primes over √−d bring (ϖ_m/𝔇_k), the class b of ϖ at the 𝔇_k, with Σ b = (λ_i/√−d) = 0.
θ − σθ and θ − σ²θ have odd valuation at each 𝔇_k and even elsewhere off 𝔔, so their symbols are 𝔔-symbols too. So
dim Sel₂ = Ψ(c, b, s, X, w, τ), with c the class of ϖ at 𝔔 and τ ∈ {1, 1 + 4ω} that of w π_𝔫 at 2 (Lemma 7).

The script checks Ψ against the descent of heegner35.py at actual 𝔫, then runs all 32,768 cases: 128 unit classes c,
4 b, 2 s, 2 X, 4 w and 2 τ. With υ the unit of (64), g has no root mod p exactly where some (σ^j υ, ϖ)_𝔔 = −1, as
the roots of g are the ±√υ₁ ± √υ₂ ± √υ₃ of sign product 1, on which a Frobenius in Gal(M/L) moves all four or none.

usage: uv run -q --with numpy --with cypari2 python proofs/two_adic/inert1.py
"""

import itertools
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))

import twist                                                            # noqa: E402
from heegner23 import conj                                              # noqa: E402
from heegner35 import Descent, ann, apply, kmul, pari                   # noqa: E402
from twist import leg, rank2                                            # noqa: E402

pari.allocatemem(1500 * 10**6)
QUARTIC = {43: "x^4 - 2*x - 1", 163: "x^4 - 2*x^2 - 2*x - 2"}


W_VAL = {"1": (1, 0), "-1": (-1, 0), "√−d": (-1, 2), "-√−d": (1, -2)}              # √−d = 2ω − 1


def enc(bits):
    return sum(b << i for i, b in enumerate(bits))


class Psi:
    def __init__(self, d):
        self.S = S = Descent(d)
        L = S.L
        self.d = d
        sig, sig2 = S.gal
        if pari.nfgaloisapply(L, sig, pari.nfgaloisapply(L, sig, S.th)) != pari.nfgaloisapply(L, sig2, S.th):
            sig, sig2 = sig2, sig
        self.sig = sig
        assert pari.nfgaloisapply(L, sig, pari.nfgaloisapply(L, sig, S.th)) == pari.nfgaloisapply(L, sig2, S.th)
        assert sorted(map(str, S.roots)) == sorted(map(str, [S.th, self.ap(S.th, 1), self.ap(S.th, 2)]))
        self.perm = [next(k for k, Q in enumerate(S.Pd) if int(pari.idealval(L, self.ap(S.Pd[j][1], 1), Q)) > 0)
                     for j in range(3)]                                 # σ 𝔇_j = 𝔇_perm[j]
        assert sorted(self.perm) == [0, 1, 2] and all(self.perm[j] != j for j in range(3))
        assert 1 + len(S.loc2[3]) == 8
        reps = self.basis()
        rv = [enc(S.cls(a, S.loc2)) for a in reps]
        Gm = [[int(pari.nfhilbert(L, a, b, S.P2) == -1) for b in reps] for a in reps]
        sv = [enc(S.cls(self.ap(a, 1), S.loc2)) for a in reps]
        self.coord = {}
        for x in range(256):
            v = 0
            for i in range(8):
                v ^= rv[i] if (x >> i) & 1 else 0
            self.coord[v] = x
        assert len(self.coord) == 256
        self.H = [[0] * 256 for _ in range(256)]
        for a in range(256):
            xa = self.coord[a]
            row = 0
            for i in range(8):
                if (xa >> i) & 1:
                    row ^= enc(Gm[i])
            for b in range(256):
                self.H[a][b] = bin(row & self.coord[b]).count("1") & 1
        assert all(self.H[x][y] == int(pari.nfhilbert(L, a, b, S.P2) == -1)
                   for x, a in zip(rv, reps) for y, b in zip(rv, reps))
        self.Sg = {}
        for a in range(256):
            v = 0
            for i in range(8):
                v ^= sv[i] if (self.coord[a] >> i) & 1 else 0
            self.Sg[a] = v
        assert all(self.Sg[self.Sg[self.Sg[a]]] == a for a in range(256))
        self.base = list(S.base)
        self.c_base = [enc(S.cls(a, S.loc2)) for a in self.base]
        self.d_base = [sum((S.cls(a, loc) for loc in S.locd), []) for a in self.base]
        self.v_base = [[int(pari.nfeltval(L, a, loc[0])) for loc in S.locd] for a in self.base]
        self.norm_base = [S.norm_bits(a, []) + [0] for a in self.base]
        th = S.th
        beta = {1: self.ap(th, 1) - th, 2: self.ap(th, 2) - th}
        beta[0] = pari.nfeltmul(L, beta[1], beta[2])
        for e, x in beta.items():
            f = pari.idealfactor(L, x)
            assert all(int(P[0]) in (2, d) for P in f[0])
            assert all(int(pari.nfeltval(L, x, loc[0])) == (2 if e == 0 else 1) for loc in S.locd)
        self.c_beta = {e: enc(S.cls(x, S.loc2)) for e, x in beta.items()}
        self.c_w = {w: enc(S.cls(S.up(x), S.loc2)) for w, x in W_VAL.items()}
        self.ups = self.unit()

    def ap(self, a, k):
        for _ in range(k):
            a = pari.nfgaloisapply(self.S.L, self.sig, a)
        return a

    def basis(self):
        """eight elements of L whose classes at 𝔔 are independent"""
        S = self.S
        out, vecs = [], []
        rng = random.Random(8)
        cands = list(S.base) + [pari.nfalgtobasis(S.L, pari(" + ".join(f"({rng.randint(-3, 3)})*t^{e}" for e in
                                                                      range(6)))) for _ in range(400)]
        for a in cands:
            if a == pari.nfalgtobasis(S.L, 0):
                continue
            v = S.cls(a, S.loc2)
            if rank2(vecs + [v]) > len(vecs):
                vecs.append(v)
                out.append(a)
        assert len(out) == 8
        return out

    def unit(self):
        """the classes at 𝔔 of the conjugates of υ, the unit of norm 1 of the cubic field, after checking that the
        ±√υ₁ ± √υ₂ ± √υ₃ of sign product 1 are the roots of g"""
        S = self.S
        F = pari.bnfinit(pari(f"x^3 + {S.b[0]}*x^2 + {S.b[1]}*x + {S.b[2]}"), 1)
        assert len(F.bnf_get_fu()) == 1
        u = pari.lift(F.bnf_get_fu()[0])
        if int(pari.norm(pari.Mod(u, F.nf_get_pol()))) == -1:
            u = -u
        th = pari.nfbasistoalg(S.L, S.th)
        ups = pari.nfalgtobasis(S.L, pari.lift(pari.subst(u, "x", th)))
        conj_ = [ups, self.ap(ups, 1), self.ap(ups, 2)]
        assert pari.nfeltmul(S.L, pari.nfeltmul(S.L, conj_[0], conj_[1]), conj_[2]) == pari.nfalgtobasis(S.L, 1)
        pari.set_real_precision(60)
        r = pari.polroots(pari.minpoly(pari.Mod(u, F.nf_get_pol())))
        sq = [pari.sqrt(x) for x in r]
        if abs(complex(sq[0] * sq[1] * sq[2]) - 1) > 1e-20:
            sq[2] = -sq[2]
        assert abs(complex(sq[0] * sq[1] * sq[2]) - 1) < 1e-20
        coef = [1, 0, 0, 0, 0]
        for e in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)):
            z = complex(e[0] * sq[0] + e[1] * sq[1] + e[2] * sq[2])
            coef = [a - z * b for a, b in zip(coef, [0] + coef[:-1])]
        coef = [round(c.real) for c in coef]
        poly = pari(" + ".join(f"({c})*x^{4 - i}" for i, c in enumerate(coef)))
        assert pari.polredabs(poly) == pari.polredabs(pari(QUARTIC[self.d]))
        return [enc(S.cls(a, S.loc2)) for a in conj_]

    def no_root(self, c):
        """g has no root mod p exactly where some conjugate of υ is not a square at 𝔓"""
        return any(self.H[u][c] for u in self.ups)

    def inv_perm(self, k, m):
        """j with σ^m 𝔇_j = 𝔇_k: the class of σ^m ϖ at 𝔇_k is that of ϖ at 𝔇_j"""
        j = k
        for _ in range(m):
            j = self.perm.index(j)
        return j

    def dim(self, c, b, s, X, w, tau):
        """dim Sel₂ from the data"""
        S = self.S
        H = self.H
        cm = [c, self.Sg[c], self.Sg[self.Sg[c]]]                             # ϖ_m at 𝔔
        bm = [[b[self.inv_perm(k, m)] for k in range(3)] for m in range(3)]   # ϖ_m at 𝔇_k
        s2 = s ^ H[cm[0]][cm[2]]
        v = int(w not in ("1", "-1"))
        y = (1, 0) if tau == 0 else (1, 4)
        cl2 = S.clsK(y, "2")
        cld = v | (int(w in ("-1", "-√−d")) << 1)
        rows = [list(r) for r in zip(*(self.norm_base + [[0, 0, 0, 1]] * 3))]
        apply(rows, S.A2[cl2], [[(x >> i) & 1 for i in range(8)] for x in self.c_base + cm])
        dvecs = self.d_base + [sum(([0, bm[m][k]] for k in range(3)), []) for m in range(3)]
        apply(rows, S.Ad[cld], dvecs)

        def sym(ca, vals, m):
            """the symbol at 𝔓_m of an element of class ca at 𝔔 and valuations vals at the 𝔇_k"""
            return H[ca][cm[m]] ^ (sum(x * bm[m][k] for k, x in enumerate(vals)) & 1)
        Dsym = [sym(self.c_w[w], [v] * 3, m) ^ X ^ s ^ s2 for m in range(3)]
        tor = []
        for a in range(3):
            vec = []
            for m in range(3):
                if a == m:
                    vec += [0, sym(self.c_beta[0], [2] * 3, m)]
                else:
                    vec += [1, Dsym[m] ^ sym(self.c_beta[(m - a) % 3], [1] * 3, m)]
            tor.append(vec)
        W = {tuple([0] * 6)}
        for t in tor:
            W |= {tuple(x ^ y for x, y in zip(t, w_)) for w_ in W}
        assert len(W) == 4
        gvecs = [sum(([0, sym(cb, vb, m)] for m in range(3)), []) for cb, vb in zip(self.c_base, self.v_base)]
        for li in range(3):
            vec = []
            for m in range(3):
                vec += [1, 0] if li == m else [0, s if (li - m) % 3 == 1 else s2]
            gvecs.append(vec)
        apply(rows, ann(W, 6), gvecs)
        return len(self.base) + 3 - rank2(rows)

    def data(self, ps, rs, gens):
        """(c, b, s, X, w, τ) at an actual 𝔫 with one 𝔭_i split in L"""
        S = self.S
        L = S.L
        i = next(j for j, (p, r) in enumerate(zip(ps, rs)) if S.prime(p, r)[1] is not None)
        P1 = S.prime(ps[i], rs[i])[0]
        om = pari.bnfisprincipal(L, P1, 1)[1]
        lam = S.up(gens[i])

        def norm(x):
            return pari.nfeltmul(L, pari.nfeltmul(L, x, self.ap(x, 1)), self.ap(x, 2))
        if norm(om) != lam:
            om = -om
        assert norm(om) == lam
        c = enc(S.cls(om, S.loc2))
        b = [S.cls(om, loc)[1] for loc in S.locd]
        assert c & 1 == 0 and sum(b) % 2 == 0
        assert int(pari.idealval(L, self.ap(om, 1), P1)) == 0
        s = S.cls(self.ap(om, 1), S.place(P1, 1))[1]
        X = sum(int(leg(A + B * rs[i], ps[i]) == -1) for j, (A, B) in enumerate(gens) if j != i) & 1
        k3odd = sum(p % 4 == 3 for p in ps) % 2 == 1
        pi = S.twist(gens, k3odd, plain=True)
        y = S.twist(gens, k3odd)
        w = next(n for n, x in W_VAL.items() if (n in ("√−d", "-√−d")) == k3odd and kmul(S.c, x, pi) == y)
        tau = {S.clsK((1, 0), "2"): 0, S.clsK((1, 4), "2"): 1}[S.clsK(y, "2")]
        return c, b, s, X, w, tau, k3odd


def check(Ph, rng):
    """Ψ against the descent of heegner35.py at actual 𝔫 with one 𝔭_i split in L"""
    S = Ph.S
    P = {p: v for p, v in twist.Field(Ph.d).primes(20000).items() if p > 3}
    split = [p for p in P if S.prime(p, P[p][0])[1] is not None]
    inert = [p for p in P if S.prime(p, P[p][0])[1] is None]
    n = 0
    for k in (1, 2, 3):
        for _ in range({1: 40, 2: 60, 3: 40}[k]):
            ps = [rng.choice(split)] + rng.sample(inert, k - 1)
            prs = []
            for p in ps:
                r, A, B = P[p]
                if rng.random() < 0.5:
                    r, A, B = conj(p, r, A, B)
                prs.append((p, r, (A, B)))
            ps, rs, gens = [x[0] for x in prs], [x[1] for x in prs], [x[2] for x in prs]
            c, b, s, X, w, tau, k3odd = Ph.data(ps, rs, gens)
            want = S.selmer(ps, rs, gens, (1, 0), k3odd)
            assert Ph.dim(c, b, s, X, w, tau) == want, (Ph.d, ps, want)
            g = pari(QUARTIC[Ph.d])
            nroots = len(pari.polrootsmod(g, ps[0]))
            assert nroots in (0, 4) and (nroots == 0) == Ph.no_root(c), (ps[0], nroots)
            n += 1
    return n


def run(Ph):
    out = {}
    for c in range(0, 256, 2):                                          # the 128 unit classes at 𝔔
        nr = Ph.no_root(c)
        for b in ((0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
            for s, X, w, tau in itertools.product((0, 1), (0, 1), ("1", "-1", "√−d", "-√−d"), (0, 1)):
                dim = Ph.dim(c, list(b), s, X, w, tau)
                assert dim % 2 == 0
                v = int(w not in ("1", "-1"))
                want = nr and (v == 1 or w == "1")
                assert (dim == 0) == want, (Ph.d, c, b, s, X, w, tau, dim)
                key = (v, w, nr)
                out.setdefault(key, set()).add(dim // 2)
    return out


def main():
    rng = random.Random(14)
    for d in (43, 163):
        Ph = Psi(d)
        n = check(Ph, rng)
        print(f"d = {d}: Ψ = dim Sel₂ of heegner35.py at all {n} 𝔫 with one 𝔭_i split in L, k = 1 to 3; g has no root "
              f"exactly where some (σ^j υ, ϖ)_𝔔 = −1 there; the four roots of g are ±√υ₁ ± √υ₂ ± √υ₃")
        out = run(Ph)
        for (v, w, nr), rhos in sorted(out.items()):
            print(f"  k₃ {'odd' if v else 'even'}, w = {w}, g {'no root' if nr else 'four roots'}: ρ ∈ {sorted(rhos)}")
        print(f"# d = {d}: at all 32,768 cases, ρ = 0 exactly where g has no root and, at k₃ even, w = 1")


if __name__ == "__main__":
    main()
