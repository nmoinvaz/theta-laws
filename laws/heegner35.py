"""Law 125: the floor of the twists by S-units at the inert fields d = 11, 19, 43, 67, 163, for every unit and parity,
by the 2-Selmer group.

Notation as in heegner23.py: K = Q(√−d), 𝔫 = 𝔭₁⋯𝔭_k, π_𝔫 = λ₁⋯λ_k, n the number of 𝔭_i at which g has three roots,
and V_u(𝔫) for u = ±2^a √−d^b. Let E: y² = g(x) = x³ + b₂x² + 8b₄x + 16b₆ be the curve of heegner.py at d, L = K(E[2])
the cubic field of g over K, and w = ±1 where k₃ is even and w = ±√−d where k₃ is odd, with the sign making
w π_𝔫³ ≡ 1 mod 4. Let D = u w π_𝔫. Then φ_u is the character of the twist E_D: y² = D³ g(x/D) over K, as the script
checks by the traces at the split q < 1500. E_D(K)[2] = 0; let ρ = dim Sel₂(E_D/K)/2. Then

    (125)  v₂(V_u(𝔫)) ≥ 1 + a + [k₃ ≡ b] + n + ρ,  and  v₂(V_u(𝔫)) = 1 + a + [k₃ ≡ b] + n  ⟺  ρ = 0

with k₃ taken mod 2, at all five fields, all eight units and both parities.

Sel₂ is the group of α ∈ L*/L*², unramified outside 2, √−d and 𝔫, with N_(L/K)(α) a square, that lie in the local
images at 2, √−d and 𝔭_i. L has class number 1, so α runs over the S-units of L mod squares. At a 𝔭_i where g has
one root the condition follows from the norm. Where g has three roots the image is that of E_D[2]. At 2 and √−d it is
found by a search for points for each class of D in K_v*/K_v*², and checked to be a group of order 4. Local classes
come from the valuation and the discrete log in (O_L/𝔓^N)*, N = 7 over 2 and 1 elsewhere.

Controls: w = 1 in D; no condition at 2; and n dropped from the floor.

usage: uv run --with numpy --with cypari2 python laws/heegner35.py [--max 20000] [--max2 20000] [--max3 100000]
       [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter

import cypari2

import twist
from heegner import CURVES
from heegner23 import UNITS, conj
from twist import leg, rank2, v2

FIELDS = (11, 19, 43, 67, 163)
pari = cypari2.Pari()


def kmul(c, x, y):
    return x[0] * y[0] - c * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1]


def ann(W, n):
    """a basis of the functionals on F₂ⁿ that vanish on the vectors of W"""
    vecs = [sum(b << i for i, b in enumerate(w)) for w in W]
    basis, span = [], {0}
    for f in range(1, 1 << n):
        if f not in span and not any(bin(f & x).count("1") % 2 for x in vecs):
            basis.append(f)
            span |= {s ^ f for s in span}
    return basis


def isgroup(W):
    return all(tuple(a ^ b for a, b in zip(x, y)) in W for x in W for y in W)


def apply(rows, fs, vecs):
    for f in fs:
        rows.append([sum(((f >> i) & 1) * b for i, b in enumerate(v)) % 2 for v in vecs])


class Descent:
    def __init__(self, d, tables=None):
        self.d = d
        self.c = (d + 1) // 4
        a1, a2, a3, a4, a6 = CURVES[d][0]
        self.b = (a1 * a1 + 4 * a2, 8 * (2 * a4 + a1 * a3), 16 * (a3 * a3 + 4 * a6))
        g = pari(f"x^3 + {self.b[0]}*x^2 + {self.b[1]}*x + {self.b[2]}")
        self.K = pari.nfinit(pari(f"y^2 - y + {self.c}"))
        rnf = pari.rnfinit(self.K, g)
        self.L = pari.bnfinit(pari.subst(pari(f"{rnf}.polabs"), "x", "t"), 1)
        assert int(self.L.bnf_get_no()) == 1
        self.th = pari.nfalgtobasis(self.L, pari.subst(pari.lift(pari.rnfeltreltoabs(rnf, pari("x"))), "x", "t"))
        self.om = pari.nfalgtobasis(self.L, pari.subst(pari.lift(pari.rnfeltreltoabs(rnf, pari("y"))), "x", "t"))
        zero = pari.nfalgtobasis(self.L, 0)
        assert pari.nfeltmul(self.L, self.om, self.om) - self.om + pari.nfalgtobasis(self.L, self.c) == zero
        roots = [pari.nfalgtobasis(self.L, r) for r in pari.nfroots(self.L, g)]
        self.roots = sorted(roots, key=lambda r: 0 if r == self.th else 1)
        assert len(roots) == 3 and self.roots[0] == self.th
        units = [self.L.bnf_get_tu()[1]] + list(self.L.bnf_get_fu())
        self.units = [pari.nfalgtobasis(self.L, pari.lift(t)) for t in units]
        self.pK2 = pari.idealprimedec(self.K, 2)[0]
        self.pKd = pari.idealprimedec(self.K, d)[0]
        self.bidK2 = pari.idealstar(self.K, pari.idealpow(self.K, self.pK2, 3), 1)
        self.modKd = pari.nfmodprinit(self.K, self.pKd)
        self.sqd = (-1, 2)                                                      # √−d = 2ω − 1
        P2 = pari.idealprimedec(self.L, 2)
        assert len(P2) == 1 and int(P2[0][2]) == 3                              # 2 is totally ramified in L/K
        self.P2 = P2[0]
        self.Pd = list(pari.idealprimedec(self.L, d))
        assert len(self.Pd) == 3                                                # √−d splits in L
        self.loc2 = self.place(self.P2, 7)
        self.locd = [self.place(P, 1) for P in self.Pd]
        self.base = self.units + [self.loc2[1]] + [loc[1] for loc in self.locd]
        fix = [s for s in pari.nfgaloisconj(self.L) if pari.nfgaloisapply(self.L, s, self.om) == self.om]
        assert len(fix) == 3
        self.gal = [s for s in fix if pari.nfgaloisapply(self.L, s, self.th) != self.th]
        self.cache = {}
        if tables is None:
            W2 = {c: self.image(c, "2") for c in range(16)}
            Wd = {c: self.image(c, "d", 24, 3) for c in range(4)}
            assert all(len(W) == 4 and isgroup(W) for W in list(W2.values()) + list(Wd.values()))
            tables = W2, Wd
        self.W2, self.Wd = tables
        self.A2 = {c: ann(W, 1 + len(self.loc2[3])) for c, W in self.W2.items()}
        self.Ad = {c: ann(W, 6) for c, W in self.Wd.items()}

    def up(self, x):
        return pari.nfalgtobasis(self.L, x[0] + x[1] * self.om)

    def place(self, P, N):
        """(P, a generator of P, the group (O_L/P^N)*, its components of even order)"""
        r = pari.bnfisprincipal(self.L, P, 1)
        bid = pari.idealstar(self.L, pari.idealpow(self.L, P, N), 1)
        return P, r[1], bid, [i for i, m in enumerate(bid.bid_get_cyc()) if int(m) % 2 == 0]

    def cls(self, a, loc):
        P, u, bid, ev = loc
        v = int(pari.nfeltval(self.L, a, P))
        lg = pari.ideallog(self.L, pari.nfeltdiv(self.L, a, pari.nfeltpow(self.L, u, v)), bid)
        return [v & 1] + [int(lg[i]) & 1 for i in ev]

    def clsK(self, x, where):
        """the class of x ∈ K in K_v*/K_v*² at v = 2 or √−d, as an int"""
        z = pari.nfalgtobasis(self.K, x[0] + x[1] * pari("y"))
        if where == "2":
            v = int(pari.nfeltval(self.K, z, self.pK2))
            lg = pari.ideallog(self.K, pari.nfeltdiv(self.K, z, 2 ** v), self.bidK2)
            bits = [int(t) & 1 for t, m in zip(lg, self.bidK2.bid_get_cyc()) if int(m) % 2 == 0]
        else:
            v = int(pari.nfeltval(self.K, z, self.pKd))
            s = pari.nfalgtobasis(self.K, self.sqd[0] + self.sqd[1] * pari("y"))
            res = pari.nfmodpr(self.K, pari.nfeltdiv(self.K, z, pari.nfeltpow(self.K, s, v)), self.modKd)
            bits = [int(not pari.issquare(res))]
        return (v & 1) | sum(bit << (i + 1) for i, bit in enumerate(bits))

    def gD(self, x, D):
        c = self.c
        x2 = kmul(c, x, x)
        D2 = kmul(c, D, D)
        t = [kmul(c, x2, x), kmul(c, (self.b[0], 0), kmul(c, D, x2)), kmul(c, (self.b[1], 0), kmul(c, D2, x)),
             kmul(c, (self.b[2], 0), kmul(c, D2, D))]
        return sum(a for a, _ in t), sum(b for _, b in t)

    def image(self, cl, where, R=8, T=4):
        """the image of E_D(K_v) in (L ⊗ K_v)*/squares, for D of class cl, from x = (a + bω) s^t, s = 2 or √−d"""
        s = (2, 0) if where == "2" else self.sqd
        D = next(x for e in range(2) for a, b in itertools.product(range(-12, 13), repeat=2) if (a, b) != (0, 0)
                 for x in [kmul(self.c, (a, b), s) if e else (a, b)] if self.clsK(x, where) == cl)
        locs = [self.loc2] if where == "2" else self.locd
        W = {tuple([0] * sum(1 + len(loc[3]) for loc in locs))}
        for t in range(-T, T + 1):
            sc, num = (1, 0), (1, 0)
            for _ in range(abs(t)):
                num, sc = (kmul(self.c, num, s), sc) if t > 0 else (num, kmul(self.c, sc, s))
            Dp = kmul(self.c, D, kmul(self.c, sc, sc))                         # x = num/sc: X = num sc, D' = D sc²
            for a, b in itertools.product(range(-R, R + 1), repeat=2):
                X = kmul(self.c, kmul(self.c, (a, b), num), sc)
                y2 = self.gD(X, Dp)
                if (a, b) == (0, 0) or y2 == (0, 0) or self.clsK(y2, where) != 0:
                    continue
                e = self.up(X) - pari.nfeltmul(self.L, self.up(Dp), self.th)
                W.add(tuple(bit for loc in locs for bit in self.cls(e, loc)))
        return W

    def prime(self, p, r):
        if (p, r) not in self.cache:
            e = self.om - pari.nfalgtobasis(self.L, r)
            Ps = [P for P in pari.idealprimedec(self.L, p) if int(pari.nfeltval(self.L, e, P)) > 0]
            if len(Ps) == 3:
                locs = [self.place(P, 1) for P in Ps]
                res = [[pari.nfmodpr(self.L, t, m) for t in self.roots] for m in [pari.nfmodprinit(self.L, P)
                                                                                   for P in Ps]]
                self.cache[p, r] = (Ps[0], locs, res)
            else:
                assert len(Ps) == 1
                self.cache[p, r] = (Ps[0], None, None)
        return self.cache[p, r]

    def norm_bits(self, a, plist):
        """the class of N_(L/K)(a) in K*/K*² on −1, 2, √−d, λ_1, …, λ_k"""
        N = a
        for s in self.gal:
            N = pari.nfeltmul(self.L, N, pari.nfgaloisapply(self.L, s, a))
        v2_ = int(pari.nfeltval(self.L, N, self.P2)) // 3
        vd = int(pari.nfeltval(self.L, N, self.Pd[0]))
        vs = [int(pari.nfeltval(self.L, N, P)) for P, lam in plist]
        q = pari.nfeltdiv(self.L, N, pari.nfeltmul(self.L, pari.nfeltpow(self.L, self.up((2, 0)), v2_),
                                                   pari.nfeltpow(self.L, self.up(self.sqd), vd)))
        for (P, lam), v in zip(plist, vs):
            q = pari.nfeltdiv(self.L, q, pari.nfeltpow(self.L, lam, v))
        assert q in (pari.nfalgtobasis(self.L, 1), pari.nfalgtobasis(self.L, -1))
        return [int(q != pari.nfalgtobasis(self.L, 1)), v2_ & 1, vd & 1] + [v & 1 for v in vs]

    def twist(self, gens, k3odd, plain=False):
        pi = (1, 0)
        for g in gens:
            pi = kmul(self.c, pi, g)
        if plain:
            return pi
        cube = kmul(self.c, kmul(self.c, pi, pi), pi)
        for w in ([(-1, 2), (1, -2)] if k3odd else [(1, 0), (-1, 0)]):
            t = kmul(self.c, w, cube)
            if t[0] % 4 == 1 and t[1] % 4 == 0:
                return kmul(self.c, w, pi)
        raise AssertionError(gens)

    def selmer(self, ps, rs, gens, u, k3odd, plain=False, at2=True):
        """dim Sel₂(E_D/K)"""
        D = kmul(self.c, u, self.twist(gens, k3odd, plain))
        Dl = self.up(D)
        G, plist, three = list(self.base), [], []
        for p, r, lam in zip(ps, rs, gens):
            P, locs, res = self.prime(p, r)
            plist.append((P, self.up(lam)))
            if locs is None:
                G.append(self.up(lam))
            else:
                G += [loc[1] for loc in locs]
                three.append((locs, res))
        rows = [list(r) for r in zip(*[self.norm_bits(a, plist) for a in G])]
        if at2:
            apply(rows, self.A2[self.clsK(D, "2")], [self.cls(a, self.loc2) for a in G])
        apply(rows, self.Ad[self.clsK(D, "d")], [[b for loc in self.locd for b in self.cls(a, loc)] for a in G])
        for locs, res in three:
            W = {tuple([0] * 6)}
            for rho in res[0]:                                                  # the 2-torsion point at x = D ρ
                vec = []
                for m, loc in enumerate(locs):
                    j = [j for j in range(3) if res[m][j] == rho]
                    assert len(j) == 1
                    if j[0] == 0:
                        el = pari.nfeltmul(self.L, self.th - self.roots[1], self.th - self.roots[2])
                    else:
                        el = pari.nfeltmul(self.L, Dl, self.roots[j[0]] - self.th)
                    vec += self.cls(el, loc)
                W.add(tuple(vec))
            W = {tuple(x ^ y for x, y in zip(a, b)) for a in W for b in W}
            assert len(W) == 4
            apply(rows, ann(W, 6), [[b for loc in locs for b in self.cls(a, loc)] for a in G])
        return len(G) - rank2(rows)


F = None
FAMS = None
S = None


def init(d, P, tables):
    global F, FAMS, S
    F = twist.Field(d)
    FAMS = {(u, k3): F.family(x, P, k3) for u, x in UNITS.items() for k3 in (False, True)}
    S = Descent(d, tables)


def job(w):
    ps, rs, gens = w
    k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
    keys = sorted(key for key in FAMS if key[1] == k3)
    xs = twist.values(F, list(ps), list(rs), [FAMS[key] for key in keys])
    n = sum(S.prime(p, r)[1] is not None for p, r in zip(ps, rs))
    gens = [tuple(g) for g in gens]
    out = {}
    for (name, _), x in zip(keys, xs):
        u = UNITS[name]
        dims = [S.selmer(ps, rs, gens, u, k3), S.selmer(ps, rs, gens, u, k3, plain=True),
                S.selmer(ps, rs, gens, u, k3, at2=False)]
        out[name] = (round(x), dims)
    return len(ps), k3, n, out, max(abs(x - round(x)) for x in xs)


def check_twist(d, P):
    """φ_u is the character of E_D: (D/𝔮) a_q(E) = 2 Re φ_u(𝔮) at the split q < 1500, at a few 𝔫"""
    E0 = pari.ellinit(CURVES[d][0])
    ap = {q: int(pari.ellap(E0, q)) for q in P if q < 1500}
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if 1500 < p < 2500][:20]
    work += list(itertools.islice(twist.products(P, 2, 3000, conj), 20))
    n = 0
    for ps, rs, gens in work:
        k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
        for name, x in UNITS.items():
            T, ex, e = FAMS[name, k3]
            D = kmul(S.c, x, S.twist(gens, k3))
            for q, (r, A, B) in P.items():
                if q >= 1500 or q in ps or ap[q] == 0:
                    continue
                s = T[A % 8, B % 8] * leg(A + B * (d + 1) // 2, d) ** e
                s *= math.prod(leg(A + B * rr, p) for p, rr in zip(ps, rs))
                assert leg((D[0] + D[1] * r) % q, q) * ap[q] == s * (2 * A + B), (d, name, ps, q)
                n += 1
    return n


def run(d, args, total):
    top = max(args.max, args.max2 // 5, args.max3 // 35, 3000) + 1
    P = {p: v for p, v in twist.Field(d).primes(top).items() if p > 3}
    init(d, P, None)
    ntr = check_twist(d, P)
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3)):
        work += list(twist.products(P, k, t, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(d, P, (S.W2, S.Wd))) as pool:
        rows = pool.map(job, work, chunksize=8)
    print(f"# d = {d}: {len(rows)} 𝔫, values within {max(r[4] for r in rows):.1e} of an integer; E_D has the "
          f"character φ_u at {ntr} traces; the local images at 2 and √−d are groups of order 4")
    c = Counter()
    for k, k3, n, out, _ in rows:
        for name, (V, dims) in out.items():
            assert all(m % 2 == 0 for m in dims)
            a, b = int("2" in name), int("√" in name)
            f = 1 + a + (k3 == b)
            e = None if V == 0 else v2(V)

            def law(rho, floor):
                return (e is None and rho > 0) or (e is not None and e >= floor + rho and (e == floor) == (rho == 0))
            rho = dims[0] // 2
            key = name, k3
            c[key, "n"] += 1
            c[key, "ok"] += law(rho, f + n)
            c[key, "eq"] += e == f + n
            c[key, "n>0 eq"] += n > 0 and e == f + n
            c[key, "hi"] += rho > 0
            c[key, "att"] += rho > 0 and e == f + n + rho
            c[key, "z"] += e is None
            c[key, "plain"] += law(dims[1] // 2, f + n)
            c[key, "no 2"] += law(dims[2] // 2, f + n)
            c[key, "no n"] += law(rho, f)
    for name in UNITS:
        for k3 in (False, True):
            key = name, k3
            a, b = int("2" in name), int("√" in name)
            print(f"(125) d = {d}, u = {name}, k₃ {'odd' if k3 else 'even'}, floor {1 + a + (k3 == b)} + n: "
                  f"{c[key, 'ok']} of {c[key, 'n']}, at the floor {c[key, 'eq']} ({c[key, 'n>0 eq']} with n > 0), "
                  f"ρ > 0 at {c[key, 'hi']}, attained there {c[key, 'att']}, zeros {c[key, 'z']}; controls, w = 1 "
                  f"{c[key, 'plain']}, no condition at 2 {c[key, 'no 2']}, n dropped {c[key, 'no n']}")
            for t in ("n", "ok", "eq", "n>0 eq", "hi", "att", "z", "plain", "no 2", "no n"):
                total[t] += c[key, t]
    total["rows"] += len(rows)
    total["traces"] += ntr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--max2", type=int, default=20000)
    ap.add_argument("--max3", type=int, default=100000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    total = Counter()
    for d in FIELDS:
        run(d, args, total)
    print(f"# all: {total['rows']} 𝔫, {total['traces']} traces; {total['ok']} of {total['n']}, at the floor "
          f"{total['eq']} ({total['n>0 eq']} with n > 0), ρ > 0 at {total['hi']}, attained there {total['att']}, "
          f"zeros {total['z']}; controls, w = 1 {total['plain']}, no condition at 2 {total['no 2']}, n dropped "
          f"{total['no n']}")


if __name__ == "__main__":
    main()
