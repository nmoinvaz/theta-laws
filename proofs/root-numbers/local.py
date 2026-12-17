"""Exact root numbers of the S-unit twists, for proofs/root-numbers.md: (131)–(133) and (136).

For φ((β)) = χ(β) (β/𝔫) β^(2j+1), with χ a character of (O/𝔐)* and 𝔫 = 𝔭₁⋯𝔭_k over split primes, Proposition T of
the proof gives

    W_j (π̄_𝔫/|π_𝔫|)^(2j+1) = i^(2j+1) (−1/𝔫) χ(π_𝔫) Π_(v ∈ S) ε(Φ_v)/ε(η_v ω_(1/2)),

with Φ_v the local component of φ, η_v = (π_𝔫, ·)_v, and S the primes over 2 and d. Each local constant is Tate's
(3.2.6.1) or (3.2.6.2), a finite Gauss sum with ψ_v(y/c) = exp(−2πi Tr(y/c)) for y ∈ O. The script computes the
right side exactly in Q(ζ_M) at one π_𝔫 in each class that the proof needs, and compares each law with it. Where
the class's prime has norm below --check, it also compares W_j with the root number that the law's script computes
from the functional equation.

usage: uv run -q --with numpy --with cypari2 python proofs/root-numbers/local.py [--check 400] [--fields 7,11,...]
"""
import argparse
import cmath
import math
import os
import sys
from collections import Counter

import cypari2

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
import eisenstein  # noqa: E402
import gaussian  # noqa: E402
import heegner18  # noqa: E402
import heegner24  # noqa: E402
import heegner26  # noqa: E402
import heegner38  # noqa: E402
import heegner39  # noqa: E402
import heegner40  # noqa: E402
import twist  # noqa: E402

pari = cypari2.Pari()
pari.allocatemem(800 * 10**6)
ZK = pari("(n) -> n.zk")
DIFF = pari("(n) -> n.diff")
EF = pari("(p) -> [p.e, p.f]")


class Cyc:
    """Q(ζ_M), ζ_M = exp(2πi/M)"""

    def __init__(self, M):
        self.M = M
        self.P = pari(f"polcyclo({M}, y)")
        self.pow = {}

    def z(self, k):
        k %= self.M
        if k not in self.pow:
            self.pow[k] = pari.Mod(pari(f"y^{k}"), self.P)
        return self.pow[k]

    def one(self):
        return self.z(0)

    def root(self, v):
        """ζ_M^k for a complex root of unity v of order dividing M"""
        k = round(cmath.phase(v) * self.M / (2 * math.pi)) % self.M
        assert abs(v - cmath.exp(2j * math.pi * k / self.M)) < 1e-9, v
        return self.z(k)

    def conj(self, a):
        return pari.Mod(pari.subst(pari.lift(a), "y", pari(f"y^{self.M - 1}")), self.P)

    def num(self, a):
        return complex(pari.subst(pari.lift(a), "y", pari(f"exp(2*Pi*I/{self.M})")))


class Field:
    """K = Q(√−d) = Q[x]/(pol), x = i, √−2, e^(iπ/3) or (1 + √−d)/2, in Q(ζ_M) with x in the upper half plane"""

    def __init__(self, d):
        self.d = d
        self.pol = {1: "x^2 + 1", 2: "x^2 + 2", 3: "x^2 - x + 1"}.get(d, f"x^2 - x + {(d + 1) // 4}")
        self.nf = pari.nfinit(self.pol)
        assert str(ZK(self.nf)) == "[1, x]"
        self.bnf = pari.bnfinit(self.pol, 1)
        M = {1: 32, 2: 32, 3: 144}.get(d, 8 * d)
        self.C = C = Cyc(M)
        if d == 1:
            self.x = C.z(M // 4)
        elif d == 2:
            self.x = C.z(M // 8) + C.z(3 * M // 8)
        elif d == 3:
            self.x = C.z(M // 6)
        else:
            g = sum(int(pari.kronecker(t, d)) * C.z(8 * t) for t in range(1, d))
            assert g * g == -d and C.num(g).imag > math.sqrt(d) / 2                # g = i√d, the upper root
            self.x = (1 + g) / 2
        self.i = C.z(M // 4)
        self.sqrt2 = C.z(M // 8) + C.z(-M // 8)
        diff = DIFF(self.nf)
        self.S = []
        for q in sorted({2, d}):
            if q == 1:
                continue
            for pr in pari.idealprimedec(self.nf, q):
                e, f = (int(t) for t in EF(pr))
                gen = pari.nfbasistoalg(self.nf, pari.bnfisprincipal(self.bnf, pr)[1])
                self.S.append({"pr": pr, "q": q, "gen": gen, "e": e, "f": f, "n": int(pari.idealval(self.nf, diff, pr)),
                               "kmax": (2 * e + 1 if e == 1 else 2 * e + 2) if q == 2 else 2})
        self.reps_cache = {}

    def el(self, a, b):
        return pari(f"Mod({a} + ({b})*x, {self.pol})")

    def ab(self, e):
        p = pari.lift(e)
        return int(pari.polcoef(p, 0)), int(pari.polcoef(p, 1))

    def cyc(self, e):
        a, b = self.ab(e)
        return a + b * self.x

    def norm(self, e):
        return int(pari.norm(e))

    def conj(self, e):
        a, b = self.ab(e)
        return self.el(a, -b) if self.d in (1, 2) else self.el(a + b, -b)

    def sqrt(self, n):
        """√n in Q(ζ_M), for n = 2^a d^b"""
        out = self.C.one()
        while n % 2 == 0:
            n //= 2
            out *= self.sqrt2
        while n % self.d == 0 and self.d > 2:
            n //= self.d
            out *= -self.i * self.cyc(self.el(-1, 2))                            # √d = −i √−d, √−d = 2x − 1
        assert n == 1
        return out

    def phase(self, e):
        """e/|e| in Q(ζ_M)"""
        return self.cyc(e) / self.sqrt(self.norm(e))

    def hilbert(self, a, b, v):
        return int(pari.nfhilbert(self.nf, a, b, v["pr"]))

    def reps(self, v, k):
        """(representatives of (O/𝔭^k)*, the multiplicity of each class among them)"""
        key = (str(v["pr"]), k)
        if key not in self.reps_cache:
            q = v["q"]
            if k == 0:
                out, mult = [self.el(1, 0)], 1
            elif k == 1 and v["f"] == 1:
                out, mult = [self.el(t, 0) for t in range(1, q)], 1
            else:
                m = q ** ((k + v["e"] - 1) // v["e"])
                out = [self.el(a, b) for a in range(m) for b in range(m) if a or b]
                out = [y for y in out if int(pari.nfeltval(self.nf, y, v["pr"])) == 0]
                mult = m * m // q ** (v["f"] * k)
            self.reps_cache[key] = (out, mult)
        return self.reps_cache[key]

    def additive(self, y, c):
        """ψ_v(y/c) = exp(−2πi Tr(y/c)) in Q(ζ_M), for y ∈ O and c a power of the generator of v"""
        t = pari.nfelttrace(self.nf, y / c)
        k = -t * self.C.M
        assert pari.denominator(k) == 1, t
        return self.C.z(int(k))


class Character:
    """a character χ of (O/𝔐)*, given on a + bx, with its local components by the CRT"""

    def __init__(self, K, M, f):
        self.K, self.f = K, f
        self.fa = pari.idealfactor(K.nf, M)
        self.prs = [self.fa[0][i] for i in range(len(self.fa[0]))]
        self.memo = {}

    def __call__(self, e):
        return self.f(*self.K.ab(e))

    def local(self, v, e):
        """χ_v(e) = χ(ẽ), ẽ ≡ e at v and 1 at the other primes of 𝔐"""
        key = (str(v["pr"]), self.K.ab(e))
        if key not in self.memo:
            one = self.K.el(1, 0)
            targets = [e if pari.idealval(self.K.nf, pr, v["pr"]) else one for pr in self.prs]
            if not any(pari.idealval(self.K.nf, pr, v["pr"]) for pr in self.prs):
                self.memo[key] = 1
            else:
                et = pari.nfbasistoalg(self.K.nf, pari.idealchinese(self.K.nf, self.fa, targets))
                self.memo[key] = self(et)
        return self.memo[key]


def conductor(K, f, v):
    """the least a with f trivial on 1 + 𝔭^a, for f on the units at v"""
    reps, _ = K.reps(v, v["kmax"])
    one = K.el(1, 0)
    for a in range(v["kmax"] + 1):
        if all(abs(f(y) - 1) < 1e-9 for y in reps if y == one or int(pari.nfeltval(K.nf, y - one, v["pr"])) >= a):
            return a
    raise AssertionError(v["q"])


def gauss(K, f, v, a):
    """τ = Σ f(y) ψ_v(y/c) over (O/𝔭^a)*, c = ϖ^(a + n), divided by √N𝔭^a"""
    C = K.C
    c = v["gen"] ** (a + v["n"])
    reps, mult = K.reps(v, a)
    tau = sum(C.root(f(y)) * K.additive(y, c) for y in reps) / mult
    norm = v["q"] ** (v["f"] * a)
    assert tau * C.conj(tau) == norm, (v["q"], a)
    return tau / K.sqrt(norm)


def epsilon(K, unit_inv, at_gen, v, cache=None):
    """the phase of Tate's ε(ξ ω_(1/2), ψ_v), with ξ^(−1) = unit_inv on units and ξ(ϖ_v) = at_gen"""
    if cache is not None and "tau" in cache:
        a, tau = cache["a"], cache["tau"]
    else:
        a = conductor(K, unit_inv, v)
        tau = gauss(K, unit_inv, v, a) if a else K.C.one()
        if cache is not None:
            cache.update(a=a, tau=tau)
    return at_gen ** (a + v["n"]) * tau, a


ETA = {}


def root_number(K, chi, pi, j, minus1, cache):
    """W_j (π̄/|π|)^(2j+1) by Proposition T, for φ((β)) = χ(β) (β/𝔫) β^(2j+1), π = π_𝔫, minus1 = (−1/𝔫)"""
    C = K.C
    total = K.i ** (2 * j + 1) * minus1 * C.root(chi(pi))
    info = []
    for iv, v in enumerate(K.S):
        gen = v["gen"]
        at = K.phase(gen) ** (2 * j + 1)
        for w in K.S:
            if w is not v:
                at *= C.root(chi.local(w, gen))
            at *= K.hilbert(gen, pi, w)                                          # (ϖ_v/𝔫) by reciprocity
        ephi, a = epsilon(K, lambda y: chi.local(v, y), at, v, cache.setdefault(iv, {}))
        key = (K.d, K.ab(pi), iv)
        if key not in ETA:
            ETA[key] = epsilon(K, lambda y: K.hilbert(pi, y, v), C.one() * K.hilbert(pi, gen, v), v)
        eeta, b = ETA[key]
        total *= ephi / eeta
        info.append((a, b))
    return total, info


def cphase(K, e):
    """e/|e| as a complex number"""
    z = K.C.num(K.cyc(e))
    return z / abs(z)


def symbol(K, x, pi):
    """(x/𝔫) by Hilbert reciprocity: Π_(w ∈ S) (x, π_𝔫)_w"""
    return math.prod(K.hilbert(x, pi, w) for w in K.S)


def classes(K, M, items):
    """one (p, r, λ) per class of λ mod M"""
    seen = {}
    for it in items:
        k = str(pari.nfeltreduce(K.nf, pari.nfalgtobasis(K.nf, K.el(*it[2])), pari.idealhnf(K.nf, M)))
        seen.setdefault(k, it)
    return list(seen.values())


def report(out, tally, law, d, what):
    out.append(f"{law} d = {d}: exact at {tally[law, d, 'ok']} of {tally[law, d, 'n']} {what}; the functional "
               f"equation's W agrees at {tally[law, d, 'num ok']} of {tally[law, d, 'num']}")


def law131(d, args, out, tally):
    """(131) at j = 0 and (136) at j = 1, 2: d = 7 and the inert fields, classes of π_𝔫 mod 8"""
    K = Field(d)
    F = twist.Field(d)
    P = {p: v for p, v in F.primes(max(3001, args.check)).items() if p > 3}
    H = heegner38
    H.init(d, P)
    items = [(p, r, (A, B)) for p, (r, A, B) in sorted(P.items())]
    items += [(p, (1 - r) % p, (A + B, -B)) for p, (r, A, B) in sorted(P.items())]
    reps = classes(K, 8, items)
    out.append(f"# d = {d}: {len(reps)} classes of λ mod 8 among the normalized split primes below {max(P)}")
    assert len(reps) == (16 if d == 7 else 48)
    kron = 1 if (-d) % 8 == 1 else -1
    zz = K.phase(K.el(0, 1)) ** 2 if d == 7 else K.C.one()                      # z₇/z̄₇
    M = pari("8*(-1 + 2*x)")
    good = 0
    for name in H.U:
        t = F.chars[F.unit_char(H.U[name], P)]
        u = K.el(*H.U[name])
        good += all(t[a, b] == math.prod(K.hilbert(u, K.el(a, b), v) for v in K.S if v["q"] == 2) for a, b in t)
    out.append(f"# d = {d}: ε_u = Π_(v ∣ 2) (u, ·)_v on (O/8)* at {good} of {len(H.U)} units")
    chars, caches = {}, {}
    for name in H.U:
        for k3 in (False, True):
            T, ex, e = H.FAMS[name, k3]

            def f(a, b, T=T, e=e):
                v = T[a % 8, b % 8] * (F.legd[(a + b * (d + 1) // 2) % d] if e else 1)
                assert abs(v) > 0.5, (a, b)
                return complex(v)
            chars[name, k3] = Character(K, M, f)
            caches[name, k3] = {}
    for p, r, lam in reps:
        k3 = p % 4 == 3
        pi = K.el(*lam)
        wpi = K.el(*H.twist_elt([lam], k3))
        w = wpi / pi
        for name in H.U:
            u = K.el(*H.U[name])
            D = u * wpi
            sign = kron * (-1 if K.norm(D) % d == 0 else 1)
            for j in (0, 1, 2):
                X, _ = root_number(K, chars[name, k3], pi, j, -1 if k3 else 1, caches[name, k3])
                lhs = X * K.phase(K.conj(u * w)) ** (2 * j + 1)
                rhs = (-1) ** j * sign * zz ** ((2 * j + 1) * H.S[name])
                law = "(131)" if j == 0 else "(136)"
                tally[law, d, "n"] += 1
                tally[law, d, "ok"] += lhs == rhs
                tally[law, d, "c1"] += lhs == rhs * sign * kron
                tally[law, d, "c2"] += lhs == (-1) ** j * sign
                if lhs != rhs:
                    out.append(f"FAIL {law} d = {d}, u = {name}, p = {p}, j = {j}")
                if p < args.check:
                    W = K.C.num(X) * cphase(K, pi) ** (2 * j + 1)
                    xw = twist.values(F, [p], [r], [H.FAMS[name, k3]], j=j, phase=True)[0][1]
                    tally[law, d, "num"] += 1
                    tally[law, d, "num ok"] += abs(W - xw) < 1e-6
    for law, what in (("(131)", "(unit, class) pairs at j = 0"), ("(136)", "(unit, class, j) at j = 1, 2")):
        report(out, tally, law, d, what)
        out.append(f"    controls: without (−1)^[d ∣ N(D)] {tally[law, d, 'c1']}"
                   + (f", without (z₇/z̄₇)^s {tally[law, d, 'c2']}" if d == 7 else ""))


def normalized(K, items, ok):
    """the items whose λ passes ok"""
    out = [it for it in items if ok(K.el(*it[2]))]
    assert len(out) == len(items)
    return out


def law132(args, out, tally):
    """(132): Q(√−2), classes of λ mod 4√−2"""
    d, H = 2, heegner18
    K = Field(d)
    P = H.split(pari, max(3001, args.check))
    eps = heegner39.EPS_E

    def norm(a, b):
        e = eps[(a % 8, b % 4)]
        return a * e, b * e
    items = [(p, r, norm(a, b)) for p, (r, a, b) in sorted(P.items())]
    items += [(p, (-r) % p, norm(a, -b)) for p, (r, a, b) in sorted(P.items())]
    reps = classes(K, pari("4*x"), normalized(K, items, lambda e: eps[(K.ab(e)[0] % 8, K.ab(e)[1] % 4)] == 1))
    out.append(f"# d = 2: {len(reps)} classes of λ mod 4√−2 among the normalized split primes below {max(P)}")
    assert len(reps) == 8
    M = pari("4*x")
    rt2 = K.el(0, 1)
    good = 0
    for name in H.U:
        t = H.character(H.EVEN[name])
        u = K.el(*heegner39.UNIT[name])
        good += all(t[a, b] == K.hilbert(u, K.el(a, b), K.S[0]) for a, b in t)
    out.append(f"# d = 2: ε_u = (u, ·)_√−2 on (O/4√−2)* at {good} of {len(H.U)} units")
    for p, r, lam in reps:
        k3 = p % 8 == 3
        pi = K.el(*lam)
        S = H.series(not k3)
        leg = symbol(K, rt2, pi)
        assert leg == heegner39.EPS_S[(lam[0] % 8, lam[1] % 4)] == int(pari.kronecker(r, p))
        for name in H.U:
            t, c = S[name]
            chi = Character(K, M, lambda a, b, t=t: complex(t[(a % 8, b % 4)]))
            u = K.el(*heegner39.UNIT[name])
            w = rt2 if k3 else K.el(1, 0)
            vD = (name in ("sqrt-2", "-sqrt-2")) + k3
            cu = heegner39.table(name, k3)
            assert cu == -(-1) ** ((c > 0) * vD)
            X, _ = root_number(K, chi, pi, 0, -1 if k3 else 1, {})
            lhs = X * K.phase(K.conj(u * w))
            tally["(132)", d, "n"] += 1
            tally["(132)", d, "ok"] += lhs == cu * leg
            tally["(132)", d, "c1"] += lhs == cu
            tally["(132)", d, "c2"] += lhs == -(-1) ** vD * leg
            if lhs != cu * leg:
                out.append(f"FAIL (132) u = {name}, p = {p}")
            if p < args.check:
                W = K.C.num(X) * cphase(K, pi)
                xw = H.lval([p], [r], t, c, phase=True)[1]
                tally["(132)", d, "num"] += 1
                tally["(132)", d, "num ok"] += abs(W - xw) < 1e-6
    report(out, tally, "(132)", d, "(unit, class) pairs")
    out.append(f"    controls: without (√−2/𝔫) {tally['(132)', d, 'c1']}, without [t > 0] {tally['(132)', d, 'c2']}")


def law133(d, args, out, tally):
    """(133): Q(i), classes of λ mod 8, and Q(√−3), classes of λ mod 24"""
    K = Field(d)
    if d == 1:
        E, conj, units, M = gaussian.Gauss(), heegner24.conj, heegner24.UNITS, pari("8")
    else:
        E, conj, units, M = eisenstein.Eisen(), heegner26.conj, heegner26.UNITS, pari("24")
    P = E.primes(max(3001, args.check))
    items = [(p, r, (A, B)) for p, (r, A, B) in sorted(P.items())]
    items += [(p, *conj(p, r, A, B)[:1], conj(p, r, A, B)[1:]) for p, (r, A, B) in sorted(P.items())]
    items = [(p, r, tuple(lam)) for p, r, lam in items]
    if d == 1:
        ok = lambda e: abs(E.chi0[K.ab(e)[0] % 8, K.ab(e)[1] % 8] - 1) < 1e-9          # noqa: E731
    else:
        ok = lambda e: abs(E.chi0[K.ab(e)[0] % 24, K.ab(e)[1] % 24] - 1) < 1e-9        # noqa: E731
    reps = classes(K, M, normalized(K, items, ok))
    out.append(f"# d = {d}: {len(reps)} classes of λ mod {M} among the primary split primes below {max(P)}")
    assert len(reps) == (8 if d == 1 else 48)
    fams = {}
    for name, x in units.items():
        for sgn, fam in E.family(x, P).items():
            fams[name, sgn] = fam
    good, mod = 0, 8 if d == 1 else 24
    prim = [(a, b) for a, b in E.units if ok(K.el(a, b))]
    for (name, sgn), fam in fams.items():
        u = K.el(*units[name])
        T = fam[0]
        good += all(abs(T[a, b] - math.prod(K.hilbert(u, K.el(a, b), v) for v in K.S)) < 1e-9 for a, b in prim)
        unit = (0, 1) if d == 1 else (mod - 1, 0)                                # i, or −1
        good += abs(T[unit] / E.chi0[unit] - sgn) < 1e-9
    out.append(f"# d = {d}: ε_u = Π_(v ∈ S) (u, ·)_v at the primary classes, and ε_u({'i' if d == 1 else '−1'}) = "
               f"the sign, at {good} of {2 * len(fams)} (unit, sign) checks")
    two, three = (K.el(1, 1), None) if d == 1 else (K.el(2, 0), K.el(1, -2))       # 1 + i; 2, −√−3
    for p, r, lam in reps:
        pi = K.el(*lam)
        if d == 1:
            par = -1 if p % 8 == 5 else 1
            minus1, sym3 = 1, 1
            sym2 = symbol(K, two, pi)
            assert sym2 == int(pari.kronecker(1 + r, p))
        else:
            par = p % 12 == 7
            minus1 = -1 if par else 1
            sym2, sym3 = symbol(K, two, pi), symbol(K, three, pi)
            assert sym2 == int(pari.kronecker(2, p)) and sym3 == int(pari.kronecker(-(2 * r - 1), p))
        for name in units:
            if d == 1:
                t, c = fams[name, par]
                chi = Character(K, M, lambda a, b, t=t: complex(t[a % 8, b % 8]))
                cu = heegner40.C1[par, name]
            else:
                T, c = fams[name, -1 if par else 1]
                chi = Character(K, M, lambda a, b, T=T: complex(T[a % 24, b % 24]))
                cu = heegner40.C3[par, name]
            u = K.el(*units[name])
            X, _ = root_number(K, chi, pi, 0, minus1, {})
            lhs = X * K.phase(K.conj(u))
            rhs = K.C.root(cu) * sym3 * (sym2 if name == "1" else 1)
            tally["(133)", d, "n"] += 1
            tally["(133)", d, "ok"] += lhs == rhs
            tally["(133)", d, "c1"] += lhs == K.C.root(cu) * sym3
            tally["(133)", d, "c2"] += lhs == K.C.root(cu) * (sym2 if name == "1" else 1)
            if lhs != rhs:
                out.append(f"FAIL (133) d = {d}, u = {name}, p = {p}")
            if p < args.check:
                W = K.C.num(X) * cphase(K, pi)
                vals = gaussian.values if d == 1 else eisenstein.values
                xw = vals(E, [p], [r], [fams[name, par if d == 1 else (-1 if par else 1)]], phase=True)[0][1]
                tally["(133)", d, "num"] += 1
                tally["(133)", d, "num ok"] += abs(W - xw) < 1e-6
    report(out, tally, "(133)", d, "(unit, class) pairs")
    out.append(f"    controls: without the symbol at u = 1 {tally['(133)', d, 'c1']}"
               + (f", without (−√−3/𝔫) {tally['(133)', d, 'c2']}" if d == 3 else ""))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", type=int, default=400)
    ap.add_argument("--fields", default="7,11,19,43,67,163,2,1,3")
    args = ap.parse_args()
    tally = Counter()
    for d in (int(x) for x in args.fields.split(",")):
        out = []
        if d in (7, 11, 19, 43, 67, 163):
            law131(d, args, out, tally)
        elif d == 2:
            law132(args, out, tally)
        else:
            law133(d, args, out, tally)
        print("\n".join(out), flush=True)


if __name__ == "__main__":
    main()
