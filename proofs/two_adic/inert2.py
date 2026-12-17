"""(69)-(71), (75), (76), (88)-(92): the 2-Selmer rank at the inert fields where exactly one 𝔭_i splits in L.

Notation as in proofs/two_adic/inert1.py, whose Ψ(c, b, s, X, w, τ) = dim Sel₂ at u = 1 holds at every d, as its proof
uses nothing of 43 and 163 but g: c is the class of ϖ at 𝔔, b its classes at the primes 𝔇_k over √−d, s the spin,
X = (∏_(j≠i) λ_j/𝔭_i), w the twist unit and τ the class of w π_𝔫 at 2, 1 or 1 + 4ω.

  - G_d. Let F be the cubic field of L, d = 𝔞²𝔟 there, α a generator of 𝔞 or α υ, υ the unit of F, and
    β_k = √α_i √α_j for {i, j, k} = {1, 2, 3}. The roots of G_d are ±β₁ ± β₂ ± β₃ with sign product 1. An element
    of Gal(L(β₁, β₂)/L) other than 1 flips two β_k, so it moves every root. At 𝔓 of degree 1, G_d has four roots
    mod p_i where (α₁α₂/𝔓) = (α₁α₃/𝔓) = 1 and none otherwise; p_i ∤ 2d is prime to the index of G_d, as the other
    primes of disc G_d are inert in K. By reciprocity these symbols are functions of c and b.
  - Classes. λ_i = ϖ σϖ σ²ϖ, so its class at 𝔔 is a function of c, and so are p_i mod 4 and λ_i³ mod 4.
    π_𝔫 = y/w has the class of w y. Where p_i ≡ 3 mod 4, the X of (75) is ∏_(j≠i) (λ_i/𝔭_j), which is
    X (λ_i, π_𝔫/λ_i)₂ by reciprocity in K.
  - Generators. For a unit ε of L, εϖ has classes c + c(ε), b + b(ε) and spin s + (σε, ϖ)_𝔔.

The script checks Ψ, the root rules, the classes and the twist of X against heegner35.py and Legendre symbols at actual
𝔫. It then tabulates ρ = dim Sel₂/2 at all 16,384 cases of each field. For each law it takes the cases in its setting,
one prime (X = 0, π_𝔫 = λ_i) or any, and solves for a sign ν on classes of ϖ mod 4√−d or mod 4, over all eight
generators εϖ: ρ = 0 exactly where s X = ν(ϖ), or ρ ≥ 2 (ρ ≥ 3 in (92)) wherever s X = ν(ϖ). (70), (88), the second line
of (71) and (90) need no sign.

usage: uv run -q --with numpy --with cypari2 python proofs/two_adic/inert2.py
"""

import itertools
import os
import random
import sys
from collections import defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import twist                                                            # noqa: E402
from heegner23 import conj                                              # noqa: E402
from heegner35 import kmul                                              # noqa: E402
from twist import leg                                                   # noqa: E402
from inert1 import QUARTIC, Psi, enc, pari                              # noqa: E402

GD = {11: "x^4 - 2*x^3 - 4*x^2 - 6*x - 2", 19: "x^4 - x^3 - 2*x^2 - 6*x - 2", 67: "x^4 - 2*x^3 - 32*x^2 - 34*x - 46",
      43: "x^4 - x^3 - 5*x^2 - 35*x + 64", 163: "x^4 - x^3 - 20*x^2 + 112*x - 170"}
BS = ((0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1))


class Psi2(Psi):
    def unit(self):
        return super().unit() if self.d in QUARTIC else None

    def quartic(self):
        """classes at 𝔔 and valuations at the 𝔇_k of α₁α₂ and α₁α₃, for the α whose quartic is G_d"""
        S, L = self.S, self.S.L
        F = pari.bnfinit(pari(f"x^3 + {S.b[0]}*x^2 + {S.b[1]}*x + {S.b[2]}"), 1)
        fac = pari.idealfactor(F, self.d)
        a = next(fac[0][i] for i in range(len(fac[0])) if int(fac[1][i]) == 2)
        e, gen = pari.bnfisprincipal(F, a, 1)
        assert all(int(x) == 0 for x in e)                              # 𝔞 is principal
        al = pari.lift(pari.nfbasistoalg(F, gen))
        u = pari.lift(F.bnf_get_fu()[0])
        th = pari.nfbasistoalg(L, S.th)
        target = pari.polredabs(pari(GD[self.d]))
        pari.set_real_precision(80)
        for cand in (al, pari.lift(pari.Mod(al * u, F.nf_get_pol()))):
            r = pari.polroots(pari.minpoly(pari.Mod(cand, F.nf_get_pol())))
            sq = [pari.sqrt(x) for x in r]
            q = pari(1)
            for e in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)):
                z = e[0] * sq[1] * sq[2] + e[1] * sq[0] * sq[2] + e[2] * sq[0] * sq[1]   # ±β₁ ± β₂ ± β₃
                q = q * (pari("x") - z)
            poly = pari.round(pari.real(q))
            if float(pari.norml2(q - poly)) > 1e-40:
                continue
            if pari.polredabs(poly) == target:
                q = [int(x) for x in pari.factor(pari.poldisc(pari(GD[self.d])))[0]]
                assert all(x in (-1, 2, self.d) or pari.kronecker(-self.d, x) == -1 for x in q)
                x = pari.nfalgtobasis(L, pari.lift(pari.subst(cand, "x", th)))
                xs = [x, self.ap(x, 1), self.ap(x, 2)]
                out = []
                for j in (1, 2):
                    y = pari.nfeltmul(L, xs[0], xs[j])
                    out.append((enc(self.S.cls(y, S.loc2)), [int(pari.nfeltval(L, y, loc[0])) for loc in S.locd]))
                return out
        raise AssertionError("no α gives G_d")

    def four(self, c, b):
        """G_d has four roots mod p_i"""
        return all(self.H[ca][c] ^ (sum(v * x for v, x in zip(vals, b)) & 1) == 0 for ca, vals in self.alq)

    def h_class(self):
        """the class at 𝔔 of 1 + 4y, y not of the form x² + x mod 𝔔"""
        S, L = self.S, self.S.L
        rng = random.Random(3)
        seen = set()
        for _ in range(60):
            y = pari.nfalgtobasis(L, pari(" + ".join(f"({rng.randint(-3, 3)})*t^{e}" for e in range(6))))
            seen.add(enc(S.cls(pari.nfeltadd(L, pari.nfalgtobasis(L, 1), pari.nfeltmul(L, 4, y)), S.loc2)))
        assert len(seen) == 2 and 0 in seen
        return max(seen)


def classes(Ph):
    """classes at 𝔔 of λ_i, of π_𝔫 from (w, τ), and the twist from X_Ψ = ∏ (λ_j/𝔭_i) to the X of (75)"""
    S = Ph.S
    Ph.m1 = enc(S.cls(S.up((-1, 0)), S.loc2))
    Ph.hK = enc(S.cls(S.up((1, 4)), S.loc2))
    assert Ph.hK == Ph.hc                                               # 1 + 4ω is the class h of 1 + 4O_L
    Ph.one_mod4 = {0, Ph.hK, Ph.m1, Ph.m1 ^ Ph.hK}                       # λ³ ≡ ±1 mod 4, so p_i ≡ 1 mod 4


def ell(Ph, c):
    return c ^ Ph.Sg[c] ^ Ph.Sg[Ph.Sg[c]]                                 # λ_i = ϖ σϖ σ²ϖ


def pic(Ph, w, tau):
    return Ph.c_w[w] ^ (Ph.hK if tau else 0)                            # π_𝔫 = y/w, y = 1 or 1 + 4ω


def case(Ph, c):
    """p_i ≡ 3 mod 4, else λ_i³ ≡ 1 or −1 mod 4"""
    lc = ell(Ph, c)
    return "3" if lc not in Ph.one_mod4 else ("+1" if lc in (0, Ph.hK) else "-1")


def twist_x(Ph, c, w, tau):
    """X of (75) = X_Ψ + this, by reciprocity in K: (λ_i/𝔭_j)(λ_j/𝔭_i) = (λ_i, λ_j)_2"""
    if case(Ph, c) != "3":
        return 0
    lc = ell(Ph, c)
    return Ph.H[lc][pic(Ph, w, tau) ^ lc]


def check(Ph, rng):
    """Ψ, the root rules, the classes and the twist of X against heegner35.py and Legendre symbols at actual 𝔫"""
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
            assert Ph.dim(c, b, s, X, w, tau) == S.selmer(ps, rs, gens, (1, 0), k3odd), (Ph.d, ps)
            nroots = len(pari.polrootsmod(pari(GD[Ph.d]), ps[0]))
            assert nroots in (0, 4) and (nroots == 4) == Ph.four(c, b), (ps[0], nroots)
            if Ph.d in QUARTIC:
                assert (len(pari.polrootsmod(pari(QUARTIC[Ph.d]), ps[0])) == 0) == Ph.no_root(c)
            A, B = gens[0]
            cube = kmul(S.c, kmul(S.c, (A, B), (A, B)), (A, B))            # λ_i³
            sign = next((e for e in (1, -1) if (cube[0] - e) % 4 == 0 and cube[1] % 4 == 0), None)
            assert (case(Ph, c) == "3") == (ps[0] % 4 == 3) == (sign is None)
            assert sign is None or case(Ph, c) == ("+1" if sign == 1 else "-1")
            x_law = sum(int(leg(A + B * r, p) == -1) for p, r in zip(ps[1:], rs[1:])) & 1
            if ps[0] % 4 == 3:
                assert x_law == X ^ twist_x(Ph, c, w, tau), (Ph.d, ps)
            if k == 1:
                assert pic(Ph, w, tau) == ell(Ph, c) and X == 0
            n += 1
    return n


def units(Ph):
    """for each unit ε of L mod squares: its class at 𝔔, its classes at the 𝔇_k, and the class of σε at 𝔔"""
    S, L = Ph.S, Ph.S.L
    out = []
    for bits in itertools.product((0, 1), repeat=len(S.units)):
        e = pari.nfalgtobasis(L, 1)
        for bit, u in zip(bits, S.units):
            e = pari.nfeltmul(L, e, u) if bit else e
        out.append((enc(S.cls(e, S.loc2)), tuple(S.cls(e, loc)[1] for loc in S.locd),
                    enc(S.cls(Ph.ap(e, 1), S.loc2))))
    assert len(out) == 8
    return out


def table(Ph):
    """ρ at every case of the data"""
    return {(c, b, s, X, w, tau): Ph.dim(c, list(b), s, X, w, tau) // 2
            for c in range(0, 256, 2) for b in BS
            for s, X, w, tau in itertools.product((0, 1), (0, 1), ("1", "-1", "√−d", "-√−d"), (0, 1))}


def solve(Ph, rho, dom, target, iff, mod4):
    """a sign ν on classes of ϖ (mod 4 if mod4, else mod 4√−d) with target(ρ) ⟺ (iff) or ⟸ s X = ν(ϖ), over all
    the cases dom allows and all eight generators εϖ; returns (cases, classes, classes where ν is forced, failures)"""
    good, ncase, fail = {}, 0, 0
    for c in range(0, 256, 2):
        for b in BS:
            sets = []
            for X, w, tau in itertools.product((0, 1), ("1", "-1", "√−d", "-√−d"), (0, 1)):
                if not dom(c, b, X, w, tau):
                    continue
                xp = X ^ twist_x(Ph, c, w, tau)
                sets.append(frozenset(t for t in (0, 1) if target(rho[c, b, t ^ X, xp, w, tau])))
                ncase += 2
            if not sets:
                continue
            if iff:
                if len(set(sets)) != 1 or len(sets[0]) != 1:
                    fail += 1
                    continue
                good[c, b] = sets[0]
            else:
                good[c, b] = frozenset.intersection(*sets)

    def key(c, b):
        return min(c, c ^ Ph.hc) if mod4 else (min(c, c ^ Ph.hc), b)
    allowed = defaultdict(lambda: {0, 1})
    for (c, b), g in good.items():
        for ce, be, cs in Ph.U:
            b1 = tuple(x ^ y for x, y in zip(b, be))
            allowed[key(c ^ ce, b1)] &= {t ^ Ph.H[cs][c] for t in g}
    fail += sum(not v for v in allowed.values())
    return ncase, len(allowed), sum(len(v) == 1 for v in allowed.values()), fail


def laws(Ph):
    """each law as (name, domain, target, iff, mod 4)"""
    d = Ph.d

    def one(c, X, w, tau):
        return X == 0 and pic(Ph, w, tau) == ell(Ph, c)
    four, gfour = Ph.four, (lambda c: not Ph.no_root(c))
    if d in (11, 19, 67):
        return [
            ("(70)", lambda c, b, X, w, tau: one(c, X, w, tau) and w == "1",
             lambda r, c, b: (r == 0) == (not four(c, list(b))), None, None),
            ("(88)", lambda c, b, X, w, tau: w == "1", lambda r, c, b: (r == 0) == (not four(c, list(b))), None, None),
            ("(69) with the first line of (89)", lambda c, b, X, w, tau: w == "-1" and case(Ph, c) == "-1",
             lambda r: r == 0, True, False),
            ("(89), second line", lambda c, b, X, w, tau: w == "-1" and case(Ph, c) == "+1", lambda r: r == 0, True,
             False),
            ("(89), third line", lambda c, b, X, w, tau: w == "-1" and case(Ph, c) == "3", lambda r: r == 0, True,
             False),
            ("(75), first line, with (65)", lambda c, b, X, w, tau: w in ("√−d", "-√−d") and case(Ph, c) == "3",
             lambda r: r == 0, True, True),
            ("(75), second line", lambda c, b, X, w, tau: w in ("√−d", "-√−d") and case(Ph, c) != "3",
             lambda r: r == 0, True, True),
            ("(91)", lambda c, b, X, w, tau: one(c, X, w, tau) and w == "1" and four(c, list(b)), lambda r: r >= 2,
             False, True)]
    return [
        ("(71), first line", lambda c, b, X, w, tau: one(c, X, w, tau) and w == "1" and gfour(c), lambda r: r >= 2,
         False, False),
        ("(71), second line", lambda c, b, X, w, tau: one(c, X, w, tau) and w == "-1" and gfour(c)
         and four(c, list(b)), lambda r, c, b: r >= 2, None, None),
        ("(90)", lambda c, b, X, w, tau: w == "-1" and gfour(c) and four(c, list(b)), lambda r, c, b: r >= 2, None,
         None),
        ("(76), first line, with (66)", lambda c, b, X, w, tau: w in ("√−d", "-√−d") and gfour(c)
         and case(Ph, c) == "3", lambda r: r >= 2, False, True),
        ("(76), second line", lambda c, b, X, w, tau: w in ("√−d", "-√−d") and gfour(c) and case(Ph, c) != "3",
         lambda r: r >= 2, False, True),
        ("(92)", lambda c, b, X, w, tau: one(c, X, w, tau) and w == "-1" and gfour(c) and four(c, list(b)),
         lambda r: r >= 3, False, True)]


def frobenius(Ph, rho, dom, rule):
    """cases of dom, and those where rule(ρ, c, b) fails, at every s"""
    n = bad = 0
    for (c, b, s, X, w, tau), r in rho.items():
        if dom(c, b, X, w, tau):
            n += 1
            bad += not rule(r, c, b)
    return n, bad


def main():
    rng = random.Random(15)
    for d in (11, 19, 67, 43, 163):
        Ph = Psi2(d)
        Ph.alq = Ph.quartic()
        Ph.hc = Ph.h_class()
        classes(Ph)
        Ph.U = units(Ph)
        n = check(Ph, rng)
        print(f"d = {d}: G_d is the quartic of α; at all {n} 𝔫 tried, Ψ = dim Sel₂, G_d has four roots by the rule, "
              f"p_i mod 4 and λ_i³ mod 4 are read from c, and X of (75) is X_Ψ times the twist")
        rho = table(Ph)
        for name, dom, target, iff, mod4 in laws(Ph):
            if iff is None:
                n, bad = frobenius(Ph, rho, dom, target)
                print(f"  {name}: {n} cases, against at {bad}")
            else:
                ncase, ncls, forced, fail = solve(Ph, rho, dom, target, iff, mod4)
                print(f"  {name}: {ncase} cases, a sign ν on {ncls} classes mod {'4' if mod4 else '4√−d'} over "
                      f"all 8 generators, forced at {forced}; failures {fail}")


if __name__ == "__main__":
    main()
