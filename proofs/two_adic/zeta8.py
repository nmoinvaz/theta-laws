"""(81): the 2-Selmer group over K = Q(√−2) at one prime p ≡ 1 mod 8, u = 1, by a 2-descent over F = Q(ζ₈).

E_D: y² = x(x² + 4Dx + 2D²) as in Lemma 13, with D = xλ, x = ±1 and D a square at √−2 in classes A and B (Lemma 1,
c = 0). Its other 2-torsion points have x = θ = Dθ₁ and τθ, θ₁ = −2 + √2, τ: ζ ↦ ζ³ the generator of Gal(F/K). The map
P ↦ x(P) − θ embeds Sel₂(E_D/K) in F*/F*², with N(β) for the class of x(P). F has class number 1, and 𝔭 = (λ) splits
as 𝔓 𝔓' with 𝔓 = (ϖ), 𝔓' = τ𝔓, N(ϖ) = ϖ τϖ = λ. So Sel₂ lies in ⟨ζ, 1 + √2, 1 − ζ, ϖ, τϖ⟩, cut out by:
  - at 𝔭, the span of the images of (0, 0) and (θ, 0), of order 4 = |E_D(Q_p)[2]|, as the reduction is additive;
  - at √−2, the image of E_D(K_v), the same as for D = 1 as D is a square there, found by a search for points and of
    order 8 = |E(K_v)[2]| 2^[K_v:Q₂].
At 𝔓 the class of y is (v(y), (y/ϖ^v / 𝔓)), and at 𝔓' that of τy at 𝔓. With c the class of ϖ at the prime w = (1 − ζ)
over 2 and s = (τϖ/𝔓), every symbol is (g/𝔓) = (g, ϖ)_w for a 2-unit g, or s. So dim Sel₂ is a function of c and s.
The product formula for (ϖ, τϖ) gives s² (ϖ, τϖ)_w = 1, which leaves the classes c with (c, τc)_w = 1.

(2/p)₄ = (√2/𝔓) and (−4/p)₈ = ((1 + i)/𝔓), i = ζ², put class A at (√2, ϖ)_w = ((1 + i), ϖ)_w = 1. The script checks
the formula and the symbols at actual primes, then runs all such unit classes c and both s. dim Sel₂ is odd, so the even
cases do not occur. In class A, ρ = 1 exactly where ((1 + ζ)/𝔓) = −1, at every ζ of order 8, and ρ = 2 elsewhere; in
class B, ρ = 1.

usage: uv run -q --with numpy --with cypari2 python proofs/two_adic/zeta8.py
"""

import itertools

import cypari2

pari = cypari2.Pari()
pari.allocatemem(400 * 10**6)

F = pari.bnfinit(pari("polcyclo(8, t)"), 1)
assert int(F.bnf_get_no()) == 1
Kf = pari.nfinit(pari("y^2 + 2"))
FFINT = pari("a -> polcoef(a.pol, 0)")


def el(s):
    return pari.nfalgtobasis(F, pari(s))


def mul(*xs):
    out = el("1")
    for x in xs:
        out = pari.nfeltmul(F, out, x)
    return out


def tau(x):
    return pari.nfalgtobasis(F, pari.subst(pari.lift(pari.nfbasistoalg(F, x)), "t", pari("t^3")))


W2 = pari.idealprimedec(F, 2)[0]
assert int(W2[2]) == 4                                                  # w⁴ = (2)
BW = pari.idealstar(F, pari.idealpow(F, W2, 9), 1)                      # 1 + w⁹ ⊂ F_w*²
EVW = [i for i, m in enumerate(BW.bid_get_cyc()) if int(m) % 2 == 0]
UW = pari.bnfisprincipal(F, W2, 1)[1]
VK = pari.idealprimedec(Kf, 2)[0]
BK = pari.idealstar(Kf, pari.idealpow(Kf, VK, 5), 1)                    # 1 + v⁵ ⊂ K_v*²
EVK = [i for i, m in enumerate(BK.bid_get_cyc()) if int(m) % 2 == 0]
UK = pari.nfalgtobasis(Kf, pari("y"))


def cls_w(a):
    v = int(pari.nfeltval(F, a, W2))
    lg = pari.ideallog(F, pari.nfeltdiv(F, a, pari.nfeltpow(F, UW, v)), BW)
    return (v & 1,) + tuple(int(lg[i]) & 1 for i in EVW)


def cls_v(a):
    """a ∈ K = Q(y), y = √−2"""
    v = int(pari.nfeltval(Kf, a, VK))
    lg = pari.ideallog(Kf, pari.nfeltdiv(Kf, a, pari.nfeltpow(Kf, UK, v)), BK)
    return (v & 1,) + tuple(int(lg[i]) & 1 for i in EVK)


def to_k(a):
    """an element of F fixed by τ as an element of K, √−2 = ζ + ζ³"""
    x = pari.nfbasistoalg(F, a)
    s5 = pari.subst(pari.lift(x), "t", pari("t^5"))                       # ζ ↦ ζ⁵ sends √−2 to −√−2
    a0 = pari.lift(pari.Mod((pari.lift(x) + s5) / 2, pari("polcyclo(8, t)")))
    b0 = pari.lift(pari.Mod((pari.lift(x) - s5) / 2 / pari("t + t^3"), pari("polcyclo(8, t)")))
    assert pari.poldegree(a0, "t") <= 0 and pari.poldegree(b0, "t") <= 0
    return pari.nfalgtobasis(Kf, pari.polcoef(a0, 0, "t") + pari.polcoef(b0, 0, "t") * pari("y"))


assert len(cls_w(el("t"))) == 6 and len(cls_v(pari.nfalgtobasis(Kf, 3))) == 4


def rank2(vs):
    rows, r = [list(v) for v in vs], 0
    n = len(rows[0]) if rows else 0
    for col in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col]:
                rows[i] = [x ^ y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def span(vs):
    out = {tuple([0] * len(vs[0]))}
    for v in vs:
        out |= {tuple(x ^ y for x, y in zip(v, u)) for u in out}
    return out


def add(*vs):
    return tuple(sum(x) & 1 for x in zip(*vs))


# a basis of F_w*/F_w*² and the Hilbert symbol at w on it
REPS = []
for e in itertools.product(range(-2, 3), repeat=4):
    a = el(" + ".join(f"({c})*t^{i}" for i, c in enumerate(e)))
    if a == el("0"):
        continue
    if rank2([cls_w(r) for r in REPS] + [cls_w(a)]) > len(REPS):
        REPS.append(a)
    if len(REPS) == 6:
        break
assert len(REPS) == 6
GRAM = [[int(pari.nfhilbert(F, a, b, W2) == -1) for b in REPS] for a in REPS]
CODE = {}
for bits in itertools.product((0, 1), repeat=6):
    CODE[add(*[cls_w(r) for r, b in zip(REPS, bits) if b] or [(0,) * 6])] = bits
assert len(CODE) == 64


def hil(x, y):
    """(x, y)_w = −1 for classes x, y"""
    bx, by = CODE[x], CODE[y]
    return sum(bx[i] * GRAM[i][j] * by[j] for i in range(6) for j in range(6)) & 1


TAU = {x: cls_w(tau(mul(*[r for r, b in zip(REPS, CODE[x]) if b]))) for x in CODE}
NORM = {x: cls_v(to_k(mul(*[r for r, b in zip(REPS, CODE[x]) if b] + [tau(r) for r, b in zip(REPS, CODE[x]) if b])))
        for x in CODE}
for a in REPS[:3]:
    for b in REPS[3:]:
        assert TAU[cls_w(mul(a, b))] == add(TAU[cls_w(a)], TAU[cls_w(b)])

ZETA, EPS, PI2 = el("t"), el("1 + t - t^3"), el("1 - t")              # ζ, 1 + √2, the prime over 2
SQ2 = el("t - t^3")
TH1 = pari.nfeltadd(F, el("-2"), SQ2)
GENS = [ZETA, EPS, PI2]


def local_v():
    """the image of E(K_v)/2 in F_w*/F_w*², E: y² = x(x² + 4x + 2), from points with x ∈ K"""
    seen = {cls_w(pari.nfeltmul(F, el("-1"), TH1))}                    # (0, 0)
    for a, b, t in itertools.product(range(-12, 13), range(-12, 13), range(-4, 5)):
        xk = pari.nfalgtobasis(Kf, pari(f"({a} + {b}*y) * y^{t + 4} / 16"))
        if xk == pari.nfalgtobasis(Kf, 0):
            continue
        f = pari.nfeltmul(Kf, xk, pari.nfeltadd(Kf, pari.nfeltmul(Kf, xk, pari.nfeltadd(Kf, xk, 4)), 2))
        if f == pari.nfalgtobasis(Kf, 0) or any(cls_v(f)):
            continue
        xf = pari.nfalgtobasis(F, pari.subst(pari.lift(pari.nfbasistoalg(Kf, xk)), "y", pari("t + t^3")))
        seen.add(cls_w(pari.nfeltadd(F, xf, pari.nfeltmul(F, el("-1"), TH1))))
        if len(span(list(seen))) == 8:
            break
    img = span(list(seen))
    assert len(img) == 8
    return img


def dim_sel(c, s, img_v, x):
    """dim Sel₂ at the class c of ϖ at w, the spin s and D = xλ"""
    gw = [cls_w(g) for g in GENS]
    tg = [TAU[g] for g in gw]
    base = []                                                           # each generator at (𝔓, 𝔓') and at w
    for g, t in zip(gw, tg):
        base.append(((0, hil(g, c), 0, hil(t, c)), g))
    base.append(((1, 0, 0, s), c))                                       # ϖ
    base.append(((0, s, 1, 0), TAU[c]))                                  # τϖ
    xw = cls_w(el(str(x)))
    th1, th1p = cls_w(TH1), cls_w(tau(TH1))
    tw = cls_w(pari.nfeltmul(F, el("2"), SQ2))
    w_p = span([(1, s ^ hil(add(xw, th1), c), 1, s ^ hil(add(xw, th1p), c)),        # (0, 0): −θ, −τθ; −1 a square
                (0, hil(add(th1, tw), c), 1, s ^ hil(add(xw, tw), c))])               # (θ, 0)
    assert len(w_p) == 4
    n = 0
    for e in itertools.product((0, 1), repeat=5):
        vp = add(*[b[0] for b, k in zip(base, e) if k] or [(0,) * 4])
        vw = add(*[b[1] for b, k in zip(base, e) if k] or [(0,) * 6])
        n += vp in w_p and vw in img_v
    return n.bit_length() - 1


def check(img_v, top):
    """the formula at actual primes: Sel₂ ∋ the image of (0, 0), dim ∈ {3, 5} in class A and 3 in class B"""
    out = {"A": 0, "B": 0}
    for p in pari.primes([3, top]):
        p = int(p)
        if p % 8 != 1:
            continue
        P = pari.idealprimedec(F, p)[0]
        om = pari.bnfisprincipal(F, P, 1)[1]
        c = cls_w(om)
        mp = pari.nfmodprinit(F, P)

        def sym(y):
            """(y/𝔓) = −1"""
            return int(pari.kronecker(int(FFINT(pari.nfmodpr(F, y, mp))), p) == -1)
        s = sym(tau(om))
        for g in GENS:
            assert sym(g) == hil(cls_w(g), c) and sym(tau(g)) == hil(TAU[cls_w(g)], c), p
        lam = to_k(mul(om, tau(om)))
        cl = cls_v(lam)
        a2 = pow(2, (p - 1) // 4, p) == 1
        b8 = pow(p - 4, (p - 1) // 8, p) == 1
        assert a2 == (hil(cls_w(SQ2), c) == 0) and b8 == (hil(cls_w(el("1 + t^2")), c) == 0), p
        assert NORM[c] == cl and hil(c, TAU[c]) == 0
        x = next((x for x in (1, -1) if cls_v(pari.nfeltmul(Kf, lam, x)) == (0,) * 4), None)
        assert (x is not None) == a2                                    # D is a square at √−2 in classes A, B
        if x is None:
            continue
        d = dim_sel(c, s, img_v, x)
        z = [int(r) for r in pari.polrootsmod(pari("polcyclo(8)"), p)]
        sym = {int(pari.kronecker(1 + r, p)) for r in z}
        if a2 and b8:
            assert d in (3, 5) and len(sym) == 1
            assert (d == 3) == (sym.pop() == -1), p
            out["A"] += 1
        elif a2:
            assert d == 3
            out["B"] += 1
    return out


def run(img_v):
    """all unit classes c with (c, τc)_w = 1 and D a square at √−2, at both s; an even dim Sel₂ cannot occur, as
    dim Sel₂ − 1 ≡ corank Sel_(2^∞) mod 2 (Cassels), and the corank is even, Sel_(2^∞) being an O-module"""
    out = {}
    for c in CODE:
        if c[0] or hil(c, TAU[c]):
            continue                                                    # (ϖ, τϖ)_w = s² = 1 by the product formula
        x = next((x for x in (1, -1) if add(NORM[c], cls_v(pari.nfalgtobasis(Kf, x))) == (0,) * 4), None)
        if x is None or hil(cls_w(SQ2), c):
            continue
        cl = "A" if hil(cls_w(el("1 + t^2")), c) == 0 else "B"
        syms = {hil(cls_w(pari.nfeltadd(F, el("1"), el(f"t^{j}"))), c) for j in (1, 3, 5, 7)}
        dims = [dim_sel(c, s, img_v, x) for s in (0, 1)]
        assert any(d % 2 for d in dims)
        for d in dims:
            key = (cl, tuple(sorted(syms)), d if d % 2 else "even")
            out[key] = out.get(key, 0) + 1
    return out


def main():
    img_v = local_v()
    print("F = Q(ζ₈): class number 1; the image of E(K_v)/2 at √−2 has order 8")
    n = check(img_v, 200000)
    print(f"at all {n['A']} class A and {n['B']} class B primes p ≡ 1 mod 8 below 200,000: the class at 2 and the "
          f"symbols follow c; dim Sel₂ ∈ {{3, 5}} in A with dim 3 exactly where ((1 + ζ)/p) = −1, and 3 in B")
    for (cl, syms, d), k in sorted(run(img_v).items(), key=str):
        at = ["none", "all"][syms[0]] if len(syms) == 1 else "some"
        print(f"  class {cl}: ((1 + ζ^j)/𝔓) = −1 at j = 1, 3, 5, 7: {at}; dim Sel₂ = {d} at {k} cases (c, s)")


if __name__ == "__main__":
    main()
