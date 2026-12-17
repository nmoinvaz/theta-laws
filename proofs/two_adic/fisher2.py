"""(82): the Cassels–Tate pairing in class B over K = Q(√−2) at one prime, by Fisher's formula for a 2-isogeny.

K = Q(ν), ν = √−2, E_D: y² = x(x² + 4Dx + 2D²), D = xλ with x = ±1 and D a square at ν, as in zeta8.py. Fisher,
arXiv:1509.03234, Section 5, with ξ₁ = ν and the conic of C₁ parametrized by U + iV = (−1 + i(1 − ν))(l + im)²,
gives the 2-coverings

    C₂:  D W(l, m) = ξ₂ s²,  V(l, m) = ξ₂ t²,  V = (1 − ν)(l² − m²) − 2lm,  W = (1 + ν)(l² − m²) − 2lm,

over the ν-covering, with x = νDW/V. The pushout function of T = (0, 0) on C₂ is L_A/L_B, the tangent planes of the
cones D W = ξ₂ s² and V = ξ₂ t² at points over K, and Θ₂(ν, ν) = ∏_v (L_A L_B(P_v), ν)_v. With the planes primitive
at the odd places only v = ν counts: Θ₂ = (X, ν)_ν with X = L_A L_B(P_ν), and (X, −1)_ν = ⟨x₂, T⟩ = 1, for ξ₂ in the
soluble coset, which is λ⟨−1, ν⟩ or ⟨−1, ν⟩.

  (I)  ξ₂ = λ = N(β), β = b₀ + b₁σ a generator of a prime of L = K(σ), σ² = ν, over 𝔭. Cone points (1, x, ν) on
       W = x s², and (νz₀ − z₁, −(1 − ν)z₁, ν(1 − ν)) on V = λ t² with z = β(1 − σ).
  (II) ξ₂ = 1, λ = N(β'), β' = b₀ + b₁σ' a generator of a prime of L' = K(σ'), σ'² = −ν, over 𝔭. Cone points
       (νz₀ − z₁, −(1 + ν)z₁, νλ(1 + ν)) on DW = s² with z = β'(1 + σ')u'^[x = −1], u' = σ'³ + σ'² − 1 of norm −1,
       and (1, 1, ν) on V = t².

L and L' are Q((−2)^(1/4)), of class number 1. In class B, p ≡ 9 mod 16, and (σ/𝔓) = (−2)^((p−1)/8) = −(2/p)₈ =
(σ, β)_w at the place w over 2, by reciprocity in L. Part 1 checks (X, −ν)_ν = (σ, β)_w in (I) and (X, ν)_ν =
(σ', β')_w in (II), at every class of β ∈ O_w* with N(β) ≡ 9 mod 16, in 2-adic arithmetic with tracked precision. A
class is split until every square class it uses is fixed. Either way Θ₂ = (σ/𝔓): in (II) directly, and in (I) by
(X, −1)_ν = 1. Part 2 checks the curves, and runs both rows at one 𝔭 at the class B primes below --max.

usage: uv run -q --with numpy --with cypari2 python proofs/two_adic/fisher2.py [--max 100000]
"""

import argparse
import itertools

import cypari2

pari = cypari2.Pari()
pari.allocatemem(400 * 10**6)

Kf = pari.nfinit(pari("y^2 + 2"))
VK = pari.idealprimedec(Kf, 2)[0]
BK = pari.idealstar(Kf, pari.idealpow(Kf, VK, 5), 1)                    # 1 + ν⁵ ⊂ K_ν*²
EVK = [i for i, m in enumerate(BK.bid_get_cyc()) if int(m) % 2 == 0]
UK = pari.nfalgtobasis(Kf, pari("y"))
Lb = pari.bnfinit(pari("x^4 + 2"), 1)
FFINT = pari("a -> polcoef(a.pol, 0)")
INF = 10**9


def kel(a, b):
    return pari.nfalgtobasis(Kf, pari(f"({a}) + ({b})*y"))


def cls_v(a):
    v = int(pari.nfeltval(Kf, a, VK))
    lg = pari.ideallog(Kf, pari.nfeltdiv(Kf, a, pari.nfeltpow(Kf, UK, v)), BK)
    return (v & 1,) + tuple(int(lg[i]) & 1 for i in EVK)


# Z₂[ν] with tracked precision: (a, b, P) is a + bν, known mod ν^P
def v2(n):
    return INF if n == 0 else (n & -n).bit_length() - 1


def red(a, b, P):
    k, r = divmod(P, 2)
    return (a % (1 << (k + r)), b % (1 << k), P)


def val(x):
    return min(2 * v2(x[0]), 2 * v2(x[1]) + 1, x[2])


def ex(a, b=0):
    return red(a, b, 400)


def add(*xs):
    return red(sum(x[0] for x in xs), sum(x[1] for x in xs), min(x[2] for x in xs))


def neg(x):
    return red(-x[0], -x[1], x[2])


def mul(*xs):
    out = ex(1)
    for x in xs:
        P = min(out[2] + val(x), x[2] + val(out))
        out = red(out[0] * x[0] - 2 * out[1] * x[1], out[0] * x[1] + out[1] * x[0], P)
    return out


def inv(x):
    assert val(x) == 0
    n = x[0] * x[0] + 2 * x[1] * x[1]
    i = pow(n, -1, 1 << (x[2] // 2 + 2))
    return red(x[0] * i, -x[1] * i, x[2])


def divnu(x):
    """x/ν = b − (a/2)ν"""
    assert x[0] % 2 == 0 and x[2] >= 1
    return red(x[1], -(x[0] // 2), x[2] - 1)


NU = ex(0, 1)
SQCLS = {(a, b): cls_v(kel(a, b))[1:] for a, b in itertools.product(range(1, 8, 2), range(4))}


def sqclass(x):
    """the class of x in K_ν*/K_ν*² as 4 bits, or None if the precision does not fix it"""
    v = val(x)
    if v >= x[2] or x[2] < v + 5:
        return None
    u = x
    for _ in range(v):
        u = divnu(u)
    return (v & 1,) + SQCLS[(u[0] % 8, u[1] % 4)]


def xor(c, d):
    return tuple(a ^ b for a, b in zip(c, d))


ONE = (0, 0, 0, 0)
REPS = {}
for a, b, v in itertools.product(range(1, 8, 2), range(4), range(2)):
    REPS.setdefault((v,) + SQCLS[(a, b)], pari.nfeltmul(Kf, kel(a, b), pari.nfeltpow(Kf, UK, v)))
assert len(REPS) == 16
HT = {(c, d): int(pari.nfhilbert(Kf, REPS[c], REPS[d], VK)) for c in REPS for d in REPS}
ROOT16 = {}
for a, b in itertools.product(range(1, 16, 2), range(16)):
    ROOT16.setdefault(((a * a - 2 * b * b) % 16, (2 * a * b) % 16), (a, b))


def sqrt(x):
    """a root of the square x, to precision P − v/2 − 2"""
    v = val(x)
    u = x
    for _ in range(v):
        u = divnu(u)
    ue = ex(u[0], u[1])
    s = ex(*ROOT16[(u[0] % 16, u[1] % 16)])
    target = u[2]
    for _ in range(12):
        e = add(mul(s, s), neg(ue))
        if val(e) >= target:
            break
        s = add(s, mul(divnu(divnu(e)), inv(s)))                          # s − e/(2s), 2 = −ν²
        s = ex(s[0], s[1])                                                # a candidate, checked below
    assert val(add(mul(s, s), neg(ue))) >= target
    s = red(s[0], s[1], target - 2)
    for _ in range(v // 2):
        s = mul(s, NU)
    return s


def form(g, m, c):
    """c(g² − m²) − 2gm at (l, m) = (g, m)"""
    return add(mul(c, add(mul(g, g), neg(mul(m, m)))), neg(mul(ex(2), g, m)))


V1, W1 = add(ex(1), neg(NU)), add(ex(1), NU)                             # 1 − ν, 1 + ν
MINUS, MNU = sqclass(ex(-1)), sqclass(neg(NU))


def lin(c, p):
    return add(*[mul(a, b) for a, b in zip(c, p)])


SMALL = [ex(a, b) for a in range(-3, 4) for b in range(-2, 3)]
PAIRS = []
for g, m in itertools.product(SMALL, SMALL):
    Vv, Wv = form(g, m, V1), form(g, m, W1)
    if val(g) == 0 or val(m) == 0:
        if val(Vv) < 100 and val(Wv) < 100:
            PAIRS.append((g, m, Vv, Wv, sqclass(Vv), sqclass(Wv)))
CA1, LA1 = {}, {}                                                       # (I): the fixed plane at (1, x, ν), L_A(P)
LB2 = {}                                                                # (II): the fixed plane at (1, 1, ν), L_B(P)
for x in (1, -1):
    X = ex(x)
    CA1[x] = (add(W1, neg(X)), neg(add(mul(W1, X), ex(1))), neg(mul(X, NU)))
    for i, (g, m, Vv, Wv, cV, cW) in enumerate(PAIRS):
        if xor(cW, MINUS if x == -1 else ONE) == ONE:
            LA1[(x, i)] = lin(CA1[x], (g, m, sqrt(mul(X, Wv))))
CB2 = (neg(NU), add(NU, ex(-2)), neg(NU))
for i, (g, m, Vv, Wv, cV, cW) in enumerate(PAIRS):
    if cV == ONE:
        LB2[i] = lin(CB2, (g, m, sqrt(Vv)))


def evaluate(case, b0, b1):
    """(X, −ν)_ν and (X, −1)_ν, or a reason the precision is too low"""
    if case == 1:
        lam = add(mul(b0, b0), neg(mul(NU, b1, b1)))
    else:
        lam = add(mul(b0, b0), mul(NU, b1, b1))
    if lam[2] < 6:
        return "split"
    if (lam[0] * lam[0] + 2 * lam[1] * lam[1]) % 16 != 9:
        return "skip"                                                   # not class B
    cl = sqclass(lam)
    x = 1 if cl == ONE else (-1 if cl == MINUS else None)
    assert x is not None                                                # D = xλ is a square at ν
    X = ex(x)
    if case == 1:
        z0, z1 = add(b0, neg(mul(NU, b1))), add(b1, neg(b0))           # β(1 − σ)
        p0 = (add(mul(NU, z0), neg(z1)), neg(mul(V1, z1)), mul(NU, V1))
        cB = (add(mul(V1, p0[0]), neg(p0[1])), neg(add(mul(V1, p0[1]), p0[0])), neg(mul(lam, p0[2])))
        ilam = inv(lam)
        for i, (g, m, Vv, Wv, cV, cW) in enumerate(PAIRS):
            if (x, i) not in LA1 or cV != cl:
                continue
            LB = lin(cB, (g, m, sqrt(mul(Vv, ilam))))
            Xv = mul(LA1[(x, i)], LB)
            c = sqclass(Xv)
            if c is not None:
                return HT[(c, MNU)], HT[(c, MINUS)]
        return "split"
    w0, w1 = add(b0, neg(mul(NU, b1))), add(b0, b1)                       # β'(1 + σ')
    if x == -1:
        u0, u1 = neg(W1), neg(NU)
        w0, w1 = add(mul(w0, u0), neg(mul(NU, w1, u1))), add(mul(w0, u1), mul(w1, u0))
    p1 = (add(mul(NU, w0), neg(w1)), neg(mul(W1, w1)), mul(NU, lam, W1))
    D = mul(X, lam)
    cA = (mul(D, add(mul(W1, p1[0]), neg(p1[1]))), mul(D, neg(add(mul(W1, p1[1]), p1[0]))), neg(p1[2]))
    for i, (g, m, Vv, Wv, cV, cW) in enumerate(PAIRS):
        if i not in LB2 or xor(cW, cl if x == 1 else xor(cl, MINUS)) != ONE:
            continue
        LA = lin(cA, (g, m, sqrt(mul(D, Wv))))
        Xv = mul(LA, LB2[i])
        c = sqclass(Xv)
        if c is not None:
            return HT[(c, MNU)], HT[(c, MINUS)]
    return "split"


def h_table(sign):
    """(σ, β)_w in L = Q(σ), σ⁴ = −2, ν = sign σ², by β mod σ⁹: b₀ mod ν⁵, b₁ mod ν⁴"""
    P2 = pari.idealprimedec(Lb, 2)[0]
    assert int(P2[2]) == 4
    out = {}
    for a0, a1, c0, c1 in itertools.product(range(1, 8, 2), range(4), range(4), range(4)):
        beta = pari(f"({a0}) + ({a1})*({sign})*x^2 + (({c0}) + ({c1})*({sign})*x^2)*x")
        out[(a0, a1, c0, c1)] = int(pari.nfhilbert(Lb, pari("x"), beta, P2))
    return out


def h_of(table, b0, b1):
    if b0[2] < 5 or b1[2] < 4:
        return None
    return table[(b0[0] % 8, b0[1] % 4, b1[0] % 4, b1[1] % 4)]


def part1(case, nmax):
    table = h_table(1 if case == 1 else -1)
    vals, n_cls, depth, skipped = set(), 0, 0, 0
    stack = [(red(a, b, 4), red(c, d, 4)) for a in range(1, 4, 2) for b in range(4)
             for c in range(4) for d in range(4)]
    while stack:
        b0, b1 = stack.pop()
        r = evaluate(case, b0, b1)
        h = h_of(table, b0, b1)
        if r == "skip":
            skipped += 1
            continue
        if r == "split" or h is None:
            n = b0[2]
            assert n < nmax, (case, b0, b1)
            k, rr = divmod(n, 2)
            if rr == 0:
                kids = [(b0[0] + i * (1 << k), b0[1]) for i in (0, 1)], [(b1[0] + i * (1 << k), b1[1]) for i in (0, 1)]
            else:
                kids = [(b0[0], b0[1] + i * (1 << k)) for i in (0, 1)], [(b1[0], b1[1] + i * (1 << k)) for i in (0, 1)]
            stack += [(red(*u, n + 1), red(*w, n + 1)) for u in kids[0] for w in kids[1]]
            continue
        vals.add((r[0] if case == 1 else r[0] * r[1]) * h)           # (X, −ν)_ν in (I), (X, ν)_ν in (II)
        n_cls += 1
        depth = max(depth, b0[2])
    return vals, n_cls, depth, skipped


def check_curves():
    """C₂ covers C₁: νW² + 4WV − νV² = 4(l² + m²)²; WV has no repeated root away from 2"""
    P = pari("(1 - y)*(l^2 - m^2) - 2*l*m")
    Q = pari("(1 + y)*(l^2 - m^2) - 2*l*m")
    lhs = pari.Mod(pari("y") * Q**2 + 4 * Q * P - pari("y") * P**2, pari("y^2 + 2"))
    assert pari.lift(lhs) == pari("4*(l^2 + m^2)^2")
    p1, q1 = pari.subst(P, "m", 1), pari.subst(Q, "m", 1)
    d = [pari.norm(pari.Mod(pari.poldisc(f, "l"), pari("y^2 + 2"))) for f in (p1, q1)]
    r = pari.norm(pari.Mod(pari.polresultant(p1, q1, "l"), pari("y^2 + 2")))
    assert all(abs(int(t)) & (abs(int(t)) - 1) == 0 for t in d + [r])
    return [int(t) for t in d], int(r)


def lam_of(beta, sign):
    """b₀, b₁ of β = b₀ + b₁σ with σ = x, σ² = sign ν, exactly and in K, and λ = N(β) ∈ K"""
    c = [int(pari.polcoef(pari.lift(beta), i, "x")) for i in range(4)]
    k0, k1 = kel(c[0], sign * c[2]), kel(c[1], sign * c[3])
    lam = pari.nfeltadd(Kf, pari.nfeltmul(Kf, k0, k0), pari.nfeltmul(Kf, kel(0, -sign), pari.nfeltmul(Kf, k1, k1)))
    return ex(c[0], sign * c[2]), ex(c[1], sign * c[3]), k0, k1, lam


def kmul(*xs):
    out = kel(1, 0)
    for x in xs:
        out = pari.nfeltmul(Kf, out, x)
    return out


def kadd(*xs):
    out = kel(0, 0)
    for x in xs:
        out = pari.nfeltadd(Kf, out, x)
    return out


def cone_point(case, k0, k1, lam):
    """the cone point of each row that depends on β, in K"""
    nu, v1, w1, m1 = kel(0, 1), kel(1, -1), kel(1, 1), kel(-1, 0)
    if case == 1:
        z0, z1 = kadd(k0, kmul(m1, nu, k1)), kadd(k1, kmul(m1, k0))
        return kadd(kmul(nu, z0), kmul(m1, z1)), kmul(m1, v1, z1), kmul(nu, v1)
    z0, z1 = kadd(k0, kmul(m1, nu, k1)), kadd(k0, k1)
    if any(cls_v(lam)):                                                 # x = −1
        u0, u1 = kmul(m1, w1), kmul(m1, nu)
        z0, z1 = kadd(kmul(z0, u0), kmul(m1, nu, z1, u1)), kadd(kmul(z0, u1), kmul(z1, u0))
    return kadd(kmul(nu, z0), kmul(m1, z1)), kmul(m1, w1, z1), kmul(nu, lam, w1)


def prim_odd(*xs):
    """the odd primes dividing all of xs ∈ K"""
    g = xs[0]
    for x in xs[1:]:
        g = pari.idealadd(Kf, g, x)
    f = pari.idealfactor(Kf, g)
    return [int(f[0][i][0]) for i in range(int(pari.matsize(f)[0])) if int(f[0][i][0]) != 2]


def part2(top):
    """both rows at the same 𝔭: (X, −ν)_ν in (I) and (X, ν)_ν in (II) against (σ/𝔓), and (X, −1)_ν"""
    tables = {1: h_table(1), 2: h_table(-1)}
    n, bad, ctrl, one = 0, 0, 0, 0
    for p in pari.primes([3, top]):
        p = int(p)
        if p % 16 != 9 or pow(2, (p - 1) // 4, p) != 1:
            continue
        law = 1 if pow(p - 2, (p - 1) // 8, p) == 1 else -1               # (σ/𝔓)
        rows, lam1 = [], None
        for case, sign in ((1, 1), (2, -1)):
            for PL in pari.idealprimedec(Lb, p):
                beta = pari.nfbasistoalg(Lb, pari.bnfisprincipal(Lb, PL, 1)[1])
                b0, b1, k0, k1, lam = lam_of(beta, sign)
                if lam1 is None or pari.nfeltval(Kf, lam, pari.idealprimedec(Kf, p)[0]) == \
                        pari.nfeltval(Kf, lam1, pari.idealprimedec(Kf, p)[0]):
                    break
            lam1 = lam1 if lam1 is not None else lam
            assert int(pari.idealnorm(Kf, lam)) == p
            assert all(q == p for q in prim_odd(*cone_point(case, k0, k1, lam))), p
            r = evaluate(case, b0, b1)
            h = h_of(tables[case], b0, b1)
            assert r not in ("skip", "split") and h == law, p
            t, o = (r[0], r[0] * r[1]) if case == 1 else (r[0] * r[1], r[0])
            rows.append((t, o, r[1]))
        n += 1
        bad += any(t != law for t, _, _ in rows)
        one += sum(m == 1 for _, _, m in rows) == 1
        ctrl += sum(o == law for _, o, _ in rows)
    return n, bad, ctrl, one


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=100000)
    ap.add_argument("--nmax", type=int, default=24)
    args = ap.parse_args()
    assert int(Lb.bnf_get_no()) == 1 and int(pari.bnfcertify(Lb)) == 1
    print("L = Q((−2)^(1/4)): class number 1, certified by bnfcertify")
    d, r = check_curves()
    print(f"C₂ covers C₁; the discriminants of V, W have norms {d} and their resultant {r}: powers of 2")
    for case, name, sym in ((1, "(I), ξ₂ = λ", "(X, −ν)_ν (σ, β)_w"), (2, "(II), ξ₂ = 1", "(X, ν)_ν (σ', β')_w")):
        vals, n_cls, depth, skipped = part1(case, args.nmax)
        print(f"{name}: {sym} over {n_cls} classes of β with N(β) ≡ 9 mod 16, split to ν^{depth}: "
              f"values {sorted(vals)}; {skipped} classes with N(β) ≢ 9 mod 16")
        assert vals == {1}
    n, bad, ctrl, one = part2(args.max)
    print(f"at the {n} class B primes below {args.max}, both rows at one 𝔭: (X, −ν)_ν in (I) and (X, ν)_ν in (II) "
          f"= (σ/𝔓) = −(2/p)₈ = (σ, β)_w, failures {bad}; the cone points are primitive at the odd places but 𝔭")
    print(f"(X, −1)_ν = 1 in exactly one row at {one} of {n}")
    print(f"control: the other symbol, (X, ν)_ν in (I) and (X, −ν)_ν in (II), matches at {ctrl} of {2 * n}")
    assert bad == 0


if __name__ == "__main__":
    main()
