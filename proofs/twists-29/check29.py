"""Finite checks for the proof of (29) in proofs/twists-29.md.

1. G = Σ (I(n) − J(n)) q^n and G₁ = Σ (J(n) − 2K(n)) q^n as products of θ(aτ), against direct counts.
2. G is a cusp form of level 144 with T(25) G = 0 and T(49) G = −4 G; G₁ = w + R in M_3/2(576) with w a cusp
   form, T(25) w = 0 and T(49) w = 4 w; the odd part of R is a U₁ + b U₉, U_t = Σ (−4/m) m q^(t m²), to the
   Sturm bound of level 2304; T(25) G = 0 again from the coefficients, to the Sturm bound 36 of level 144.
3. The weight-2 newforms of level dividing 72 and 288, with a₅ and a₇: p = 5 separates 36a, and p = 5, 7
   separate 144 (y² = x³ − 1).
4. At one squarefree n in each class of Waldspurger's corollary: L(E^(d), 1) √|D| / Ω^± exactly, by modular
   symbols, against the law, and against lfun.
5. The root number of E^(d) at one d in each class (sign, Q₂^×/□, Q₃^×/□) of the other d.

usage: uv run -q --with cypari2 python proofs/twists-29/check29.py
"""
import math
from fractions import Fraction as Fr

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(60)


def count(forms, top):
    """r(n) for each diagonal ternary form (a, b, c), n ≤ top"""
    out = []
    for a, b, c in forms:
        r = [0] * (top + 1)
        for x in range(-math.isqrt(top // a), math.isqrt(top // a) + 1):
            for y in range(-math.isqrt(top // b), math.isqrt(top // b) + 1):
                s = a * x * x + b * y * y
                if s > top:
                    continue
                for z in range(-math.isqrt((top - s) // c), math.isqrt((top - s) // c) + 1):
                    r[s + c * z * z] += 1
        out.append(r)
    return out


def squarefree(n):
    return n > 0 and all(n % (p * p) for p in range(2, math.isqrt(n) + 1))


def kron(a, n):
    return int(pari.kronecker(a, n))


def part1_2(top=2400):
    rI, rJ, rK = count([(1, 1, 36), (1, 4, 9), (1, 9, 16)], top)
    pari("T = mfTheta(); th(a, b, c) = mfmul(mfmul(mfbd(T, a), mfbd(T, b)), mfbd(T, c));")
    pari("G = mflinear([th(1, 1, 36), th(1, 4, 9)], [1, -1]); G1 = mflinear([th(1, 4, 9), th(1, 9, 16)], [1, -2]);")
    cg = [int(v) for v in pari(f"mfcoefs(G, {top})")]
    cg1 = [int(v) for v in pari(f"mfcoefs(G1, {top})")]
    print("1. G = Σ (I − J) q^n:", cg == [i - j for i, j in zip(rI, rJ)], ";  G₁ = Σ (J − 2K) q^n:",
          cg1 == [j - 2 * k for j, k in zip(rJ, rK)], f"(n ≤ {top})")
    pari("S1 = mfinit([144, 3/2], 1); v = mftobasis(S1, G, 1);")
    print("2. level 144: dim S =", pari("mfdim(S1)"), "; G in S:", pari("v != 0"),
          "; T(25) G = 0:", pari("mfheckemat(S1, 25) * v == 0"),
          "; T(49) G = −4G:", pari("mfheckemat(S1, 49) * v == -4 * v"))
    B = 36                                                              # (3/2)/12 · [SL₂ : Γ₀(144)] = 36
    ok = all(cg[25 * n] + kron(-n, 5) * cg[n] + (5 * cg[n // 25] if n % 25 == 0 else 0) == 0 for n in range(B + 1))
    print(f"   T(25) G = 0 from the coefficients, n ≤ {B}:", ok)
    pari("""MM = mfinit([576, 3/2]); S2 = mfinit([576, 3/2], 1); v1 = mftobasis(MM, G1, 1);
         M5 = mfheckemat(MM, 25); M7 = mfheckemat(MM, 49); p5 = minpoly(M5); p7 = minpoly(M7);
         h5 = p5 / 'x; h7 = subst(p7, 'x, 'x + 4) / 'x;
         w = subst(h7, 'x, M7 - 4) / subst(h7, 'x, 0) * subst(h5, 'x, M5) / subst(h5, 'x, 0) * v1;
         W = mflinear(MM, w); R = mflinear(MM, v1 - w);""")
    print("   level 576: dim M =", pari("mfdim(MM)"), "; dim S =", pari("mfdim(S2)"), "; minpoly T(25):",
          pari("factor(p5)[,1]~"), "; minpoly T(49):", pari("factor(p7)[,1]~"))
    print("   G₁ in M:", pari("v1 != 0"), "; w in S:", pari("mftobasis(S2, W, 1) != 0"), "; T(25) w = 0:",
          pari("M5 * w == 0"), "; T(49) w = 4w:", pari("M7 * w == 4 * w"))
    top2 = 600                                                          # (3/2)/12 · [SL₂ : Γ₀(2304)] = 576
    cw = [Fr(str(v)) for v in pari(f"mfcoefs(W, {top})")]
    cr = [Fr(str(v)) for v in pari(f"mfcoefs(R, {top2})")]
    u1 = [Fr(0)] * (top2 + 1)
    u9 = [Fr(0)] * (top2 + 1)
    for m in range(1, math.isqrt(top2) + 1, 2):
        u1[m * m] = Fr(kron(-4, m) * m)
        if 9 * m * m <= top2:
            u9[9 * m * m] = Fr(kron(-4, m) * m)
    a, b = cr[1], cr[9] - cr[1] * u1[9]
    odd = all(cr[n] == a * u1[n] + b * u9[n] for n in range(1, top2 + 1, 2))
    print(f"   odd part of R = a U₁ + b U₉ with a = {a}, b = {b}, n ≤ {top2}:", odd)
    return cg, cw


def part3():
    print("3. weight-2 newforms, (a₅, a₇):")
    for NN in (72, 288):
        rows = []
        for M in [int(m) for m in pari(f"divisors({NN})")]:
            for f in pari(f"mf = mfinit([{M}, 2], 0); apply(F -> mfcoefs(F, 7), mfeigenbasis(mf))"):
                rows.append((M, int(f[5]), int(f[7])))
        print(f"   level | {NN}:", rows)


def lvalue(E, d):
    """L(E^(d), 1) √|D| / Ω^ε exactly by modular symbols, D the discriminant of Q(√d), with ε = sign d"""
    D = d if d % 4 == 1 else 4 * d
    eps = 1 if d > 0 else -1
    pari(f"[Mms, xs] = msfromell(ellinit({E}), {eps});")
    r = pari(f"sum(a = 0, {abs(D)} - 1, kronecker({D}, a) * mseval(Mms, xs, [oo, a / {abs(D)}]))")
    num = pari(f"lfun(ellinit(elltwist({E}, {D})), 1) * sqrt({abs(D)})")
    per = pari(f"my(e = ellinit({E})); if({eps} > 0, e.omega[1], -2 * imag(e.omega[2]))")
    return Fr(str(r)), D, float(abs(num / per - r))


def part4(cg, cw):
    E = "[0, 0, 0, 0, 1]"
    om = pari(f"my(e = ellinit({E})); [e.omega[1], -2 * imag(e.omega[2])]")
    print("4. Ω⁻/Ω⁺ − 1/√3 =", pari(f"{om[1]} / {om[0]} - 1 / sqrt(3)"), "; Ω⁺ − √3 Γ(1/3)³/(2^(4/3) π) =",
          pari(f"{om[0]} - sqrt(3) * gamma(1/3)^3 / (2^(4/3) * Pi)"))
    print("   second line, d = −n: 4 r (3 − (n/3)) √n/√|D| = (I − J)² with r = L √|D| / Ω⁻")
    classes = {}
    for n in range(1, 400):
        if not squarefree(n) or n % 3 == 0 or n % 4 == 3 or n % 4 == 0:
            continue
        key = (n % 8, n % 3) if n % 2 else (2, (n // 2) % 8, n % 3)
        if key in classes or cg[n] == 0:
            continue
        classes[key] = n
    for key, n in sorted(classes.items(), key=lambda t: t[1]):
        r, D, err = lvalue(E, -n)
        lhs = 4 * r * (3 - kron(n, 3)) * (1 if abs(D) == n else Fr(1, 2))
        print(f"   class {key}: n = {n}, r = {r}, law {lhs == cg[n] ** 2} ({lhs} vs {cg[n] ** 2}), lfun − r: {err:.1e}")
    print("   first line, d > 0: 4 r (3 − (d/3)) = c₂ w(d)² with r = L √d / Ω⁺, w the φ′ part of G₁")
    classes = {}
    for d in range(1, 400):
        if not squarefree(d) or d % 3 == 0 or d % 4 != 1:
            continue
        key = (d % 8, d % 3)
        if key in classes or cw[d] == 0:
            continue
        classes[key] = d
    for key, d in sorted(classes.items(), key=lambda t: t[1]):
        r, D, err = lvalue(E, d)
        c2 = 3 if d % 8 == 1 else 1
        lhs = 4 * r * (3 - kron(d, 3))
        print(f"   class {key}: d = {d}, r = {r}, law {lhs == c2 * cw[d] ** 2} ({lhs} vs {c2 * cw[d] ** 2}), "
              f"lfun − r: {err:.1e}")


def part5():
    print("5. root numbers of E^(d) at the other d prime to 3, one d per class (sign, Q₂^×/□, Q₃^×/□):")
    seen = {}
    for d in list(range(1, 300)) + list(range(-1, -300, -1)):
        n = abs(d)
        if not squarefree(n) or n % 3 == 0:
            continue
        if (d > 0 and d % 4 == 1) or (d < 0 and d % 4 != 1):
            continue
        odd = n if n % 2 else n // 2
        key = (d > 0, n % 2, odd % 8, n % 3)
        if key in seen:
            continue
        D = d if d % 4 == 1 else 4 * d
        seen[key] = (d, int(pari(f"ellrootno(ellinit(elltwist([0, 0, 0, 0, 1], {D})))")))
    print("   ", sorted(seen.values()))
    print("   all −1:", all(w == -1 for _, w in seen.values()), f"({len(seen)} classes)")
    print("   E^(−3) = y² = x³ − 27 is in the isogeny class of E, with an isogeny of degree 3:",
          pari("my(c = ellisomat(ellinit([0, 0, 0, 0, 1]))); e = elltwist([0, 0, 0, 0, 1], -3);"
               " [e[4], e[5]] == c[1][2][1] && c[2][1, 2] == 3"))

if __name__ == "__main__":
    cg, cw = part1_2()
    part3()
    part4(cg, cw)
    part5()
