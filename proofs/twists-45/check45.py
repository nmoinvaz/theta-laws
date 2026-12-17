"""Finite checks for the proof of (45) in proofs/twists-45.md.

1. Dombrowsky's four ternary forms: level 196 and determinant 2744 each; θ_Q by qfrep against a direct count;
   θ_Q · θ = θ of the quaternary form Q ⊥ x², so θ_Q is the element of M_3/2(196, (28/·)) that matches its
   coefficients, checked to past the Sturm bound 56 of M_2(196).
2. Θ_s = (θ_Q4 − θ_Q7)/2 and Θ_i = (θ_Q12 − θ_Q13)/2 are cusp forms with T(9) Θ = 0, by PARI's Hecke matrix and
   by the coefficients to the Sturm bound 42; the unary theta series h = Σ (−7/m) m q^(m²) has T(9) h = −4 h.
3. The weight-2 newforms of level dividing 98, with a₃.
4. L(E, 1) = π Ω / √7 with Ω = Γ(1/7) Γ(2/7) Γ(4/7) / (4π²), and r₀ = L(E, 1) / Ω⁺ by modular symbols.
5. At one squarefree d in each class (d mod 8 or d/2 mod 8, (d/7)) of positive d prime to 7: r = L(E^(d), 1) √D / Ω⁺
   exactly by modular symbols, D the discriminant of Q(√d), and κ = Λ(d) / Θ(d)² with Λ(d) = √(7d) L(E^(d), 1)/(2πΩ).
   (45) is κ = (3 − (d/7))/2 on the classes of d = p and d = 2p with p ≡ 3 mod 4. The square of (51), read through
   the L-value of sqrt-7.md, is κ = 2 (3 + (d/7)) / k² on the classes of d ≡ 1 mod 4.
6. Ω⁻ of E^(−4) and E^(−8) against Ω⁺ of E, through Birch's formula at D = −3, and Ω⁺ of E^(8).

usage: uv run -q --with cypari2 python proofs/twists-45/check45.py
"""
import math
from fractions import Fraction as Fr

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(60)

FORMS = {"Q4": [[56, 0, 14], [0, 2, 0], [14, 0, 28]], "Q7": [[98, 0, 0], [0, 4, 2], [0, 2, 8]],
         "Q12": [[24, 2, 10], [2, 6, 2], [10, 2, 24]], "Q13": [[34, 2, -2], [2, 10, 4], [-2, 4, 10]]}
E = "[1, -1, 0, -2, -1]"                                               # 49a1: y² + xy = x³ − x² − 2x − 1


def gp_mat(a):
    return "[" + ";".join(",".join(str(x) for x in row) for row in a) + "]"


def count(a, top):
    """r(n) = #{v ∈ Z³ : vᵀ a v / 2 = n} for n ≤ top, by brute force"""
    lam = min(float(x) for x in pari(f"qfjacobi(1.0 * {gp_mat(a)})[1]"))
    box = math.isqrt(int(2 * top / lam)) + 1
    r = [0] * (top + 1)
    for x in range(-box, box + 1):
        for y in range(-box, box + 1):
            for z in range(-box, box + 1):
                v = (x, y, z)
                n = sum(a[i][j] * v[i] * v[j] for i in range(3) for j in range(3)) // 2
                if n <= top:
                    r[n] += 1
    return r


def squarefree(n):
    return n > 0 and all(n % (p * p) for p in range(2, math.isqrt(n) + 1))


def kron(a, n):
    return int(pari.kronecker(a, n))


def part1(top=400):
    pari("M = mfinit([196, 3/2, 28]); T = mfTheta();")
    pari("blk(a) = my(m = matrix(4, 4)); for(i = 1, 3, for(j = 1, 3, m[i, j] = a[i, j])); m[4, 4] = 2; m;")
    pari("lev(a) = my(b = a^-1, N = 1); while(denominator(N * b) > 1"
         " || #select(x -> x % 2, vector(3, i, N * b[i, i])), N++); N;")
    print("1. dim M_3/2(196, (28/·)) =", pari("mfdim(M)"))
    coef = {}
    for name, a in FORMS.items():
        g = gp_mat(a)
        cf = [1] + [2 * int(c) for c in pari(f"Vec(qfrep({g}, {top}, 1))")]
        direct = count(a, top)
        pari(f"cf = {cf}; v = mftobasis(M, cf, 1); G{name} = mflinear(M, v);"
             f" F = mffromqf(blk({g}))[2]; P = mfmul(G{name}, T);")
        same = pari(f"mfcoefs(G{name}, {top}) == cf")
        prod = pari("mfcoefs(P, 120) == mfcoefs(F, 120)")
        print(f"   {name}: level {pari(f'lev({g})')}, det {pari(f'matdet({g})')}, "
              f"qfrep = direct count: {cf == direct}; "
              f"in M: {pari('v != 0')}, matches to q^{top}: {same}; θ_Q θ params {pari('mfparams(P)[1..3]')}, "
              f"θ_(Q ⊥ x²) params {pari('mfparams(F)[1..3]')}, equal to q^120: {prod}")
        coef[name] = cf
    return coef


def part2(coef, top=400):
    pari("S = mfinit([196, 3/2, 28], 1); H9 = mfheckemat(S, 9);"
         " Ts = mflinear([GQ4, GQ7], [1/2, -1/2]); Ti = mflinear([GQ12, GQ13], [1/2, -1/2]);"
         " vs = mftobasis(S, Ts, 1); vi = mftobasis(S, Ti, 1);")
    print("2. dim S_3/2(196, (28/·)) =", pari("mfdim(S)"), "; minpoly of T(9):", pari("factor(minpoly(H9))[, 1]~"))
    print("   Θ_s, Θ_i in S:", pari("vs != 0 && vi != 0"), "; T(9) Θ_s = 0:", pari("H9 * vs == 0"),
          "; T(9) Θ_i = 0:", pari("H9 * vi == 0"))
    ths = [(x - y) // 2 for x, y in zip(coef["Q4"], coef["Q7"])]
    thi = [(x - y) // 2 for x, y in zip(coef["Q12"], coef["Q13"])]
    B = 42                                                              # (3/2)/12 · [SL₂ : Γ₀(196)] = 42

    def t9(a, n):                                                       # χ(3) = (28/3) = 1
        return a[9 * n] + kron(-n, 3) * a[n] + (3 * a[n // 9] if n % 9 == 0 else 0)
    zero = all(t9(ths, n) == 0 and t9(thi, n) == 0 for n in range(B + 1))
    print(f"   T(9) Θ = 0 from the coefficients, n ≤ {B}:", zero)
    h = [0] * (top + 1)
    for m in range(1, math.isqrt(top) + 1):
        h[m * m] = kron(-7, m) * m
    pari(f"vh = mftobasis(S, {h}, 1);")
    print("   h = Σ (−7/m) m q^(m²) in S:", pari("vh != 0"), "; T(9) h = −4 h:", pari("H9 * vh == -4 * vh"),
          f"and from the coefficients, n ≤ {B}:", all(t9(h, n) == -4 * h[n] for n in range(B + 1)))
    return ths, thi


def part3():
    rows = []
    for M in [int(m) for m in pari("divisors(98)")]:
        for f in pari(f"mf = mfinit([{M}, 2], 0); apply(F -> mfcoefs(F, 3), mfeigenbasis(mf))"):
            rows.append((M, str(f[3]).replace("Mod(", "").replace(")", "")))
    print("3. weight-2 newforms of level dividing 98, (level, a₃):", rows)


def lvalue(d):
    """r = L(E^(d), 1) √D / Ω⁺ exactly by modular symbols, D the discriminant of Q(√d), d > 0"""
    D = d if d % 4 == 1 else 4 * d
    r = pari(f"sum(a = 0, {D} - 1, kronecker({D}, a) * mseval(Mms, xs, [oo, a / {D}]))")
    num = pari(f"lfun(ellinit(elltwist({E}, {D})), 1) * sqrt({D}) / ellinit({E}).omega[1]")
    return Fr(str(r)), float(abs(num - r))


def part4():
    pari(f"[Mms, xs] = msfromell(ellinit({E}), 1);")
    om = pari("gamma(1/7) * gamma(2/7) * gamma(4/7) / (4 * Pi^2)")
    gap = pari(f"lfun(ellinit({E}), 1) - Pi * {om} / sqrt(7)")
    r0 = Fr(str(pari("mseval(Mms, xs, [oo, 0])")))
    err = float(abs(pari(f"lfun(ellinit({E}), 1) / ellinit({E}).omega[1]") - pari(str(r0).replace("/", "./"))))
    print("4. L(E, 1) − π Ω/√7 =", gap, "; r₀ = L(E, 1)/Ω⁺ =", r0, f"(lfun − r₀: {err:.1e})")
    return r0


def part5(r0, ths, thi):
    print("5. Λ(d) = √(7d) L(E^(d), 1) / (2πΩ) = r √(d/D) / (2 r₀) and κ = Λ(d) / Θ(d)² on each class,")
    print("   Θ = Θ_s at (d/7) = 1 and Θ_i at (d/7) = −1")
    classes = {}
    for d in range(1, 400):
        if not squarefree(d) or d % 7 == 0:
            continue
        th = ths if kron(d, 7) == 1 else thi
        key = (d % 2 == 0, (d if d % 2 else d // 2) % 8, kron(d, 7))
        if key in classes or th[d] == 0:
            continue
        r, err = lvalue(d)
        if r == 0:
            continue
        classes[key] = (d, th[d], r, err)
    for key in sorted(classes):
        d, t, r, err = classes[key]
        lam = r / (2 * r0) if d % 4 == 1 else r / (4 * r0)
        kappa = lam / (t * t)
        if key[1] % 4 == 3:
            want = Fr(3 - key[2], 2)
            law = f"(45): (3 − (d/7))/2 = {want}, {kappa == want}"
        elif not key[0]:
            k = Fr((3 + key[2]) * (3 - kron(2, d)), 2)
            want = 2 * (3 + key[2]) / (k * k)
            law = f"(51) squared: k = {k}, 2 (3 + (d/7)) / k² = {want}, {kappa == want}"
        else:
            law = "no law"
        kind = f"d/2 ≡ {key[1]} mod 8" if key[0] else f"d ≡ {key[1]} mod 8"
        print(f"   {kind}, (d/7) = {key[2]:2d}: d = {d}, Θ(d) = {t}, r = {r}, Λ = {lam}, κ = {kappa}; {law}; "
              f"lfun − r: {err:.1e}")
    print(f"   {len(classes)} classes")


def part6():
    print("6. periods of E₄ = E^(−4) and E₈ = E^(−8): r = L(E_j^(−3), 1) √3 / Ω⁻(E_j) by modular symbols, with")
    print("   E₄^(−3) = E^(3) and E₈^(−3) = E^(6), whose L √D / Ω⁺(E) is 4 in part 5")
    for j, (D, d) in {4: (-4, 3), 8: (-8, 6)}.items():
        pari(f"e = ellinit(elltwist({E}, {D})); [Mj, xj] = msfromell(e, -1);")
        r = Fr(str(pari("sum(a = 0, 2, kronecker(-3, a) * mseval(Mj, xj, [oo, a / 3]))")))
        num = pari(f"lfun(ellinit(elltwist({E}, {4 * d})), 1) * sqrt(3) / (-2 * imag(e.omega[2]))")
        ratio = Fr(2) / r
        per = pari(f"(-2 * imag(e.omega[2])) / ellinit({E}).omega[1]{' * sqrt(2)' if j == 8 else ''}")
        err = float(abs(num - pari(str(r))))
        print(f"   E_{j}: conductor {pari('ellglobalred(e)[1]')}, r = {r} (lfun − r: {err:.1e}); "
              f"Ω⁻(E_{j}) = {ratio} Ω⁺(E){' / √2' if j == 8 else ''}; PARI's periods give {per}")
    pari(f"e = ellinit(elltwist({E}, 8)); [Mj, xj] = msfromell(e, 1);")
    r = Fr(str(pari("mseval(Mj, xj, [oo, 0])")))
    per = pari(f"e.omega[1] / ellinit({E}).omega[1] * sqrt(2)")
    print(f"   E^(8): conductor {pari('ellglobalred(e)[1]')}, L(E^(8), 1)/Ω⁺(E^(8)) = {r}; with L(E^(8), 1) = Ω⁺(E)/√2 "
          f"from part 5 at d = 2, Ω⁺(E^(8)) = {Fr(1) / r} Ω⁺(E) / √2; PARI's periods give {per}")


if __name__ == "__main__":
    coef = part1()
    ths, thi = part2(coef)
    part3()
    r0 = part4()
    part5(r0, ths, thi)
    part6()
