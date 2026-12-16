"""The periods and Tamagawa numbers behind (126), (128) and (129).

1. The period lattice Λ of y² = x³ − x over Q(i), and of y² = x³ + 1 over Q(√−3), is z O_K for some z, and the
   real period Ω lies in it, so Ω(E)/Ω² = covol(Λ)/(covol(O_K) Ω²) = 1/N(Ω/z) is the reciprocal of an integer. The
   script prints it to 60 digits: 1 and 1/3.
2. At an odd primary π with v_π(D) = e ≤ 3, y² = x³ + Dx is minimal with Tamagawa number 2^t, t = 2 at e = 2 with
   D/π² a square mod π and t = 1 else. For π of residue characteristic ≥ 5 this is Tate's algorithm: types III, I0*
   and III* at v(Δ) = 3, 6, 9, with c = 1 + #roots of T³ + (D/π²)T at I0*, and −1 = i² a square. The script
   checks π = −3, residue characteristic 3, at every class of D/π^e mod 27, and π = −7, −11, −1 + 2i, 3 + 2i mod π
   as a control. A unit ≡ 1 mod π is a fourth power, and E_D ≅ E_(Dμ⁴), so the class of D/π^e mod π decides c.
3. BSD at sample D, as a control of the constants: |V_D|² |T|²/(2^k ∏ c_v) over Q(i), and 3|V_D|² |T|²/(N(u) ∏ c_v)
   over Q(√−3), is the analytic order of Ш, a square integer. The samples include every D = i^m (1 + i)^n and
   D = ω^k 2^a √−3^b with a, b ≤ 1, and D with a scaling u ≠ 1. At D = −1, E_D(K)_tors = Z/4 × Z/2.

usage: uv run -q --with cypari2 python proofs/two_adic/periods.py
"""

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari("default(realprecision, 60)")


def periods():
    out = []
    for name, ai, cov in (("y² = x³ − x over Q(i)", "[0, 0, 0, -1, 0]", "1"),
                          ("y² = x³ + 1 over Q(√−3)", "[0, 0, 0, 0, 1]", "sqrt(3)/2")):
        r = pari(f"my(E = ellinit({ai}), w = E.omega); abs(imag(w[1]*conj(w[2]))) / ({cov}) / w[1]^2")
        n = round(1 / float(r))
        assert abs(float(pari(f"{r} - 1/{n}"))) < 1e-55
        out.append(f"{name}: Ω(E)/Ω² = 1/{n} within 1e-55")
    return out


def tamagawa(p, pi, modulus):
    """c at π of y² = x³ + Dx for D = π^e w, w over the units mod π^modulus, against 2^t"""
    pari(f"K = nfinit(t^2 + 1); P = idealprimedec(K, {p})[1]; "
         f"P = if(nfeltval(K, {pi}, P) > 0, P, idealprimedec(K, {p})[2]);")
    q = int(pari("idealnorm(K, P)"))
    n = 0
    m = int(pari(f"idealnorm(K, idealpow(K, P, {modulus}))"))
    side = int(round(m ** 0.5)) if q == p * p else m
    reps = [(a, b) for a in range(side) for b in range(side if q == p * p else 1)]
    for e in (1, 2, 3):
        for a, b in reps:
            w = f"({a} + {b}*t)"
            if (a, b) == (0, 0) or int(pari(f"nfeltval(K, {w}, P)")) != 0:
                continue
            D = f"({pi})^{e} * {w}"
            r = pari(f"elllocalred(ellinit([0, 0, 0, {D}, 0], K), P)")
            sq = int(pari(f"issquare(nfmodpr(K, {w}, nfmodprinit(K, P)))")) if e == 2 else 0
            want = 4 if e == 2 and sq else 2
            assert int(r[3]) == want and int(r[2][0]) == 1, (p, pi, e, w, r)
            n += 1
    return f"π = {pi}: c = 2^t at all {n} cases with e = 1, 2, 3"


def bsd():
    pari("Ki = bnfinit(t^2 + 1); Kw = bnfinit(w^2 - w + 1); Oi = ellinit([0, 0, 0, -1, 0]).omega[1]; "
         "Ow = ellinit([0, 0, 0, 0, 1]).omega[1];")
    quartic = [f"t^{m} * (1 + t)^{n}" for m in range(4) for n in range(4)]
    quartic += ["2*t - 1", "t*(2*t - 1)", "(1 + t)*(2*t - 1)", "t*(2*t + 3)^2", "(1 + t)^3*(2*t + 3)^3"]
    sextic = [f"w^{k} * 2^{a} * (2*w - 1)^{b}" for k in range(6) for a in range(2) for b in range(2)]
    sextic += ["7*w", "-6*w + 30", "16*w - 80", "-48*w + 240"]
    rows = []
    qi = ("Ki", "t^2 + 1", "[0, 0, 0, {D}, 0]", "2^nfeltval(Ki, ch[1], idealprimedec(Ki, 2)[1])")
    qw = ("Kw", "w^2 - w + 1", "[0, 0, 0, 0, {D}]", "norm(Mod(ch[1], w^2 - w + 1))/3")
    for K, pol, ai, scale, D in [qi + (D,) for D in quartic] + [qw + (D,) for D in sextic]:
        e = 4 if K == "Ki" else 6
        r = pari(f"my(E = ellinit({ai.format(D=D)}, {K}), M = ellminimalmodel(E, &ch), T = elltors(E)); "
                 f"my(V2 = norm(Mod({D}, {pol}))^(1/{e}) * lfun(E, 1) / O{K[1]}^2); "
                 f"[V2 * T[1]^2 / ({scale} * ellglobalred(E)[3]), T[2], {scale}, bestappr(V2, 10^6), "
                 f"ellglobalred(E)[3]]")
        sha = round(float(r[0]))
        assert abs(float(r[0]) - sha) < 1e-20 and int(sha ** 0.5) ** 2 == sha, (D, r)
        rows.append((K, D, sha, r[1], r[2] * (3 if K == "Kw" else 1), r[3], r[4]))
    out = [f"BSD: Ш = {sum(1 for x in rows if x[2])} squares and {sum(1 for x in rows if not x[2])} zeros at "
           f"{len(rows)} sample D; N(u) = {sorted({int(x[4]) for x in rows})}"]
    out += [f"  D = {x[1]} over Q(i): E_D(K)_tors = {x[3]}, |V_D|² = {x[5]}, ∏ c_v = {x[6]}, 2^k = {x[4]}" for x in rows
            if x[0] == "Ki" and len(x[3]) == 2 and int(x[3][0]) == 4]
    return out


def main():
    for line in periods():
        print(line)
    print(tamagawa(3, "-3", 3))
    for p, pi in ((7, "-7"), (11, "-11"), (5, "-1 + 2*t"), (13, "3 + 2*t")):
        print(tamagawa(p, pi, 1) + " (control)")
    for line in bsd():
        print(line)


if __name__ == "__main__":
    main()
