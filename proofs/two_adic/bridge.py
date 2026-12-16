"""The BSD constant of the S-unit twists, from the local reduction data at the places over 2 and d.

For a field K = Q(√−d) of class number 1, a curve E/K with CM by O_K and a twist E_D, write V for the value of the law
(V_u(𝔫), U(𝔫), W(𝔫), Y_u(𝔫)). Where L(E_D/K, 1) ≠ 0, the BSD formula of Burungale and Flach gives

    V² = 4 ∏_v N(v)^(f_v/4 − δ_v/12) · |Ш| ∏_v c_v / |E_D(K)_tors|²

with f_v the conductor exponent, δ_v the valuation of the minimal discriminant and c_v the Tamagawa number. At the
primes 𝔭_i of 𝔫 the twist has type I0* with f = 2, δ = 6, so only the places over 2 and d enter the product, and
c_(𝔭_i) is 1 plus the number of roots mod 𝔭_i of the 2-division cubic. The data at v depend only on the class of D in
K_v*/K_v*², as E_(Dx²) ≅ E_D. For every unit u and parity of k₃ the script runs D = u y over every class that
y = w π_𝔫 can take at the places over 2 and d, reads (f_v, Kodaira type, c_v, δ_v) from PARI's Tate algorithm,
and prints the constant c with v₂(V) = c + (the 𝔭_i part) + v₂|Ш|/2. It asserts that c is the same at every class
and equals the law's.

usage: uv run -q --with cypari2 python proofs/two_adic/bridge.py
"""

import itertools
from fractions import Fraction

import cypari2

pari = cypari2.Pari()
pari.allocatemem(800 * 10**6)

INERT = {11: [0, -1, 1, -7, 10], 19: [0, 0, 1, -38, 90], 43: [0, 0, 1, -860, 9707],
         67: [0, 0, 1, -7370, 243528], 163: [0, 0, 1, -2174420, 1234136692]}

# f_u of (123) by unit and parity (even, odd); units as products of −1, z₇, z̄₇, √−7
F123 = {"1": (0, -1), "-1": (2, 1), "2": (2, 1), "-2": (2, 1), "s": (0, 1), "-s": (0, 1), "z": (2, 1), "zb": (2, 1),
        "-z": (1, 0), "-zb": (1, 0), "z*s": (1, 2), "-zb*s": (1, 2), "-z*s": (0, 1), "zb*s": (0, 1),
        "2*s": (1, 2), "-2*s": (1, 2)}


def v2(n):
    return (n & -n).bit_length() - 1


def setup(pol, curve):
    """K = nfinit(pol) in t, and loc(D, P) = [f, Kodaira, c, δ] of the curve curve(D) at P"""
    pari(f"K = nfinit({pol});")
    pari("crt(L) = my(M = matrix(#L, 2)); for(i = 1, #L, M[i, 1] = L[i][1]; M[i, 2] = L[i][2]); "
         "nfbasistoalg(K, idealchinese(K, M, vector(#L, i, L[i][3])))")
    pari(f"loc(D, P) = my(E = ellinit({curve}, K), r = elllocalred(E, P)); "
         "[r[1], r[2], r[4], idealval(K, E.disc, P) - 12*nfeltval(K, r[3][1], P)]")


def element(targets, dtarget, s, v):
    """y = s^v y0 with y ≡ c mod P^e for each (P, e, c) in targets, at places where s is a unit, and y0 ≡ r mod Pd
    for dtarget = (Pd, r)"""
    tg = []
    for P, e, c in targets:
        t = pari(f"nfbasistoalg(K, nfeltdiv(K, {c}, ({s})^{v}))")
        den = int(pari(f"denominator(content(nfalgtobasis(K, {t})))"))
        n = int(pari(f"idealnorm(K, idealpow(K, {P}, {e}))"))
        tg.append(f"[{P}, {e}, ({t}) * {den * pow(den, -1, n)}]")     # den is prime to P
    tg.append(f"[{dtarget[0]}, 1, {dtarget[1]}]")
    y = pari(f"crt([{', '.join(tg)}]) * ({s})^{v}")
    for P, e, c in targets:
        assert pari(f"({y}) == ({c}) || idealval(K, ({y}) - ({c}), {P}) >= {e}"), (P, c)
    return y


def table(name, unit, classes, places, const):
    """the local data and the constant at every class; asserts the constant does not depend on the class"""
    rows, cs = set(), set()
    for y in classes:
        D = pari(f"({unit}) * ({y})")
        data = tuple(tuple(int(x) for x in pari(f"loc({D}, {P})")) for P in places)
        rows.add(data)
        cs.add(const(data))
    assert len(cs) == 1, (name, rows, cs)
    return rows, cs.pop()


def tam(data):
    return sum(v2(c) for f, kod, c, dl in data)


def field7():
    setup("t^2 - t + 2", "[0, 21*D, 0, 112*D^2, 0]")
    pari("P2 = idealprimedec(K, 2); pz = if(nfeltval(K, t, P2[1]) == 1, P2[1], P2[2]); "
         "pzb = if(nfeltval(K, t, P2[1]) == 1, P2[2], P2[1]); P7 = idealprimedec(K, 7)[1];")
    gens = [("-1", "(-1)"), ("z", "(t)"), ("zb", "(1 - t)"), ("s", "(2*t - 1)")]
    out = []
    for bits in itertools.product((0, 1), repeat=4):
        name = "*".join(n for b, (n, g) in zip(bits, gens) if b) or "1"
        unit = "*".join(g for b, (n, g) in zip(bits, gens) if b) or "1"
        key = name.replace("z*zb", "2").replace("-1*", "-")
        for odd in (0, 1):
            # y ≡ 1 mod 4 at both places over 2, of valuation odd at √−7, any residue there
            cls = [element([("pz", 3, c1), ("pzb", 3, c2)], ("P7", r), "2*t - 1", odd)
                   for c1, c2, r in itertools.product((1, 5), (1, 5), (1, 3))]
            # with 4^k at the 𝔭_i and |E_D(K)_tors| = 4: v₂(V) = k + (A₂ + Σ v₂ c_v − 2)/2
            rows, c = table(name, unit, cls, ("pz", "pzb", "P7"),
                            lambda dt: Fraction(sum(Fraction(f, 4) - Fraction(dl, 12) for f, kod, c, dl in dt[:2])
                                                + tam(dt) - 2, 2))
            want = F123[key][odd]
            assert c == want, (name, odd, c, want)
            out.append(f"(123) d = 7, u = {key}, k₃ {'odd' if odd else 'even'}: f_u = {c}, as in the law, at all "
                       f"{len(cls)} classes; data (f, Kodaira, c, δ) at z₇, z̄₇, √−7: {sorted(rows)}")
    return out


def field_inert(d):
    a1, a2, a3, a4, a6 = INERT[d]
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    setup(f"t^2 - t + {(d + 1) // 4}", f"[0, {b2}*D, 0, {8 * b4}*D^2, {16 * b6}*D^3]")
    pari(f"P2 = idealprimedec(K, 2)[1]; Pd = idealprimedec(K, {d})[1];")
    assert int(pari("#idealprimedec(K, 2)")) == 1
    nonsq = next(x for x in range(2, d) if pow(x, (d - 1) // 2, d) == d - 1)
    out = []
    for a, b, sg in itertools.product((0, 1), (0, 1), (1, -1)):
        name = ("-" if sg < 0 else "") + ("2" if a else "") + ("s" if b else "") or "1"
        name = {"": "1", "-": "-1"}.get(name, name)
        unit = f"({sg})*2^{a}*(2*t - 1)^{b}"
        for odd in (0, 1):
            # y ≡ π_𝔫^(−2) mod 4 is 1 or 1 + 4ω mod squares at 2; valuation odd at √−d, any residue
            cls = [element([("P2", 3, c2)], ("Pd", r), "2*t - 1", odd)
                   for c2, r in itertools.product(("1", "1 + 4*t"), (1, nonsq))]
            # no torsion, 4^n at the three-root 𝔭_i: v₂(V) = n + 1 + (f₂/2 − δ₂/6 + Σ v₂ c_v)/2
            rows, c = table(name, unit, cls, ("P2", "Pd"),
                            lambda dt: 1 + Fraction(Fraction(dt[0][0], 2) - Fraction(dt[0][3], 6) + tam(dt), 2))
            want = 1 + a + (odd == b)
            assert c == want, (d, name, odd, c, want)
            out.append(f"(125) d = {d}, u = {name}, k₃ {'odd' if odd else 'even'}: constant {c} = 1 + a + [k₃ ≡ b], "
                       f"at all {len(cls)} classes; data at 2, √−d: {sorted(rows)}")
    return out


# f_u of (124) by unit and parity (even, odd), from (111)–(115) and (124); s = √−3
F124 = {"1": (1, -1), "-1": (2, 0), "s": (0, 2), "-s": (0, 2), "2": (4, 2), "-2": (4, 2), "2*s": (2, 4),
        "-2*s": (2, 4)}


def field3():
    setup("t^2 - t + 1", "[0, 0, 0, 0, D^3]")
    pari("P2 = idealprimedec(K, 2)[1]; P3 = idealprimedec(K, 3)[1];")
    out = []
    for a, b, sg in itertools.product((0, 1), (0, 1), (1, -1)):
        name = ("-" if sg < 0 else "") + "*".join(x for x, y in (("2", a), ("s", b)) if y)
        name = {"": "1", "-": "-1"}.get(name, name)
        unit = f"({sg})*2^{a}*(2*t - 1)^{b}"
        for odd in (0, 1):
            # y = w π_𝔫 ≡ 1 mod 4 is 1 or 1 + 4ω mod squares at 2; valuation odd at √−3, residue ±1
            cls = [element([("P2", 3, c2)], ("P3", r), "2*t - 1", odd)
                   for c2, r in itertools.product(("1", "1 + 4*t"), (1, -1))]
            # 4^k at the 𝔭_i, |E_D(K)_tors| = 4, Y = 2^(2/3) V²: v₂(Y) = 2k + 2/3 − 2 + f₂/2 − δ₂/6 + Σ v₂ c_v
            rows, c = table(name, unit, cls, ("P2", "P3"),
                            lambda dt: Fraction(2, 3) - 2 + Fraction(dt[0][0], 2) - Fraction(dt[0][3], 6) + tam(dt))
            want = F124[name][odd]
            assert c == want, (name, odd, c, want)
            out.append(f"(124) d = 3, u = {name}, k₃ {'odd' if odd else 'even'}: f_u = {c}, as in the law, at all "
                       f"{len(cls)} classes; data at 2, √−3: {sorted(rows)}")
    return out


# (c, t) of V_u and f_u of (121) over Q(i), by unit and parity of k₅ (even, odd)
F121 = {"1": ((3, 3, 1), (3, 1, 0)), "i": ((4, 0, 0), (4, 0, 0)), "1+i": ((5, 2, 1), (5, 2, 1)),
        "1-i": ((5, 2, 1), (5, 2, 1))}


def fieldi():
    setup("t^2 + 1", "[0, 0, 0, -D^2, 0]")
    pari("P2 = idealprimedec(K, 2)[1];")
    # the Hilbert pairing at 1 + i is trivial on 1 + (1 + i)³O, whose classes mod squares are 1 + (1 + i)³ a
    reps = [f"1 + (1 + t)^3 * ({a})" for a in ("0", "1", "t", "1 + t")]
    assert all(int(pari(f"nfhilbert(K, {x}, {y}, P2)")) == 1 for x in reps for y in reps)
    out = ["(121) d = 1: (α, β) = 1 at 1 + i for α, β ≡ 1 mod (1 + i)³, at all 16 pairs of classes"]
    for name, unit in (("1", "1"), ("i", "t"), ("1+i", "1 + t"), ("1-i", "1 - t")):
        for odd in (0, 1):
            # y = π_𝔫 = 1 + (1 + i)³ a, with a odd at 1 + i exactly where k₅ is odd
            cls = [pari(f"1 + (1 + t)^3 * ({a})") for a in (("1", "t") if odd else ("0", "1 + t"))]
            c2, t2, want = F121[name][odd]

            def const(dt, t2=t2, c2=c2):
                assert dt[0][0] == 2 * c2, (name, dt)                   # the conductor of φ_u at 1 + i
                # 4^k at the 𝔭_i, |E_D(K)_tors| = 4, V_u = 2^(t/4) V: v₂(V_u) = k + (t/2 − 2 + f/4 − δ/12 + v₂ c)/2
                return Fraction(Fraction(t2, 2) - 2 + Fraction(dt[0][0], 4) - Fraction(dt[0][3], 12) + tam(dt), 2)
            rows, c = table(name, unit, cls, ("P2",), const)
            assert c == want, (name, odd, c, want)
            out.append(f"(121) d = 1, u = {name}, k₅ {'odd' if odd else 'even'}: f_u = {c}, as in the law, at all "
                       f"{len(cls)} classes; data at 1 + i: {sorted(rows)}")
    return out


# δ of (77)–(80) by unit and parity of k₃ (even, odd), at d = 2; s = √−2
F77 = {"1": (1, 0), "-1": (1, 0), "s": (0, 1), "-s": (0, 1)}


def epsilon2():
    """ε_E of y² = x³ + x² − 3x + 1 over Q(√−2) on (O/4√−2)*, from a_p = ε_E(λ) Tr λ at the split p < 3000"""
    E0 = pari.ellinit([0, 1, 0, -3, 1])
    eps = {}
    for p in pari.primes(3000)[2:]:
        p = int(p)
        if p % 8 in (1, 3):
            a, b = (int(x) for x in pari(f"qfbsolve(Qfb(1, 0, 2), {p})"))
            ap = int(pari.ellap(E0, p))
            for s, sb in itertools.product((1, -1), (1, -1)):
                key, v = (s * a % 8, s * sb * b % 4), (1 if ap == 2 * s * a else -1)
                assert eps.get(key, v) == v
                eps[key] = v
    assert len(eps) == 16 and eps[7, 0] == -1
    return eps


def field2():
    eps = epsilon2()
    setup("t^2 + 2", "[0, D, 0, -3*D^2, D^3]")
    pari("P2 = idealprimedec(K, 2)[1];")
    odd = sorted(eps)
    reps = [f"({a} + {b}*t)*t^{e}" for a in range(1, 8, 2) for b in range(4) for e in (0, 1)]
    out = []
    for name, unit in (("1", "1"), ("-1", "-1"), ("s", "t"), ("-s", "-t")):
        for k3 in (0, 1):
            # D = u y, y = x π_𝔫 with x a 2-unit: the twist by y is ε_E^k₃ (·/𝔫), so (y, β)₂ = ε_E(β)^k₃ at odd β
            want = tuple(eps[c] if k3 else 1 for c in odd)
            cls = [y for y in reps if tuple(int(pari(f"nfhilbert(K, {y}, {a} + {b}*t, P2)")) for a, b in odd) == want]
            # |E_D(K)_tors| = 2, c = 4 at p_i ≡ 1 and 2 at p_i ≡ 3 mod 8, V_u = V/√2:
            # v₂(V_u) = k₁ + ⌊k₃/2⌋ + [k₃ odd]/2 + (f/4 − δ/12 + v₂ c − 1)/2
            rows, c = table(name, unit, cls, ("P2",),
                            lambda dt, k3=k3: Fraction(k3, 2)
                            + Fraction(Fraction(dt[0][0], 4) - Fraction(dt[0][3], 12) + tam(dt) - 1, 2))
            want = F77[name][k3]
            assert c == want, (name, k3, c, want)
            out.append(f"(77)–(80) d = 2, u = {name}, k₃ {'odd' if k3 else 'even'}: δ = {c}, as in the laws, at all "
                       f"{len(cls) // 2} classes; data at √−2: {sorted(rows)}")
    return out


def chowla_selberg():
    """Ω of (52) against 7^(1/4) |η(z₇)|², so that H(p) = U(p)"""
    r = pari("my(z = (1 + sqrt(-7))/2); gamma(1/7)*gamma(2/7)*gamma(4/7)/(4*Pi^2) / (7^(1/4)*abs(eta(z, 1))^2) - 1")
    assert abs(float(r)) < 1e-30
    return f"(52) Γ(1/7)Γ(2/7)Γ(4/7)/(4π²) = 7^(1/4) |η(z₇)|² to {int(-pari(f'log(abs({r}) + 1e-60)/log(10)'))} digits"


def main():
    print(chowla_selberg())
    for line in field7():
        print(line)
    for d in INERT:
        for line in field_inert(d):
            print(line)
    for line in field3() + fieldi() + field2():
        print(line)


if __name__ == "__main__":
    main()
