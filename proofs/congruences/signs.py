"""Finite checks for the congruences at split p: periods, the character of E, and the 2-adic identities.

K = Q(√−d), d = 2, 7, 11, 19, 43, 67, 163, O = Z[z] with z = z_d = (1 + √−d)/2, or z = √−2 at d = 2, and E the curve
of (53) and (55). Part A finds c_E with Λ_E = c_E O, the root of unity ζ_E = c_E/|c_E| and r⁴ for
r = π Ω/|c_E|, Ω = |η(z_d)|², times √2 at d = 2. Part B identifies the character χ_E of ψ_E((β)) = χ_E(β) β. Part C
runs over the unit classes x mod 8, or mod 4√−2 at d = 2, which hold every generator of a split prime, and checks the
identities that the proofs reduce the laws to:

    (53), (55)   Π_(v|2) e_v(η) = −i ζ_E²  at d ≥ 7,  e_(√−2)(η) = i χ_E(x) ζ_E²  at d = 2,    for N x ≡ 3 mod 4
    (58)         Π_(v|2) e_v(η) (√−d, x)_v = (2/d) ζ_E²,                                          for N x ≡ 1 mod 4
    (62), (63)   μ(x) = −ζ_E² Π_(v|2) (√−d, x)_v  at d ≥ 7,  μ(x) = −ζ_E² χ_E(x) (√−2, x)_(√−2)  at d = 2

with η = (x, ·)_v the quadratic character of K(√x) at v and e_v its local constant's phase, in Tate's normalization
of Proposition T. Gauss sums are exact in Q(ζ_(2^m)). Part D lists the split primes below a bound where an Euler
factor of Theorem C vanishes mod p.
"""

import cmath
import math

D_LIST = (2, 7, 11, 19, 43, 67, 163)
CURVES = {
    2: [0, 1, 0, -3, 1],
    7: [1, -1, 0, -2, -1],
    11: [0, -1, 1, -7, 10],
    19: [0, 0, 1, -38, 90],
    43: [0, 0, 1, -860, 9707],
    67: [0, 0, 1, -7370, 243528],
    163: [0, 0, 1, -2174420, 1234136692],
}


def isprime(n):
    return n > 1 and all(n % q for q in range(2, math.isqrt(n) + 1))


class Field:
    def __init__(self, pari, d):
        self.pari, self.d = pari, d
        self.c = 2 if d == 2 else (d + 1) // 4                         # z² = −2 or z² = z − c
        pari(f"nf = nfinit({'y^2 + 2' if d == 2 else f'y^2 - y + {self.c}'})")
        self.pr2 = list(pari("idealprimedec(nf, 2)"))
        self.hil = pari("(a, b, pr) -> nfhilbert(nf, a, b, pr)")
        self.sd = (0, 1) if d == 2 else (-1, 2)                            # √−d

    def mul(self, a, b):
        if self.d == 2:
            return a[0] * b[0] - 2 * a[1] * b[1], a[0] * b[1] + a[1] * b[0]
        return a[0] * b[0] - self.c * a[1] * b[1], a[0] * b[1] + a[1] * b[0] + a[1] * b[1]

    def pw(self, a, e):
        r = (1, 0)
        for _ in range(e):
            r = self.mul(r, a)
        return r

    def norm(self, a):
        return a[0] ** 2 + 2 * a[1] ** 2 if self.d == 2 else a[0] ** 2 + a[0] * a[1] + self.c * a[1] ** 2

    def tr(self, a):
        return 2 * a[0] if self.d == 2 else 2 * a[0] + a[1]

    def bar(self, a):
        return (a[0], -a[1]) if self.d == 2 else (a[0] + a[1], -a[1])

    def g(self, a):
        return self.pari(f"{a[0]} + ({a[1]})*y")

    def cx(self, a):
        z = 1j * math.sqrt(2) if self.d == 2 else (1 + 1j * math.sqrt(self.d)) / 2
        return a[0] + a[1] * z

    def h(self, a, b, pr):
        return int(self.hil(self.g(a), self.g(b), pr))

    def val(self, a, pr):
        return int(self.pari.nfeltval(self.pari("nf"), self.g(a), pr)) if a != (0, 0) else 99


def part_a(pari, F):
    """c_E, ζ_E², r⁴"""
    d = F.d
    pari.set_real_precision(60)
    E = pari.ellinit(CURVES[d])
    w1, w2 = (complex(x) for x in E.omega())
    best = min((abs(a * w1 + b * w2), a, b) for a in range(-6, 7) for b in range(-6, 7) if (a, b) != (0, 0))
    cE = best[1] * w1 + best[2] * w2
    zc = 1j * math.sqrt(2) if d == 2 else (1 + 1j * math.sqrt(d)) / 2
    # Λ_E = c_E O: ω₁/c_E and ω₂/c_E lie in O and form a basis of it
    co = []
    for w in (w1, w2):
        t = w / cE
        y1 = t.imag / zc.imag
        x1 = t.real - y1 * zc.real
        X, Y = round(x1), round(y1)
        assert abs(X - x1) < 1e-9 and abs(Y - y1) < 1e-9
        co.append((X, Y))
    assert abs(co[0][0] * co[1][1] - co[0][1] * co[1][0]) == 1
    zeta2 = (cE / abs(cE)) ** 2
    z2 = round(zeta2.real)
    assert abs(zeta2 - z2) < 1e-9 and z2 in (1, -1)
    z = zc
    q = cmath.exp(2j * math.pi * z)
    eta = cmath.exp(2j * math.pi * z / 24)
    for n in range(1, 60):
        eta *= 1 - q ** n
    om = abs(eta) ** 2 * (math.sqrt(2) if d == 2 else 1)
    r4 = (math.pi * om / abs(cE)) ** 4
    want = 2 if d == 2 else d / 16
    assert abs(r4 - want) < 1e-9
    return z2, r4


def quad_chars(F):
    """the characters χ: (O/M)^* → ±1 with χ(−1) = −1, M = 4√−2 at d = 2, as dicts on classes (A mod 8, B mod 4)"""
    els = [(a, b) for a in range(8) for b in range(4) if a % 2]

    def red(x):
        return x[0] % 8, x[1] % 4

    gens, span = [], {(1, 0): 1}
    for x in els:
        if x in span:
            continue
        gens.append(x)
        new = dict(span)
        for y in span:
            t = y
            for _ in range(8):
                t = red(F.mul(t, x))
                new.setdefault(t, 0)
        span = new
        # close the subgroup
        changed = True
        while changed:
            changed = False
            for y in list(span):
                for g in gens:
                    t = red(F.mul(y, g))
                    if t not in span:
                        span[t] = 0
                        changed = True
    assert len(span) == 16
    out = []
    for bits in range(2 ** len(gens)):
        chi = {(1, 0): 1}
        ok = True
        frontier = [(1, 0)]
        while frontier and ok:
            y = frontier.pop()
            for i, g in enumerate(gens):
                t = red(F.mul(y, g))
                v = chi[y] * (-1 if bits >> i & 1 else 1)
                if t in chi:
                    ok &= chi[t] == v
                else:
                    chi[t] = v
                    frontier.append(t)
        if ok and all(chi[red(F.mul(x, y))] == chi[x] * chi[y] for x in chi for y in chi):
            if chi[(7, 0)] == -1:
                out.append(chi)
    return out


def generator(F, p):
    R = 2 * math.isqrt(p) + 4
    for b in range(1, R):
        for a in range(-R, R):
            if F.norm((a, b)) == p:
                return a, b


def part_b(pari, F):
    """χ_E: at d ≥ 7 the Legendre symbol mod √−d, checked against a_p; at d = 2 the one character mod 4√−2 that fits"""
    d = F.d
    E = pari.ellinit(CURVES[d])
    split = [p for p in range(3, 400) if isprime(p) and p != d and generator(F, p)]
    if d != 2:
        bad = 0
        for p in split:
            x = generator(F, p)
            leg = pow((x[0] + x[1] * (d + 1) // 2) % d, (d - 1) // 2, d)   # z ≡ 1/2 mod √−d
            leg = 1 if leg == 1 else -1
            bad += int(pari.ellap(E, p)) != leg * F.tr(x)
        return f"a_p = (π/√−d) Tr π at all {len(split) - bad} of {len(split)} split p < 400", None
    cands = quad_chars(F)
    fits = []
    for chi in cands:
        if all(int(pari.ellap(E, p)) == chi[(x[0] % 8, x[1] % 4)] * F.tr(x)
               for p in split for x in [generator(F, p)]):
            fits.append(chi)
    assert len(fits) == 1
    return (f"{len(cands)} quadratic characters of (O/4√−2)^* are odd; exactly one gives a_p = χ(π) Tr π at the "
            f"{len(split)} split p < 400"), fits[0]


def cyc(pari, m):
    return pari(f"polcyclo({m}, t)")


def local_phase(pari, F, x, pr, varpi, nv, mod):
    """the phase of ε(η, ψ_v) for η = (x, ·)_v, in Tate's normalization: η(c) τ/|τ|, c = ϖ^(a + n_v)"""
    units = [(a, b) for a in range(mod) for b in range(mod) if F.val((a, b), pr) == 0]
    a = 0
    while any(F.h(x, y, pr) != 1 for y in units if F.val((y[0] - 1, y[1]), pr) >= a):
        a += 1
    c = F.pw(varpi, a + nv)
    if a == 0:
        return F.h(x, c, pr), 0
    reps = []
    for y in units:                                                      # one y per class of (O/𝔭^a)^*
        if all(F.val((y[0] - s[0], y[1] - s[1]), pr) < a for s in reps):
            reps.append(y)
    m = F.norm(c)                                                        # Tr(y/c) = Tr(y c̄)/N c
    P = cyc(pari, m)
    tau = pari(0)
    for y in reps:
        t = F.tr(F.mul(y, F.bar(c))) % m
        tau += F.h(x, y, pr) * pari(f"Mod(t^{(-t) % m}, {P})")
    nrm = int(pari("(pr) -> pr.p^pr.f")(pr)) ** a
    assert len(reps) == nrm // int(pari("(pr) -> pr.p^pr.f")(pr)) * (int(pari("(pr) -> pr.p^pr.f")(pr)) - 1)
    assert pari.lift(tau * pari.subst(pari.lift(tau), "t", pari(f"t^{m - 1}"))) % P == nrm
    q = math.isqrt(nrm)
    if q * q == nrm:
        root = pari(f"Mod({q}, {P})")
    else:
        root = pari(f"Mod(t^{m // 8} + t^{7 * m // 8}, {P})") * math.isqrt(nrm // 2)
    for j, u in enumerate([1, f"t^{m // 4}", -1, f"-t^{m // 4}"]):
        if tau == pari(f"Mod({u}, {P})") * root:
            return F.h(x, c, pr) * [1, 1j, -1, -1j][j], a
    raise AssertionError("no phase")


def part_d(F, top_n2, top_n):
    """split p where some Euler factor 1 − ε(π) a^(−m) of Theorem C vanishes mod p, a = Tr π"""
    d = F.d
    n2, gen = [], []
    for p in range(5, max(top_n2, top_n)):
        if not isprime(p) or p == d:
            continue
        if d == 2:                                                       # p = A² + 2B², Tr π = 2A
            B = next((b for b in range(1, math.isqrt(p // 2) + 1) if math.isqrt(p - 2 * b * b) ** 2 == p - 2 * b * b),
                     None)
            if B is None:
                continue
            a = 2 * math.isqrt(p - 2 * B * B)
        else:                                                            # 4p = a² + d b², π = (a + b√−d)/2
            b = next((b for b in range(1, math.isqrt(4 * p // d) + 1)
                      if math.isqrt(4 * p - d * b * b) ** 2 == 4 * p - d * b * b), None)
            if b is None:
                continue
            a = math.isqrt(4 * p - d * b * b)
        k = (p + 1) // 2
        if p < top_n2 and p % 4 == 3 and (pow(a, k, p) - 1) % p == 0:
            n2.append(p)                                                 # (53), (55): ε = 1
        if p < top_n2 and p % 4 == 1 and d != 2:                         # (58): ε = χ_E
            eps = 1 if pow(a * (d + 1) // 2 % d, (d - 1) // 2, d) == 1 else -1
            if (pow(a, k, p) - eps) % p == 0:
                n2.append((p, "58"))
        if p >= top_n:
            continue
        for n in range(3, 49):
            if (p - 1) % n or n == p - 1:
                continue
            ks = [e * (p - 1) // n + 1 for e in range(1, n) if math.gcd(e, n) == 1]
            eps = 1
            if (p - 1) // n % 2 == 0:                                    # even χ: (63), with ε = χ_E
                if d == 2:
                    continue
                eps = 1 if pow(a * (d + 1) // 2 % d, (d - 1) // 2, d) == 1 else -1
            if any((pow(a, k, p) - eps) % p == 0 for k in ks):
                gen.append((p, n))
    return n2, gen


def main():
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    tally = {}
    for d in D_LIST:
        F = Field(pari, d)
        z2, r4 = part_a(pari, F)
        msg, chi2 = part_b(pari, F)
        print(f"d = {d}: Λ_E = c_E O with ζ_E² = {z2:+d}, r⁴ = {r4:.12f}; {msg}")
        n2, gen = part_d(F, 50000, 3000)
        print(f"  E_φ ≡ 0 mod p for n = 2 at the split p < 50,000 of (53), (55) and (58): {n2}")
        print(f"  some Euler factor ≡ 0 mod p at {len(gen)} (p, n) with 3 ≤ n ≤ 48, n < p − 1, p < 3,000: {gen}")
        if d == 2:
            pr = F.pr2[0]
            classes = [(a, b) for a in range(8) for b in range(4) if a % 2]
            ok55 = ok62 = n55 = n62 = 0
            ctl = [0, 0, 0]
            for x in classes:
                nx = F.norm(x) % 8
                if nx != 3:
                    continue                                             # split p ≡ 1 or 3 mod 8; the laws need 3
                e, a = local_phase(pari, F, x, pr, (0, 1), 3, 16)
                chi = chi2[(x[0] % 8, x[1] % 4)]
                n55 += 1
                ok55 += e == 1j * chi * z2
                ctl[0] += e == -1j * chi * z2
                ctl[1] += e == 1j * z2
                mu = 1 if x[1] % 4 == 1 else -1
                n62 += 1
                ok62 += mu == -z2 * chi * F.h((0, 1), x, pr)
                ctl[2] += mu == -z2 * chi
            print(f"  (55): e_√−2(η) = i χ_E(x) ζ_E² at {ok55} of {n55} classes; (62): μ(x) = −ζ_E² χ_E(x) "
                  f"(√−2, x)_√−2 at {ok62} of {n62}")
            print(f"  controls: −i for i at {ctl[0]}, without χ_E at {ctl[1]}; μ without the symbol at {ctl[2]}")
            tally[d] = (ok55, n55, 0, 0, ok62, n62)
            continue
        varpis = []
        for pr in F.pr2:
            if int(pari("(pr) -> pr.f")(pr)) == 2:
                varpis.append((2, 0))
            else:
                v = next((a, b) for b in range(-3, 4) for a in range(-3, 4) if F.norm((a, b)) == 2
                         and F.val((a, b), pr) == 1)
                varpis.append(v)
        classes = [(a, b) for a in range(8) for b in range(8) if F.norm((a, b)) % 2]
        ok53 = n53 = ok58 = n58 = ok62 = n62 = 0
        ctl = [0, 0, 0, 0]
        leg2 = 1 if d % 8 in (1, 7) else -1
        for x in classes:
            es, hs = 1, 1
            for pr, vp in zip(F.pr2, varpis):
                e, _ = local_phase(pari, F, x, pr, vp, 0, 8)
                es *= e
                hs *= F.h(F.sd, x, pr)
            x3 = F.pw(x, 3)
            x3 = (x3[0] % 4, x3[1] % 4)
            if F.norm(x) % 4 == 1:
                n58 += 1
                ok58 += abs(es * hs - leg2 * z2) < 1e-9
                ctl[1] += abs(es - leg2 * z2) < 1e-9
                s = {(1, 0): 1, (3, 0): -1}[x3]
                mu = -s * (1 if d % 8 == 7 else -1)
            else:
                n53 += 1
                ok53 += abs(es - (-1j) * z2) < 1e-9
                ctl[0] += abs(es - 1j * z2) < 1e-9
                s = {(3, 2): 1, (1, 2): -1}[x3]
                mu = s * (1 if d % 8 == 7 else -1)
            n62 += 1
            ok62 += mu == -z2 * hs
            ctl[2] += mu == -z2
            ctl[3] += mu == z2 * hs
        print(f"  (53): Π e_v(η) = −i ζ_E² at {ok53} of {n53} classes with N x ≡ 3 mod 4; (58): Π e_v(η) (√−d, x)_v = "
              f"(2/d) ζ_E² at {ok58} of {n58} with N x ≡ 1 mod 4; (62), (63): μ(x) = −ζ_E² Π (√−d, x)_v at {ok62} of "
              f"{n62}")
        print(f"  controls: +i for −i in (53) at {ctl[0]}, (58) without the symbols at {ctl[1]}; (62) without them at "
              f"{ctl[2]}, with +ζ_E² at {ctl[3]}")
        tally[d] = (ok53, n53, ok58, n58, ok62, n62)
    good = all(t[0] == t[1] and t[2] == t[3] and t[4] == t[5] for t in tally.values())
    print("all identities hold" if good else "SOME IDENTITY FAILS")


if __name__ == "__main__":
    main()
