"""Checks of the Jacobi-symbol laws that lean/ThetaLaws/Congruent takes as hypotheses, as they are stated there.

`Jacobi` in Congruent/Jacobi.lean collects seven laws of the symbol (a/n), n > 0 odd. If one were mistyped into a false
statement, every theorem resting on it would hold vacuously. This script defines (a/n) from Legendre symbols by
Euler's criterion and the prime factors of n, with no reciprocity, tests each formal statement over a range with
Lean's semantics (Int.emod, Nat.natAbs), and checks that a corrupted copy of each fails.

It then checks Shimura's multipliers as Law2.lean, Law3.lean and Law8.lean state them: laws (2) and (3), even, at
every primary x + yi with gcd(x, y) = 1 in a box, and both lines of law (8) at every primary q* = s + tω with
gcd(s, t) = 1 in a box. Then Law16.lean's matrix of Step 3 and constants of Step 6, and Law3Sym.lean's matrices
of law (3), odd and even, with their symbols.
"""

from math import gcd, isqrt

A, N, R = 60, 400, 40


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def legendre(a, p):
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def J(a, n):
    out = 1
    for p, k in factor(n).items():
        out *= legendre(a, p) ** k
    return out


ODD = range(1, N, 2)
INTS = range(-A, A + 1)


def law_mul(a, b, n):
    return J(a * b, n) == J(a, n) * J(b, n)


def law_mul_mod(a, m, n):
    return J(a, m * n) == J(a, m) * J(a, n)


def law_period(a, k, n):
    return J(a + k * n, n) == J(a, n)


def law_neg_one(n):
    return J(-1, n) == (1 if n % 4 == 1 else -1)


def law_two(n):
    return J(2, n) == (1 if n % 8 in (1, 7) else -1)


def law_recip(m, n):
    if gcd(m, n) != 1:
        return True
    return J(m, n) * J(n, m) == (-1 if m % 4 == 3 and n % 4 == 3 else 1)


def law_sign(a, n):
    return gcd(abs(a), n) != 1 or J(a, n) in (1, -1)


def bad_two(n):
    return J(2, n) == (1 if n % 8 in (1, 3) else -1)


def bad_recip(m, n):
    if gcd(m, n) != 1:
        return True
    return J(m, n) * J(n, m) == (-1 if m % 4 == 3 or n % 4 == 3 else 1)


def bad_neg_one(n):
    return J(-1, n) == (1 if n % 8 == 1 else -1)


def bad_period(a, k, n):
    return J(a + k * (n + 2), n) == J(a, n)


def bad_mul_mod(a, m, n):
    return J(a, m * n) == J(a, m)


def bad_mul(a, b, n):
    return J(a + b, n) == J(a, n) * J(b, n)


def bad_sign(a, n):
    return J(a, n) in (1, -1)


def count(pred, cases):
    tot = ok = 0
    for c in cases:
        tot += 1
        ok += bool(pred(*c))
    return ok, tot


def main():
    small = range(1, 120, 2)
    cases = {
        "mul": (law_mul, bad_mul, [(a, b, n) for a in range(-20, 21) for b in range(-20, 21) for n in small]),
        "mul_mod": (law_mul_mod, bad_mul_mod, [(a, m, n) for a in range(-20, 21) for m in ODD[:30] for n in ODD[:30]]),
        "period": (law_period, bad_period, [(a, k, n) for a in range(-20, 21) for k in range(-3, 4) for n in small]),
        "neg_one": (law_neg_one, bad_neg_one, [(n,) for n in ODD]),
        "two": (law_two, bad_two, [(n,) for n in ODD]),
        "recip": (law_recip, bad_recip, [(m, n) for m in ODD for n in ODD]),
        "sign": (law_sign, bad_sign, [(a, n) for a in INTS for n in ODD]),
    }
    print("Part 1. The laws of `Jacobi`, against (a/n) from Legendre symbols")
    print(f"{'law':8} {'holds':>16} {'control holds':>16}")
    for name, (good, bad, cs) in cases.items():
        g, t = count(good, cs)
        b, _ = count(bad, cs)
        print(f"{name:8} {g:>7} of {t:<7} {b:>7} of {t:<7}")
        assert g == t and b < t

    print()
    print("Part 1b. The laws of `GSym` (Symbols.lean) with χ(α) = (Re α + r Im α / n), r ≡ -x/y (mod n), at")
    print("primary π = x + yi, gcd(x, y) = 1, |x|, |y| <= 12; α, β, γ over Re, Im in [-6, 6]")
    box = [(a, b) for a in range(-6, 7) for b in range(-6, 7)]
    gs = {"mul": [0, 0, 0], "period": [0, 0, 0], "rat": [0, 0, 0], "unit_i": [0, 0, 0]}
    for x in range(-12, 13):
        for y in range(-12, 13):
            if x % 2 != 1 or (x + y) % 4 != 1 or y == 0 or gcd(abs(x), abs(y)) != 1:
                continue
            n = x * x + y * y
            r = -x * pow(y, -1, n) % n

            def chi(u, n=n, r=r):
                return J(u[0] + r * u[1], n)

            def gmul(u, v):
                return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

            for k, al in enumerate(box):
                be = box[(7 * k + 3) % len(box)]
                ga = box[(11 * k + 5) % len(box)]
                pg, cg = gmul((x, y), ga), gmul((x, -y), ga)
                for law, good, bad in (
                    ("mul", chi(gmul(al, be)) == chi(al) * chi(be), chi(gmul(al, be)) == chi(al)),
                    ("period", chi((al[0] + pg[0], al[1] + pg[1])) == chi(al),
                     chi((al[0] + cg[0], al[1] + cg[1])) == chi(al)),
                    ("rat", chi((al[0], 0)) == J(al[0], n), chi((al[0], 0)) == J(al[0], n) ** 2),
                ):
                    gs[law][0] += good
                    gs[law][1] += bad
                    gs[law][2] += 1
            gs["unit_i"][0] += chi((0, 1)) == (1 if n % 8 == 1 else -1)
            gs["unit_i"][1] += chi((0, 1)) == 1
            gs["unit_i"][2] += 1
    print(f"{'law':8} {'holds':>16} {'control holds':>16}")
    for name, (g, b, t) in gs.items():
        print(f"{name:8} {g:>7} of {t:<7} {b:>7} of {t:<7}")
        assert g == t and b < t
    print()
    print("Part 1c. The laws of `QSym` (Law34.lean) with (α/π)₄ = i^k ≡ (Re α + r Im α)^{(p-1)/4} (mod p), and")
    print("(3) ⇔ (4) at primes: (i/π)₄ = (2i/π)₄ i^{(p-1)/4} ((1-i)/π)₂ (2/p) and")
    print("(-2/π)₄ = (2i/π)₂ i^{(p-1)/4} ((1-i)/π)₂ (2/p), at every primary π = x + yi of prime norm p < 1000;")
    print("α, β over Re, Im in [-6, 6]")

    def gmul(u, v):
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def gpow(u, k):
        out = (1, 0)
        for _ in range(k):
            out = gmul(out, u)
        return out

    qs = {"mul": [0, 0, 0], "unit_i": [0, 0, 0], "rat_sq": [0, 0, 0], "odd": [0, 0, 0], "even": [0, 0, 0]}
    for x in range(-31, 32):
        for y in range(-31, 32):
            p = x * x + y * y
            if x % 2 != 1 or (x + y) % 4 != 1 or y == 0 or p >= 1000 or factor(p) != {p: 1}:
                continue
            r = -x * pow(y, -1, p) % p
            k = (p - 1) // 4
            units = {1: (1, 0), r: (0, 1), p - 1: (-1, 0), p - r: (0, -1), 0: (0, 0)}

            def chi(u, p=p, r=r, k=k, units=units):
                return units[pow(u[0] + r * u[1], k, p)]

            for i, al in enumerate(box):
                be = box[(7 * i + 3) % len(box)]
                cb = (chi(be)[0], -chi(be)[1])
                for law, good, bad in (
                    ("mul", chi(gmul(al, be)) == gmul(chi(al), chi(be)), chi(gmul(al, be)) == gmul(chi(al), cb)),
                    ("rat_sq", gmul(chi((al[0], 0)), chi((al[0], 0))) == (J(al[0], p), 0),
                     chi((al[0], 0)) == (J(al[0], p), 0)),
                ):
                    qs[law][0] += good
                    qs[law][1] += bad
                    qs[law][2] += 1
            ik, two = gpow((0, 1), k), (J(2, p), 0)
            c2 = gmul(chi((1, -1)), chi((1, -1)))
            qs["unit_i"][0] += chi((0, 1)) == ik
            qs["unit_i"][1] += chi((0, 1)) == (1, 0)
            odd = gmul(gmul(gmul(chi((0, 2)), ik), c2), two)
            qs["odd"][0] += chi((0, 1)) == odd
            qs["odd"][1] += chi((0, 1)) == gmul(gmul(chi((0, 2)), ik), c2)
            even = gmul(gmul(gmul(gmul(chi((0, 2)), chi((0, 2))), ik), c2), two)
            qs["even"][0] += chi((-2, 0)) == even
            qs["even"][1] += chi((-2, 0)) == gmul(gmul(gmul(chi((0, 2)), ik), c2), two)
            for law in ("unit_i", "odd", "even"):
                qs[law][2] += 1
    print(f"{'law':8} {'holds':>16} {'control holds':>16}")
    for name, (g, b, t) in qs.items():
        print(f"{name:8} {g:>7} of {t:<7} {b:>7} of {t:<7}")
        assert g == t and b < t
    print("controls: χ(αβ) = χ(α) conj χ(β); χ(a) = (a/p); χ(i) = 1; odd without (2/p); even with (2i/π)₄ for (2i/π)₂")
    print()
    print("Part 2. Law (2): Shimura's multiplier (c/d) e_d^{-1} root = x + yi, Law2.lean's statement")

    def mul(u, v):
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def sgn(t):
        return 1 if t > 0 else -1

    tot = ok = bad = 0
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if x % 2 != 1 or (x + y) % 4 != 1 or y == 0 or abs(x) == abs(y) or gcd(abs(x), abs(y)) != 1:
                continue
            s = 1 if abs(y) < abs(x) else -1
            d = abs(x * x - y * y)
            pi = (x, y)
            root = (sgn(x) * x, sgn(x) * y) if s == 1 else mul((0, -sgn(y)), pi)
            eps = (1, 0) if d % 4 == 1 else (0, -1)
            sym = J(4 * s * x * y, d)
            j = mul(mul(eps, (sym, 0)), root)
            r2 = mul(root, root)
            tot += 1
            ok += j == pi and r2 == (s * mul(pi, pi)[0], s * mul(pi, pi)[1]) and root[0] > 0
            jb = mul(mul(eps, (J(4 * x * y, d), 0)), root)
            bad += jb == pi
    print(f"primary x + yi with |x|, |y| <= {R}: {ok} of {tot}; control, c = 4xy without s: {bad} of {tot}")
    assert ok == tot and bad < tot

    print()
    print("Part 2b. Law (3), even: at w = τ_n + 1/2, d' = d - c/2, Shimura's (c/d') = (c/d)(2/n) and")
    print("j(γ') = (2/n) π_n, Law3.lean's statement")
    tot = ok = bad = neg = 0
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if x % 2 != 1 or (x + y) % 4 != 1 or y == 0 or gcd(abs(x), abs(y)) != 1:
                continue
            s = 1 if abs(y) < abs(x) else -1
            c, d, n = 4 * s * x * y, abs(x * x - y * y), x * x + y * y
            d2 = s * (x * x - 2 * x * y - y * y)
            sh = J(c, abs(d2)) * (-1 if c < 0 and d2 < 0 else 1)
            pi = (x, y)
            root = (sgn(x) * x, sgn(x) * y) if s == 1 else mul((0, -sgn(y)), pi)
            eps = (1, 0) if d % 4 == 1 else (0, -1)
            j = mul(mul(eps, (sh, 0)), root)
            two = 1 if n % 8 in (1, 7) else -1
            tot += 1
            neg += d2 < 0
            law2 = sgn(x) if s == 1 else -sgn(y)
            ok += (d2 == d - c // 2 and d2 % 4 == d % 4 and d2 % 8 == (1 if s == 1 else 7)
                   and not (c < 0 and d2 < 0) and sh == law2 * (-1 if y % 4 == 2 else 1)
                   and J(2, n) == two == (-1 if y % 4 == 2 else 1) and j == (two * x, two * y))
            bad += j == pi
    print(f"primary x + yi with |x|, |y| <= {R}: {ok} of {tot}, d' < 0 at {neg}; control, j(γ') = π_n: {bad} of {tot}")
    assert ok == tot and bad < tot

    print()
    print("Part 2c. Law (16), Step 3: γ integral, det 1, cτ_n + d = e π_p², γτ_n = τ_n/p², (d/n) = 1, Law16.lean")
    tot = ok = bad = 0
    for n in (1, 5, 13, 17, 25, 29, 37, 65, 85):
        for p in (5, 13, 17, 29, 37, 41):
            if gcd(n, p) != 1:
                continue
            N2 = (n * p) ** 2
            reps = [(x, y) for x in range(-7, 8) for y in range(-7, 8) if x * x + y * y == p and x % 2 == 1]
            for b in range(0, 2 * N2, 2):
                if (b * b + 1) % N2:
                    continue
                k = (b * b + 1) // N2
                for x, y in reps:
                    if (x + b * y) % p:
                        continue
                    u = (x + b * y) // p
                    a0 = u * u - n * n * k * y * y
                    for e in (1, -1):
                        a, beta, c = e * a0, -(e * x * y * k), 4 * e * n * n * x * y
                        d = e * (x * x - y * y - 2 * b * x * y)
                        lhs = (p * p * (a * b + 2 * n * n * beta), p * p * a)
                        rhs = mul((e * (x * x - y * y), e * 2 * x * y), (b, 1))
                        tot += 1
                        ok += (x * x - y * y + 2 * b * x * y == p * p * a0 and a * d - beta * c == 1
                               and (2 * e * x * y * b + d, 2 * e * x * y) == (e * (x * x - y * y), e * 2 * x * y)
                               and lhs == rhs and J(d, n) == 1)
                        db = e * (x * x - y * y + 2 * b * x * y)
                        bad += a * db - beta * c == 1
    print(f"(n, p, b, π_p, e) with n <= 85, p <= 41: {ok} of {tot}; control, d with +2bxy: det 1 at {bad} of {tot}")
    assert ok == tot and bad < tot

    print("Part 2d. Law (16), Step 6: 2^m (-1)^m ((1 + r)/p) ≡ r^m (mod p) at r² ≡ -1, Law16.lean")
    tot = ok = bad = 0
    for p in range(5, 400, 4):
        if len(factor(p)) != 1 or max(factor(p).values()) != 1:
            continue
        m = (p - 1) // 4
        for r in range(p):
            if (r * r + 1) % p:
                continue
            eps = J(1 + r, p)
            tot += 1
            ok += (pow(2, m, p) * (-1) ** m * eps - pow(r, m, p)) % p == 0
            bad += (pow(2, m, p) * eps - pow(r, m, p)) % p == 0
    print(f"(p, r), p ≡ 1 (mod 4) prime < 400: {ok} of {tot}; control, without (-1)^m: {bad} of {tot}")
    assert ok == tot and bad < tot

    print()
    print("Part 2e. Law (3), odd: X + iY = u ν̄ with Y even, γ = ((X + bY)/m, Y/2; -2n²Y, X - bY), Law3Sym.lean")
    print("Part 2f. Law (3), even, first bullet: M, z = π̄² v with v = ±1, (f/n) = (2/n), (2f/n) = 1, Law3Sym.lean")
    tot = ok5 = bad5 = ok6 = bad6 = 0
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if x % 2 != 1 or (x + y) % 4 != 1 or gcd(abs(x), abs(y)) != 1:
                continue
            n = x * x + y * y
            P, Q = x * x - y * y, 2 * x * y
            b0 = Q * pow(P, -1, n * n) % (n * n)
            for b in (b0 - 2 * n * n, b0 - n * n, b0, b0 + n * n):
                if b % 2:
                    continue
                nu_re, r1 = divmod(b * P - Q, n * n)
                nu_im, r2 = divmod(b * Q + P, n * n)
                assert r1 == r2 == 0
                m = nu_re * nu_re + nu_im * nu_im
                two = 1 if n % 8 == 1 else -1
                tot += 1
                # odd: the units u with Y even
                us = [u for u in ((1, 0), (-1, 0), (0, 1), (0, -1)) if mul(u, (nu_re, -nu_im))[1] % 2 == 0]
                good = us == [(0, 1), (0, -1)] and m * n * n == b * b + 1
                for u in us:
                    X, Y = mul(u, (nu_re, -nu_im))
                    a, r = divmod(X + b * Y, m)
                    good = good and r == 0 and a * (X - b * Y) + n * n * Y * Y == 1 and J(X - b * Y, n) == two
                    bad5 += J(X - b * Y, n) == 1
                ok5 += good
                # even, first bullet
                b1, m1 = b + n * n, m + 2 * b + n * n
                sols = []
                for f in range(-(n // 2), n // 2 + 1):
                    t = n * n - 4 * f * f
                    sq = isqrt(t)
                    if sq * sq != t:
                        continue
                    for sg in (sq, -sq):
                        e, r = divmod(-2 * b1 * f + sg, n * n)
                        if r == 0 and n * n * e * e + 4 * b1 * e * f + 4 * m1 * f * f == 1:
                            sols.append((e, f))
                good = m1 * n * n == b1 * b1 + 1 and len(sols) > 0
                for e, f in sols:
                    z = (n * n * e + 2 * f * b1, 2 * f)
                    pb2 = (P, -Q)
                    good = (good and (n * n * e) ** 2 + (m1 * f + b1 * e) * 4 * n * n * f == n * n
                            and (n * n * e * b1 - 2 * n * n * (m1 * f + b1 * e), n * n * e)
                            == tuple(-t for t in mul((b1, -1), (2 * f * b1 + n * n * e, 2 * f)))
                            and z in (pb2, (-P, Q)) and J(f, n) == two and J(2 * f, n) == 1)
                    bad6 += J(f, n) == 1
                ok6 += good
    print(f"(π, b), primary π with |x|, |y| <= {R} and b ≡ 0 (mod 2): {tot}")
    print(f"  odd:  {ok5} of {tot}; control, (d/n) = 1: {bad5} of {2 * tot} pairs (π, u)")
    print(f"  even: {ok6} of {tot}; control, (f/n) = 1: {bad6} of the (e, f)")
    assert ok5 == tot and ok6 == tot and 0 < bad5 < 2 * tot and bad6 > 0

    print()
    print("Part 2g. Laws (9) and (10), Law910.lean: the laws of `WSym` with χ(α) = (α.a + w α.b / p),")
    print("w ≡ -a/b (mod p), at q ≡ ±1 (mod 3) of prime norm p ≡ 1 (mod 12) below 800; the phases, at")
    print("W = B + √-3 = λ q̄², B = b and b + p²; and the third lines, at q ≡ 1 (mod 3)")

    def wmul(u, v):
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])

    def wconj(u):
        return (u[0] - u[1], -u[1])

    def wnorm(u):
        return u[0] * u[0] - u[0] * u[1] + u[1] * u[1]

    wunits = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
    cubes = [(1, 0), (0, 1), (-1, -1)]
    ws = {"mul": [0, 0, 0], "period": [0, 0, 0], "rat": [0, 0, 0], "euler_sq": [0, 0, 0]}
    ph = {"phase_M": [0, 0, 0], "phase_f": [0, 0, 0], "third_lines": [0, 0, 0]}
    hyp = 0
    for qa in range(-30, 31):
        for qb in range(-30, 31, 3):
            p = wnorm((qa, qb))
            if qb == 0 or p % 12 != 1 or p >= 800 or factor(p) != {p: 1}:
                continue
            q, k4 = (qa, qb), (p - 1) // 4
            w = -qa * pow(qb, -1, p) % p

            def chi(u, p=p, w=w):
                return J(u[0] + w * u[1], p)

            for i, al in enumerate(box):
                be = box[(7 * i + 3) % len(box)]
                qg = wmul(q, box[(11 * i + 5) % len(box)])
                cg = wmul(wconj(q), box[(11 * i + 5) % len(box)])
                t = al[0]
                sq3 = wmul((t, 0), (1, 2))
                for law, good, bad in (
                    ("mul", chi(wmul(al, be)) == chi(al) * chi(be), chi(wmul(al, be)) == chi(al)),
                    ("period", chi((al[0] + qg[0], al[1] + qg[1])) == chi(al),
                     chi((al[0] + cg[0], al[1] + cg[1])) == chi(al)),
                    ("rat", chi((t, 0)) == J(t, p), chi((t, 0)) == J(t, p) ** 2),
                    ("euler_sq", (chi(sq3) - pow(-3 * t * t, k4, p)) % p == 0
                     and (chi((t, 0)) - pow(t * t, k4, p)) % p == 0,
                     (chi(sq3) - pow(3 * t * t, k4, p)) % p == 0),
                ):
                    ws[law][0] += good
                    ws[law][1] += bad
                    ws[law][2] += 1
            # the phases
            q2, cq2 = wmul(q, q), wmul(wconj(q), wconj(q))
            A, Bq = q2
            if A % p:
                b0 = (2 * Bq * pow(A, -1, p * p) - 1) % (p * p)
            else:
                b0 = (-2 * (A - Bq) * pow(Bq, -1, p * p) - 1) % (p * p)
            for B in (b0, b0 + p * p):
                Wn = wmul((B + 1, 2), q2)
                assert Wn[0] % (p * p) == 0 and Wn[1] % (p * p) == 0
                lam = (Wn[0] // (p * p), Wn[1] // (p * p))
                assert wmul(lam, cq2) == (B + 1, 2) and (B * B + 3) % (p * p) == 0
                m = (B * B + 3) // (p * p)
                for f in range(-(p // 3), p // 3 + 1):
                    t = p * p - 12 * f * f
                    sq = isqrt(t) if t >= 0 else -1
                    if sq < 0 or sq * sq != t:
                        continue
                    for sg in {sq, -sq}:
                        e, r = divmod(-2 * B * f + sg, p * p)
                        if r or p * p * e * e + 4 * B * e * f + 4 * m * f * f != 1:
                            continue
                        u = (e * q2[0] + 2 * f * lam[0], e * q2[1] + 2 * f * lam[1])
                        z = (p * p * e + 2 * f * (B + 1), 4 * f)
                        Wc = wconj((B + 1, 2))
                        rhs = wmul(Wc, (2 * f * (B + 1) + p * p * e, 4 * f))
                        lhs = (p * p * e * (B + 1) - 2 * p * p * (m * f + B * e), 2 * p * p * e)
                        ph["phase_M"][0] += ((p * p * e) ** 2 + (m * f + B * e) * 4 * p * p * f == p * p
                                             and lhs == (-rhs[0], -rhs[1]) and wnorm(u) == 1 and z == wmul(cq2, u))
                        ph["phase_M"][1] += z == wmul(q2, u)
                        ph["phase_M"][2] += 1
                        ph["phase_f"][0] += (J(f, p) == chi((1, 2)) and (J(f, p) - pow(-3, k4, p)) % p == 0
                                             and (J(2 * f, p) - pow(-12, k4, p)) % p == 0)
                        ph["phase_f"][1] += J(f, p) == 1
                        ph["phase_f"][2] += 1
            # the third lines
            if qa % 3 != 1:
                continue
            qs = next(wmul(v, q) for v in wunits
                      if wmul(v, q)[0] % 2 == 1 and wmul(v, q)[1] % 2 == 0 and sum(wmul(v, q)) % 3 == 1)
            u = wmul(q, wconj(qs))
            assert u[0] % p == 0 and u[1] % p == 0
            u = (u[0] // p, u[1] // p)
            img = {(x[0] + w * x[1]) % p: x for x in wunits}
            c, e = img[pow(2, (p - 1) // 3, p)], img[pow(2, (p - 1) // 6, p)]
            j2, chi3 = J(2, p), chi(wmul((-1, 0), (1, 2)))
            hyp += u in cubes and c in cubes and (c[0] - qa) % 2 == 0 and (c[1] - qb) % 2 == 0
            ph["third_lines"][0] += (c == u and wmul(wmul(e, e), e) == (j2, 0) and wmul(e, e) == c
                                     and wmul(e, u) == (j2, 0) and wmul(wmul(c, c), u) == (1, 0)
                                     and J(-2, p) * j2 == 1 and (j2 * chi3 - pow(-12, k4, p)) % p == 0)
            ph["third_lines"][1] += c == wconj(u)
            ph["third_lines"][2] += 1
    print(f"{'law':11} {'holds':>16} {'control holds':>16}")
    for name, (g, b, t) in list(ws.items()) + list(ph.items()):
        print(f"{name:11} {g:>7} of {t:<7} {b:>7} of {t:<7}")
        assert g == t and b < t
    print(f"the cited facts of the third lines, u = q/q* and (2/q)₃ cube roots, (2/q)₃ ≡ q (mod 2): {hyp} of "
          f"{ph['third_lines'][2]}")
    assert hyp == ph["third_lines"][2]
    print("controls: χ(αβ) = χ(α); period mod q̄; χ(a) = (a/p)²; Euler with 3 for -3; z = q² u; (f/p) = 1;")
    print("(2/q)₃ = q*/q")
    print()
    print("Part 2h. The sign of Q_n, Law7.lean: (π̄_q/π_p)₂ (-1)^{(p-1)(q-1)/4} (p/q) (s π_q/π_p)₂ = s^{(p-1)/2},")
    print("with (·/π_p)₂ = (α.a + w α.b / p), at primes π_p, π_q of norms p ≠ q ≡ 1 (mod 6) below 200, s = ±1")
    prs = []
    for qa in range(-15, 16):
        for qb in range(1, 16):
            nq = wnorm((qa, qb))
            if nq % 6 == 1 and nq < 200 and factor(nq) == {nq: 1}:
                prs.append(((qa, qb), nq))
    tot = ok = bad = 0
    for pp, p in prs[:40]:
        w = -pp[0] * pow(pp[1], -1, p) % p
        for pq, q in prs:
            if q == p:
                continue
            for sg in (1, -1):
                rec = -1 if p % 4 == 3 and q % 4 == 3 else 1
                lhs = J(wconj(pq)[0] + w * wconj(pq)[1], p) * rec * J(p, q) * J(sg * pq[0] + w * sg * pq[1], p)
                tot += 1
                ok += lhs == (1 if sg == 1 or p % 4 == 1 else -1)
                bad += lhs * rec == (1 if sg == 1 or p % 4 == 1 else -1)
    print(f"(π_p, π_q, s): {ok} of {tot}; control, without (-1)^{{(p-1)(q-1)/4}}: {bad} of {tot}")
    assert ok == tot and bad < tot
    print()
    print("Part 3. Law (8) at τ: (c/|d|) = sign s and Shimura's (c/d) sign(2s - t) q* = q*, Law8.lean's statement")
    print("Part 4. Law (8) at τ + 1/2: Shimura's (c/d') sign(a) = (-2/p), d' = a² - 3t₁² ≡ 1 (mod 4)")

    def wmul(u, v):
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])

    def shimura(c, d, signed=True):
        return J(c, abs(d)) * (-1 if signed and c < 0 and d < 0 else 1)

    t3 = ok3 = bad3 = ok4 = bad4 = prime = 0
    for s in range(-R, R + 1):
        for t in range(-R, R + 1):
            if s % 2 != 1 or t % 2 != 0 or (s + t) % 3 != 1 or t == 0 or gcd(abs(s), abs(t)) != 1:
                continue
            q = (s, t)
            c, d = t * (2 * s - t), s * (s - 2 * t)
            u = sgn(2 * s - t)
            root = (u * s, u * t)
            t3 += 1
            ok3 += (J(c, abs(d)) == sgn(s) and wmul(root, root) == wmul(q, q) and 2 * root[0] - root[1] > 0
                    and (shimura(c, d) * root[0], shimura(c, d) * root[1]) == q and c % 4 == 0 and d % 4 == 1)
            bad3 += (shimura(c, d, False) * root[0], shimura(c, d, False) * root[1]) == q
            t1 = t // 2
            a = s - t1
            d2 = a * a - 3 * t1 * t1
            p = s * s - s * t + t * t
            prime += len(factor(p)) == 1 and max(factor(p).values()) == 1
            ok4 += (c == 4 * a * t1 and d2 % 4 == 1 and (d2 + 2 * a * t1, c) == wmul(q, q)
                    and p == a * a + 3 * t1 * t1 and shimura(c, d2) * sgn(a) == J(-2, p))
            bad4 += shimura(c, d2) * sgn(a) == J(2, p)
    print(f"primary q* with |s|, |t| <= {R}: {t3}, of which {prime} have N(q*) prime")
    print(f"  at τ:       {ok3} of {t3}; control, without Shimura's sign: {bad3} of {t3}")
    print(f"  at τ + 1/2: {ok4} of {t3}; control, (2/p) for (-2/p): {bad4} of {t3}")
    assert ok3 == t3 and bad3 < t3 and ok4 == t3 and bad4 < t3
    print()
    print("Part 5. Law (157), Sqrt2/Law157.lean: at λ = x + y√-2 primitive with x odd, b with λ² | b - √-2,")
    print("ν = (b + √-2)/λ̄², γ = s (Im ν, Re ν/2; 4xy, Q), Q = x² - 2y² at b even, and")
    print("γ = s (Im ν, (Re ν - Im ν)/2; 4xy, Q), Q = x² - 2xy - 2y² at b odd, s = sign Q: γ integral, det 1,")
    print("γ z₀ = τ with z₀ = √-2/2 or (1 + √-2)/2, cz₀ + d = s λ², and ε_d⁻¹ (c/d) √(s λ²) = ζ λ")

    def smul(u, v):
        return (u[0] * v[0] - 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def c4(t):
        return 1 if t % 4 == 1 else -1

    def c8(t):
        return 1 if t % 8 in (1, 7) else -1

    def c8m(t):
        return 1 if t % 8 in (1, 3) else -1

    tot5 = ok5 = bad5 = mat5 = 0
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if x % 2 != 1 or y == 0 or gcd(abs(x), abs(y)) != 1:
                continue
            n = x * x + 2 * y * y
            lam2 = smul((x, y), (x, y))
            b0 = (-lam2[0] * pow(lam2[1], -1, n * n)) % (n * n)
            for b in (b0, b0 + n * n):
                even = b % 2 == 0
                Q = x * x - 2 * y * y if even else x * x - 2 * x * y - 2 * y * y
                s = 1 if Q > 0 else -1
                d, c = abs(Q), 4 * s * x * y
                cb = smul((b, -1), (lam2[0], -lam2[1]))
                assert cb[0] % (n * n) == 0 and cb[1] % (n * n) == 0
                lb2 = smul((x, -y), (x, -y))
                nu = smul((b, 1), lam2)
                nu = (nu[0] // (n * n), nu[1] // (n * n))
                assert smul(nu, lb2) == (b, 1)
                if even:
                    a, bb, dd = s * nu[1], s * nu[0] // 2, s * Q
                    integral = nu[0] % 2 == 0
                    top, bot = (2 * n * n * bb, n * n * a), smul((b, 1), (dd, c // 2))
                    czd = (dd, c // 2)
                else:
                    a, bb, dd = s * nu[1], s * (nu[0] - nu[1]) // 2, s * Q
                    integral = nu[0] % 2 == 1 and nu[1] % 2 == 1
                    top, bot = (n * n * (a + 2 * bb), n * n * a), smul((b, 1), (c // 2 + dd, c // 2))
                    czd = (c // 2 + dd, c // 2)
                mat5 += (integral and a * dd - bb * c == 1 and c % 4 == 0 and top == bot
                         and czd == (s * lam2[0], s * lam2[1]))
                root = (sgn(x), 0) if s == 1 else (0, -sgn(y))
                eps = (1, 0) if d % 4 == 1 else (0, -1)
                j = mul(mul(eps, (J(c, d), 0)), root)
                if even:
                    zeta = (c8m(x), 0) if y % 2 == 0 else (0, -c8(x) * c4(y))
                else:
                    zeta = (c8m(x) * (1 if y % 4 == 0 else -1), 0) if y % 2 == 0 else (c8m(x), 0)
                tot5 += 1
                ok5 += j == zeta
                bad5 += mul(mul(eps, (J(4 * x * y, d), 0)), root) == zeta
    print(f"(λ, b) with |x|, |y| <= {R}: matrix {mat5} of {tot5}; multiplier {ok5} of {tot5}; control, c = 4xy "
          f"without s: {bad5} of {tot5}")
    assert mat5 == tot5 and ok5 == tot5 and bad5 < tot5
    print()
    print("Part 5b. Law (157), the θ₂ line, Sqrt2/Law157.lean: at b ≡ 0 (mod 8), θ₂(w) = θ_odd(w/8) with")
    print("θ_odd(z) = θ₀(z) - θ₀(4z). At y even, γ = s (Im ν, Re ν/8; 16xy, x² - 2y²) maps z₁ = √-2/8 to w/8;")
    print("at y odd, γ = s (Im ν, (Re ν - 4 Im ν)/8; 16xy, x² - 8xy - 2y²) maps z₁ + 1/2 to w/8, s = sign of the")
    print("corner: γ integral, det 1, cz + d = s λ², and ε_d⁻¹ (c/d) √(s λ²) = ζ₂ λ, with θ_odd(z₁ + 1/2) = -θ₂(√-2)")
    tot6 = ok6 = mat6 = bad6 = 0
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if x % 2 != 1 or y == 0 or gcd(abs(x), abs(y)) != 1:
                continue
            n = x * x + 2 * y * y
            lam2 = smul((x, y), (x, y))
            b = (-lam2[0] * pow(lam2[1], -1, n * n)) % (n * n)
            while b % 8:
                b += n * n
            nu = smul((b, 1), lam2)
            nu = (nu[0] // (n * n), nu[1] // (n * n))
            if y % 2 == 0:
                Q = x * x - 2 * y * y
                top8 = nu[0]
                shift = (0, 1)
            else:
                Q = x * x - 8 * x * y - 2 * y * y
                top8 = nu[0] - 4 * nu[1]
                shift = (4, 1)
            s = 1 if Q > 0 else -1
            a, c, dd = s * nu[1], 16 * s * x * y, s * Q
            integral = top8 % 8 == 0
            bb = s * top8 // 8
            # z = (shift[0] + shift[1] √-2)/8; 8 (a z + bb) and 8 (c z + d) as Z[√-2] pairs
            top = (a * shift[0] + 8 * bb, a * shift[1])
            czd8 = (c * shift[0] + 8 * dd, c * shift[1])
            ok_m = (integral and a * dd - bb * c == 1 and c % 16 == 0 and czd8 == (8 * s * lam2[0], 8 * s * lam2[1])
                    and smul((n * n * top[0], n * n * top[1]), (1, 0)) == smul((b, 1), (czd8[0] // 8, czd8[1] // 8)))
            mat6 += ok_m
            d = abs(dd)
            root = (sgn(x), 0) if s == 1 else (0, -sgn(y))
            eps = (1, 0) if d % 4 == 1 else (0, -1)
            j = mul(mul(eps, (J(c, d), 0)), root)
            sign = 1 if y % 2 == 0 else -1
            zeta2 = (c8m(x), 0) if y % 2 == 0 else (0, c8(x) * c4(y))
            tot6 += 1
            ok6 += (sign * j[0], sign * j[1]) == zeta2
            bad6 += j == zeta2
    print(f"(λ, b) with |x|, |y| <= {R}: matrix {mat6} of {tot6}; multiplier {ok6} of {tot6}; control, without the "
          f"sign of θ_odd(z₁ + 1/2): {bad6} of {tot6}")
    assert mat6 == tot6 and ok6 == tot6 and bad6 < tot6


if __name__ == "__main__":
    main()
