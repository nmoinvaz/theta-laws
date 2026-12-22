"""Check the finite steps of the integrality theorems for m_{n,j} of (165), in proofs/sqrt-2-integrality.md.

(a) Theorem 1 at p | n: in C/λ^(−2) Z[√−2], 1/p² has order p², and α/p² lies in the lattice exactly when α ∈ 𝔭̄²,
    with λ ∈ 𝔭, at every (n, b) with n < 400 and p | n. Control: 𝔭² for 𝔭̄².
(b) Theorem 1 at p = 3: (E₂ − g)/24 is 3-integral for the three forms g, by part (e) of twists166.py.
(c) Theorem 2, the characters: φ_j at n is φ_j at n = 1 times χ(Nβ), with χ = (·/n) at n ≡ 1 mod 4 and χ₋₄ (·/n) at
    n ≡ 3 mod 4, even and primitive of conductor n or 4n, with Gauss sum √(cond χ); n < 400, both parities of j, every
    odd β of norm below 3000 prime to n. The finite part ε' of φ_j at n = 1 is a character mod 4√−2, trivial on −1
    times (−1)^(2j+1), nontrivial at 5 ≡ 1 mod 4, so of conductor (√−2)⁵, and ε'(β̄) = ε'(β), so the coefficients
    are rational. Controls: (·/n) alone at n ≡ 3 mod 4; ε'(β̄) = −ε'(β).
(d) Theorem 2, the newform: Σ φ_j(𝔞) q^(N𝔞) lies in the new subspace of S_(2j+2)(Γ₀(256)) for j ≤ 3, both
    characters, with integer coefficients. Control: level 128.
(e) Theorem 2, m_{1,j} ≢ 0: m_{1,j} ≡ 1 mod 3 at j = 0 and odd j, ≡ −1 at even j ≥ 2, for j ≤ 2000 from the recursion
    of (168). Control: the same rule mod 5.
(f) Theorem 3, the characters: with z = w/8, the ratios B/(A G²) at n ≡ 1 mod 8 and D/(C G²) at n ≡ 3 mod 8 of the
    thetas below are invariant under γ ∈ Γ₀(64n²) with d ≡ 1 mod 64, in mpmath. Control: A/G and C/G, which pick up
    (d/n).
(g) Theorem 3, the CM points: z₀ = (b + √−2)/(8n²) with b odd and 64n² z₀ both have orders of conductor 8, at every
    (n, b) with n < 400. Control: b + 2 for b, where n divides the conductor.
(h) Theorem 3, the normalization: m_{n,1}/m_{n,0} = 2^(k/2) ζ₁₆^s λ R(z₀), with R the ratio of (f) at the odd lift of
    b, at the (n, b) with n < 60 and m_{n,0} ≠ 0. Control: λ̄ for λ.

The thetas, in q = e(z), z = w/8 = τ/4: A = Σ (k/n) q^(4k²) is θ(τ), B = Σ_(k odd) k χ₋₄(k) (n/|k|) q^(k²) is T'_n(w),
C = Σ_(k odd) (n/|k|) q^(k²) is Θ_n(w), D = Σ k (k/n) q^(4k²) is T_n(τ), and G = Σ q^(4k²) is θ₀(τ).

usage: uv run --with numpy --with sympy --with cypari2 --with mpmath python proofs/sqrt-2/integrality165.py
"""

import cmath
import math
import os
import random
import sys

import mpmath as mp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from common import jacobi  # noqa: E402
from sqrt2 import lam, lift, moduli, roots  # noqa: E402
from sqrt2_recursion import mseq  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from twists166 import part_e  # noqa: E402

ALL = [(n, fs) for comp in (False, True) for n, fs in moduli(400, comp)]


def chi4(k):
    return 0 if k % 2 == 0 else (1 if k % 4 == 1 else -1)


def chi8m(k):
    return {1: 1, 3: 1, 5: -1, 7: -1}.get(k % 8, 0)


def sqrt_mod(n, p, k):
    """s with s² ≡ −2 mod p^k and s ≡ n mod p"""
    s = n % p
    for e in range(2, k + 1):
        m = p ** e
        while (s * s + 2) % m:
            s += p ** (e - 1)
    return s


def part_a():
    """S = {α : α λ² ∈ p² Z[√−2]} mod p² has p² elements, as the elementary divisors of α ↦ α λ² are prime to p and
    n²/(prime to p), and contains a + c√−2 with a + c s ≡ 0 mod p², s ≡ √−2 at 𝔭̄², so it is 𝔭̄²"""
    ok = tot = ctl = 0
    for n, fs in ALL:
        for b in roots(n):
            x, y = lam(n, b)
            u, v = x * x - 2 * y * y, 2 * x * y                 # λ²
            d1 = math.gcd(u, v)
            for p in fs:
                tot += 1
                q = p * p
                r = x * pow(y, -1, p) % p                       # √−2 ≡ −x/y mod 𝔭, so ≡ x/y mod 𝔭̄
                bar, own = sqrt_mod(r, p, 2), sqrt_mod(-r, p, 2)
                size = d1 % p != 0 and (n * n // d1) % q == 0 and (n * n // d1) % (q * p) != 0

                def ins(s):
                    a, c = -s, 1                                # a + c√−2 with a + c s = 0
                    return (a * u - 2 * c * v) % q == 0 and (a * v + c * u) % q == 0

                order = q // math.gcd(q, math.gcd(u, v))         # of 1/p², as k λ² ∈ p² Z[√−2] iff p² | k gcd(u, v)
                ok += size and ins(bar) and order == q
                ctl += ins(own)
    return ok, tot, ctl


def eps1(x, y, e):
    """ε'(β) of φ_j at n = 1: ε_E(β) (−1)^(y e)"""
    return (chi8m(x) if y % 4 == 0 else -chi8m(x)) * (-1) ** (y * e)


def part_c():
    ok = tot = ctl = ctot = 0
    for n, _ in ALL:
        cond = n if n % 4 == 1 else 4 * n
        chi = [jacobi(a % n, n) * (1 if n % 4 == 1 else chi4(a)) if math.gcd(a, cond) == 1 else 0
               for a in range(cond)]
        prim = all(any(chi[a] != chi[(a + cond // q) % cond] for a in range(cond))
                   for q in {2, *[q for q in range(3, n + 1) if n % q == 0]} if cond % q == 0)
        even = chi[cond - 1] == 1
        g = sum(chi[a] * cmath.exp(2j * math.pi * a / cond) for a in range(cond))
        gauss = abs(g - math.sqrt(cond)) < 1e-6
        good = prim and even and gauss
        for j in (0, 1):
            en, e1 = int((j + (n - 1) // 2) % 2 == 0), int(j % 2 == 0)
            for x in range(-55, 56, 2):
                for y in range(-38, 39):
                    N = x * x + 2 * y * y
                    if N >= 3000 or math.gcd(N, n) > 1:
                        continue
                    lhs = (-1) ** (y * en) * jacobi(N % n, n)
                    rhs = (-1) ** (y * e1) * chi[N % cond]
                    good &= lhs == rhs
                    if n % 4 == 3:
                        ctot += 1
                        ctl += lhs == (-1) ** (y * e1) * jacobi(N % n, n)
        tot += 1
        ok += good
    classes = [(x, y) for x in range(1, 8, 2) for y in range(4)]
    mult = conj = cconj = 0
    for e in (0, 1):
        for x1, y1 in classes:
            for x2, y2 in classes:
                x, y = x1 * x2 - 2 * y1 * y2, x1 * y2 + x2 * y1
                mult += eps1(x, y, e) == eps1(x1, y1, e) * eps1(x2, y2, e)
            conj += eps1(x1, -y1, e) == eps1(x1, y1, e)
            cconj += eps1(x1, -y1, e) == -eps1(x1, y1, e)
    unit = all(eps1(-1, 0, e) * (-1) == 1 for e in (0, 1))
    five = all(eps1(5, 0, e) == -1 for e in (0, 1))
    return ok, tot, ctl, ctot, mult, 2 * len(classes) ** 2, unit and five, conj, cconj, 2 * len(classes)


def part_d():
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    ok = tot = ctl = 0
    for j in range(4):
        k = 2 * j + 2
        M = 32 * k + 8
        for e in (0, 1):
            a = [0] * (M + 1)
            for x in range(-math.isqrt(M) - 1, math.isqrt(M) + 2):
                for y in range(-math.isqrt(M // 2) - 1, math.isqrt(M // 2) + 2):
                    if x % 2 and x * x + 2 * y * y <= M:
                        a[x * x + 2 * y * y] += eps1(x, y, e) * complex(x, y * math.sqrt(2)) ** (2 * j + 1) / 2
            whole = all(abs(c.imag) < 1e-6 and abs(c.real - round(c.real)) < 1e-6 for c in a)
            whole &= round(a[1].real) == 1
            vec = pari("[" + ",".join(str(round(c.real)) for c in a) + "]~")
            tot += 1
            ok += whole and len(pari.mftobasis(pari.mfinit([256, k], 0), vec, 1)) > 0
            ctl += len(pari.mftobasis(pari.mfinit([128, k], 0), vec, 1)) > 0
    return ok, tot, ctl


def part_e3(top=2000):
    m = mseq(top)
    rule = all(m[j] % 3 == (1 if j == 0 or j % 2 else 2) for j in range(top + 1))
    zero = sum(m[j] % 3 == 0 for j in range(top + 1))
    ctl = all(m[j] % 5 == (1 if j == 0 or j % 2 else 4) for j in range(top + 1))
    return rule, zero, ctl, top


def theta(n, kind, z, K):
    s = mp.mpc(0)
    for k in range(-K, K + 1):
        if kind == "A":
            c, t = jacobi(k % n, n), 4
        elif kind == "B":
            c, t = (k * chi4(k) * jacobi(n, abs(k)) if k % 2 else 0), 1
        elif kind == "C":
            c, t = (jacobi(n, abs(k)) if k % 2 else 0), 1
        elif kind == "D":
            c, t = k * jacobi(k % n, n), 4
        else:
            c, t = 1, 4
        if c:
            s += c * mp.expjpi(2 * t * k * k * z)
    return s


def ratio(n, z, K):
    top, bot = ("B", "A") if n % 8 == 1 else ("D", "C")
    g = theta(n, "G", z, K)
    base = theta(n, bot, z, K)
    return theta(n, top, z, K) / (base * g * g), base / g


def part_f(ns=(3, 11, 17, 19, 33, 41, 51), trials=4):
    mp.mp.dps = 60
    rng = random.Random(1)
    ok = tot = ctl = ctot = 0
    for n in ns:
        N = 64 * n * n
        for _ in range(trials):
            while True:
                c = N * rng.randint(1, 2)
                d = 1 + 64 * rng.randint(1, 3 * n)
                if math.gcd(c, d) == 1:
                    break
            a, b = pow(d, -1, c), None
            b = (a * d - 1) // c
            z = mp.mpc(-mp.mpf(d) / c + mp.mpf(rng.random()) / (10 * c), mp.mpf(1) / c)
            gz = (a * z + b) / (c * z + d)
            K = int(math.sqrt(200 * c / (2 * math.pi))) + 5
            r1, q1 = ratio(n, z, K)
            r2, q2 = ratio(n, gz, K)
            tot += 1
            ok += abs(r2 / r1 - 1) < 1e-15
            s = jacobi(d % n, n)
            ctot += s == -1
            ctl += s == -1 and abs(q2 / q1 - 1) < 1e-15
    return ok, tot, ctl, ctot


def conductor(A, B, C):
    """f with Z + Z z = Z + Z f√−2 up to scaling, z = (B + C√−2)/A in lowest terms"""
    a, b, c = A * A, -2 * A * B, B * B + 2 * C * C     # A² z² − 2AB z + (B² + 2C²) = 0
    g = math.gcd(math.gcd(a, b), c)
    disc = (b * b - 4 * a * c) // (g * g)
    f2 = -disc // 8
    f = math.isqrt(f2)
    return f if f * f == f2 and -8 * f2 == disc else None


def part_g():
    ok = tot = ctl = 0
    for n, _ in ALL:
        for b0 in roots(n):
            b = lift(b0, n, 2, 1)
            tot += 1
            ok += conductor(8 * n * n, b, 1) == 8 and conductor(1, 8 * b, 8) == 8
            f = conductor(8 * n * n, b + 2, 1)
            ctl += f is not None and f % n != 0
    return ok, tot, ctl


def part_h():
    from sqrt2_weights import mhp
    mp.mp.dps = 40
    ok = tot = ctl = 0
    for n, fs in [(n, fs) for comp in (False, True) for n, fs in moduli(60, comp)]:
        for b0 in roots(n):
            m0, m1 = mhp(n, fs, b0, 0), mhp(n, fs, b0, 1)
            if abs(m0) < 1e-20:
                continue
            b = lift(b0, n, 2, 1)
            z0 = mp.mpc(b, mp.sqrt(2)) / (8 * n * n)
            K = int(math.sqrt(120 * 8 * n * n / (2 * math.pi * math.sqrt(2)))) + 5
            R, _ = ratio(n, z0, K)
            x, y = lam(n, b0)
            for lm, key in ((mp.mpc(x, y * mp.sqrt(2)), "ok"), (mp.mpc(x, -y * mp.sqrt(2)), "ctl")):
                q = (m1 / m0) / (lm * R)
                k2 = mp.log(abs(q), 2) * 2
                s = mp.arg(q) * 8 / mp.pi
                good = abs(k2 - mp.nint(k2)) < 1e-25 and abs(s - mp.nint(s)) < 1e-25
                if key == "ok":
                    tot += 1
                    ok += good
                else:
                    ctl += good
    return ok, tot, ctl


def main():
    ok, tot, ctl = part_a()
    print(f"(a) 1/p² of order p² with annihilator 𝔭̄², λ ∈ 𝔭, n < 400, every b and p | n: {ok} of {tot}; 𝔭² "
          f"(control): {ctl}")
    hasse, ok, ctl, M = part_e()
    print(f"(b) p = 3, {M} coefficients in q^(1/8): (E₂ − g)/24 3-integral at {ok} of 3 forms g (twists166.py (e))")
    ok, tot, ctl, ctot, mult, mtot, cond, conj, cconj, ctot2 = part_c()
    print(f"(c) φ_j(n) = φ_j(1) χ∘N with χ even, primitive mod n or 4n, Gauss sum √(cond χ), n < 400, j = 0, 1: "
          f"{ok} of {tot} n; (·/n) alone at n ≡ 3 mod 4 (control): {ctl} of {ctot} (β, n, j); ε' multiplicative "
          f"mod 4√−2 at {mult} of {mtot} pairs, conductor (√−2)⁵ {cond}, ε'(β̄) = ε'(β) at {conj} of {ctot2}, "
          f"−ε'(β) (control) at {cconj}")
    ok, tot, ctl = part_d()
    print(f"(d) Σ φ_j(𝔞) q^(N𝔞) in S_(2j+2)^new(Γ₀(256)), integral, j ≤ 3, both ε': {ok} of {tot}; level 128 "
          f"(control): {ctl}")
    rule, zero, ctl, top = part_e3()
    print(f"(e) m_(1,j) ≡ 1 mod 3 at j = 0 and odd j, ≡ −1 at even j ≥ 2, j ≤ {top}: {rule}, {zero} zeros mod 3; "
          f"the same rule mod 5 (control): {ctl}")
    ok, tot, ctl, ctot = part_f()
    print(f"(f) B/(A G²) and D/(C G²) invariant under Γ₀(64n²), d ≡ 1 mod 64: {ok} of {tot}; A/G, C/G at (d/n) = −1 "
          f"(control): {ctl} of {ctot}")
    ok, tot, ctl = part_g()
    print(f"(g) z₀ = (b + √−2)/(8n²), b odd, and 64n² z₀ of conductor 8, n < 400: {ok} of {tot}; b + 2 (control), "
          f"conductor prime to n: {ctl}")
    ok, tot, ctl = part_h()
    print(f"(h) m_(n,1)/m_(n,0) = 2^(k/2) ζ₁₆^s λ R(z₀), n < 60, m_(n,0) ≠ 0: {ok} of {tot}; λ̄ (control): {ctl}")


if __name__ == "__main__":
    main()
