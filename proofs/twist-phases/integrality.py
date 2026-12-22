"""The BSD side of (185), (24) and (25): the curve, the period, the local data, and 8 | A − 2B.

With D = ∏ p^(a_p), E_D: y² = x³ − Dx and E_−D: y² = x³ + Dx:

    (C) φ(β̄/β mod π_n) = conj (D/β)₄ at primary primes β, split and inert, by quartic reciprocity
    (T) a_ℓ(E_D) = conj (D/π)₄ π + (D/π)₄ π̄ at primary π of norm ℓ (Ireland–Rosen, Ch. 18, Theorem 5)
    (Ω) Ω(E_D) = 2ϖ/D^(1/4), Ω(E_−D) = √2 ϖ/D^(1/4); θ₃(i)² = √2 ϖ/π, θ₄(i)² = ϖ/π
    (L) L(E_D, 1)/Ω(E_D) = 2^(ω−1) S and L(E_−D, 1)/Ω(E_−D) = 2^(ω−2) S⁺, with S, S⁺ of (185)
    (2) c₂ = 2 for E_D and 1 for E_−D at the four classes D ≡ 1, 5, 9, 13 mod 16, which fix the curve over Q₂
    (p) c_p = 2 at a_p odd and 3 + (D p⁻²/p) at a_p = 2, for both curves
    (t) |E_D(Q)_tors| = 4 if D is a square and 2 otherwise; |E_−D(Q)_tors| = 2
    (8) A ≡ 0 mod 8 and B ≡ 0 mod 4 at primes p ≡ 1 mod 8, so 8 | A − 2B

Controls: (C) without the conjugate; (T) the same; (Ω) with the constants swapped; (L) with 2^ω; (2) the odd
classes D ≡ 3 mod 4, where c₂ varies; (p) 3 − (D p⁻²/p); (8) 16 | A − 2B.

usage: uv run -q --with numpy --with mpmath --with cypari2 python proofs/twist-phases/integrality.py
"""

import collections
import itertools
import math

import cypari2
import mpmath as mp

from base import TH3, TH4, char_values, isprime, legendre, point, quartic_index, theta

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
VARPI = float(mp.gamma(0.25) ** 2 / (2 * mp.sqrt(2 * mp.pi)))


def residue_i(x, y, q):
    """r with i ≡ r mod x + yi, a prime of norm q"""
    return (-x * pow(y, -1, q)) % q


def quart(a, x, y, q):
    """(a/π)₄ for rational a prime to q at the prime π = x + yi of norm q, or π = −q inert (y = 0)"""
    if y == 0:
        return 1  # a^((q²−1)/4) = 1 in F_q, as 4 | q + 1
    r = residue_i(x, y, q)
    t = pow(a % q, (q - 1) // 4, q)
    return 1j ** next(j for j in range(4) if pow(r, j, q) == t)


def primary_prime(q):
    from square import ggcd, primary
    r = next(r for r in range(q) if (r * r + 1) % q == 0)
    return primary(ggcd((r, -1), (q, 0)))


def omega(E):
    om = float(E.omega()[0].real())
    return 2 * om if int(E.disc()) > 0 else om


def main():
    c = collections.Counter()
    # (C)
    for ps in ([5], [13], [17], [29], [37], [5, 13], [5, 17], [13, 17]):
        n, b, pis = point(ps)
        q4 = [quartic_index(p, b % p) for p in ps]
        for ex in itertools.product((1, 2, 3), repeat=len(ps)):
            chi = char_values(n, ps, [(q4[j], a, 4) for j, a in enumerate(ex)])
            D = math.prod(p ** a for p, a in zip(ps, ex))
            betas = [primary_prime(q) for q in range(5, 300, 4) if isprime(q) and n % q]
            betas += [(-q, 0) for q in range(3, 300, 4) if isprime(q)]
            for (x, y) in betas:
                for (u, v) in ((x, y), (x, -y)) if y else ((x, y),):
                    q = u * u + v * v if v else -u
                    # β̄/β mod π_n as an integer mod n: β = u + vi ↦ u + v·b
                    num, den = (u - v * b) % n, (u + v * b) % n
                    val = chi[num * pow(den, -1, n) % n]
                    ch = quart(D, u, v, q)
                    c["C_n"] += 1
                    c["C"] += abs(val - ch.conjugate()) < 1e-9
                    if abs(ch - ch.conjugate()) > 1e-9:
                        c["C_cn"] += 1
                        c["C_c"] += abs(val - ch) < 1e-9
    # (T)
    for D in (5, 13, 17, 25, 125, 65, 85, 13**3, 5 * 13**2, 5**3 * 17):
        E = pari.ellinit([0, 0, 0, -D, 0])
        for q in range(5, 600, 4):
            if not isprime(q) or D % q == 0:
                continue
            x, y = primary_prime(q)
            pz = complex(x, y)
            ch = quart(D, x, y, q)
            ap = int(pari.ellap(E, q))
            c["T_n"] += 1
            c["T"] += abs((ch.conjugate() * pz + ch * pz.conjugate()).real - ap) < 1e-9
            if abs(ch - ch.conjugate()) > 1e-9:
                c["T_cn"] += 1
                c["T_c"] += abs((ch * pz + ch.conjugate() * pz.conjugate()).real - ap) < 1e-9
    # (Ω)
    c["O_th"] = abs(TH3 ** 2 - math.sqrt(2) * VARPI / math.pi) < 1e-12 and abs(TH4 ** 2 - VARPI / math.pi) < 1e-12
    for D in (1, 5, 13, 25, 65, 125, 5 * 13**2, 17**3, 5 * 13 * 17):
        for sg, k in ((-1, 2), (1, math.sqrt(2))):
            E = pari.ellinit([0, 0, 0, sg * D, 0])
            c["O_n"] += 1
            c["O"] += abs(omega(E) - k * VARPI / D ** 0.25) < 1e-9
            c["O_c"] += abs(omega(E) - (2 * math.sqrt(2) / k) * VARPI / D ** 0.25) < 1e-9
    # (L)
    for ps in ([5], [13], [17], [41], [73], [5, 13], [5, 29], [13, 17]):
        n, b, pis = point(ps)
        w = len(ps)
        q4 = [quartic_index(p, b % p) for p in ps]
        for ex in itertools.product((1, 2, 3), repeat=w):
            if sum(a for p, a in zip(ps, ex) if p % 8 == 5) % 2:
                continue
            chi = char_values(n, ps, [(q4[j], a, 4) for j, a in enumerate(ex)])
            D = math.prod(p ** a for p, a in zip(ps, ex))
            rad = math.prod(p ** ((4 - a) / 4) for p, a in zip(ps, ex))
            S = abs(theta(n, b, chi)) ** 2 / (2 ** (w + 2) * TH3 ** 2 * rad)
            Sp = abs(theta(n, b + n * n, chi)) ** 2 / (2 ** w * TH4 ** 2 * rad)
            for sg, val, k in ((-1, S, w - 1), (1, Sp, w - 2)):
                E = pari.ellinit([0, 0, 0, sg * D, 0])
                q = float(pari.lfun(E, 1)) / omega(E)
                c["L_n"] += 1
                c["L"] += abs(q - 2.0 ** k * val) < 1e-7 * max(1, q)
                if q > 1e-6:
                    c["L_cn"] += 1
                    c["L_c"] += abs(q - 2.0 ** (k + 1) * val) < 1e-7 * max(1, q)
    # (2)
    tab = {}
    for sg in (-1, 1):
        for D in range(1, 400, 2):
            if any(D % (p * p * p * p) == 0 for p in range(3, 8, 2)):
                continue
            E = pari.ellinit([0, 0, 0, sg * D, 0])
            c2 = int(pari.elllocalred(E, 2)[3])
            tab.setdefault((sg, D % 16), set()).add(c2)
    c["2"] = all(tab[(-1, r)] == {2} and tab[(1, r)] == {1} for r in (1, 5, 9, 13))
    c["2_c"] = sorted(c2 for (sg, r), s in tab.items() if r % 4 == 3 for c2 in s)
    c["2_cv"] = len(set(c["2_c"])) > 1
    # (p), (t)
    for ps in ([5], [13], [17], [29], [5, 13], [5, 17], [13, 29], [5, 13, 17]):
        for ex in itertools.product((1, 2, 3), repeat=len(ps)):
            D = math.prod(p ** a for p, a in zip(ps, ex))
            for sg in (-1, 1):
                E = pari.ellinit([0, 0, 0, sg * D, 0])
                for p, a in zip(ps, ex):
                    cp = int(pari.elllocalred(E, p)[3])
                    d = legendre(D // (p * p), p) if a == 2 else 0
                    want = 2 if a % 2 else 3 + d
                    c["p_n"] += 1
                    c["p"] += cp == want
                    if a == 2:
                        c["p_cn"] += 1
                        c["p_c"] += cp == 3 - d
                tors = int(pari.elltors(E)[0])
                sq = math.isqrt(D) ** 2 == D
                c["t_n"] += 1
                c["t"] += tors == (4 if sg == -1 and sq else 2)
    # (8)
    from square import represent
    ab16 = set()
    for p in range(17, 20000, 8):
        if not isprime(p):
            continue
        A, B = represent(p, 2, 8), represent(p, 2, 32)
        c["8_n"] += 1
        c["8"] += A % 8 == 0 and B % 4 == 0
        ab16.add((A - 2 * B) % 16)
    print(f"(C) φ(β̄/β mod π_n) = conj (D/β)₄: {c['C']} of {c['C_n']} (β, φ) at 8 n, split and inert β; "
          f"without the conjugate (control) {c['C_c']} of the {c['C_cn']} where the symbol is not real")
    print(f"(T) a_ℓ = conj (D/π)₄ π + (D/π)₄ π̄: {c['T']} of {c['T_n']} (D, ℓ); without the conjugate (control) "
          f"{c['T_c']} of {c['T_cn']}")
    print(f"(Ω) θ₃(i)² = √2ϖ/π and θ₄(i)² = ϖ/π: {bool(c['O_th'])}; Ω(E_D) = 2ϖ/D^(1/4), Ω(E_−D) = √2ϖ/D^(1/4): "
          f"{c['O']} of {c['O_n']}; swapped (control) {c['O_c']}")
    print(f"(L) L(E_D, 1)/Ω = 2^(ω−1) S, L(E_−D, 1)/Ω = 2^(ω−2) S⁺: {c['L']} of {c['L_n']} at the even φ of 8 n; "
          f"twice that (control) {c['L_c']} of the {c['L_cn']} nonzero")
    print(f"(2) c₂ = 2 for E_D and 1 for E_−D at D ≡ 1, 5, 9, 13 mod 16, every odd fourth-power-free D below 400: "
          f"{bool(c['2'])}; at D ≡ 3 mod 4 (control) c₂ takes {sorted(set(c['2_c']))}")
    print(f"(p) c_p = 2 at a_p odd and 3 + (Dp⁻²/p) at a_p = 2: {c['p']} of {c['p_n']}; 3 − (Dp⁻²/p) (control) "
          f"{c['p_c']} of {c['p_cn']}")
    print(f"(t) |E_D(Q)_tors| = 4 at D square and 2 otherwise, |E_−D(Q)_tors| = 2: {c['t']} of {c['t_n']}")
    print(f"(8) A ≡ 0 mod 8 and B ≡ 0 mod 4 at the {c['8_n']} primes p ≡ 1 mod 8 below 20,000: {c['8']}; "
          f"16 | A − 2B (control) fails: A − 2B mod 16 takes {sorted(ab16)}")


if __name__ == "__main__":
    main()
