"""The phase of S_φ(w) at both parities of b and every character, the fourth powers of (188), and its BSD side.

With b² ≡ −1 mod n², π_p | b − i, w = (b + i)/(16n²), m = (b² + 1)/n², S_φ(τ) = Σ_(k ≡ 1 mod 4) φ(k) e(k²τ),
π_n = x + yi, π̄_n² = g + fi, e = (g − fb)/n² and M = (n²e, −(2be + mf)/16; 16n²f, n²e):

    (M) n²e² + 2bef + mf² = 1, e ≡ 1 and f ≡ 0 mod 4, det M = n², Mw = −w̄, (−1)^(f/4) = (2/n), (f/p) = 1   [exact]
    (A) S_φ(Mτ) = K(τ) G(φ) φ(−8f) S_φ̄(τ) and S_1(Mτ) = n K(τ) S_1(n²τ), by Poisson summation        [at τ = w + δ]
    (G) H(0)² = 32if for H(0) = Σ_(x mod 16|f|) e(ex²/16f); e(−X/8f) = i^b (−1)^(mf/4); K(w)² = π̄_n² e(X/8f)/n²
    (P) conj S_φ(w) = K(w) G(φ̄) φ̄(−8f) S_φ(w)
    (F) (188) as stated, both lines, every quartic φ
    (S) (−2/β)₄ = i^(c/2) at primary primes β = a + ci, by Euler's criterion
    (T) a_ℓ(y² = x³ + 2Dx) = i^(3c/2) conj (D/π)₄ π + conj, the character of E₃ ⊗ φ (Ireland–Rosen, Ch. 18, Thm 5)
    (Ω) Ω(y² = x³ + 2Dx) = 2^(1/4) ϖ/D^(1/4)
    (L) B = L(E, 1)/Ω(E) with E = E_D at b odd and E_−2D at b even, every φ
    (p) for E_−2D: c_p = 2 at a_p odd and 3 + (2Dp⁻²/p) at a_p = 2; c₂ = 2, type III; |E(Q)_tors| = 2
    (B) B = 2^(ω+k−1) Ш at b odd, D not a square; 2^(2ω−3) Ш at D = n²; 2^(ω+k'−1) Ш at b even

Controls: (M) π_n² for π̄_n²; (A) φ(8f) for φ(−8f); (G) −32if, and i^b without (2/n); (P) φ̄(8f); (F) without i^b or
(−1)^(b/2)(2/n), and (−1)^ω for ε_φ; (S) (2/β)₄; (T) i^(c/2); (Ω) √2ϖ/D^(1/4); (L) the curves swapped;
(p) 3 + (Dp⁻²/p).

usage: uv run -q --with numpy --with mpmath --with cypari2 python proofs/quartic-lines/lines.py
"""

import collections
import itertools
import math
import os
import sys
from fractions import Fraction

import cypari2
import mpmath as mp
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "twist-phases"))
from base import (TH3, char_values, close, gauss, gconj, gmul, index_table, isprime, legendre,  # noqa: E402
                  point, quartic_index)
from common import jacobi  # noqa: E402

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
VARPI = float(mp.gamma(0.25) ** 2 / (2 * mp.sqrt(2 * mp.pi)))

PRIMES_ALL = [p for p in range(5, 70, 4) if isprime(p)]           # every character
PRIMES_Q = [p for p in range(5, 400, 4) if isprime(p)]            # quartic characters
PAIRS_ALL = [(5, 13), (5, 17), (13, 17), (5, 29)]
PAIRS_Q = [q for q in itertools.combinations([p for p in range(5, 90, 4) if isprime(p)], 2) if q[0] * q[1] < 1500]
TRIPLES_Q = [(5, 13, 17), (5, 13, 29)]


def S(chi, n, tr, ti):
    """Σ_(k ≡ 1 mod 4) φ(k) e(k²τ) at τ = tr + i·ti, with tr a Fraction"""
    K = int(math.sqrt(46 / (2 * math.pi * float(ti)))) + 8
    k = np.arange(1 - 4 * (K // 4 + 1), K + 2, 4)
    num, den = tr.numerator, tr.denominator
    ph = np.array([(int(t) * int(t) * num) % den for t in k], dtype=float) / den
    return complex(np.sum(chi[k % n] * np.exp(2j * np.pi * ph) * np.exp(-2 * np.pi * float(ti) * k.astype(float) ** 2)))


def mobius(A, B, C, D, tr, ti):
    dr, di = C * tr + D, C * ti
    nr, ni = A * tr + B, A * ti
    q = dr * dr + di * di
    return (nr * dr + ni * di) / q, (ni * dr - nr * di) / q


def lemma_m(n, beta, pis, ps, c):
    """e, f, M and the exact checks (M)"""
    pn = (1, 0)
    for q in pis:
        pn = gmul(pn, q)
    g, f = gmul(gconj(pn), gconj(pn))
    m = (beta * beta + 1) // (n * n)
    ok = (g - f * beta) % (n * n) == 0
    e = (g - f * beta) // (n * n)
    ok &= n * n * e * e + 2 * beta * e * f + m * f * f == 1 and e % 4 == 1 and f % 4 == 0
    A, C, D = n * n * e, 16 * n * n * f, n * n * e
    B = Fraction(-(2 * beta * e + m * f), 16)
    ok &= A * D - B * C == n * n
    wr, wi = Fraction(beta, 16 * n * n), Fraction(1, 16 * n * n)
    ok &= mobius(A, B, C, D, wr, wi) == (-wr, wi)
    ok &= (-1) ** ((f // 4) % 2) == jacobi(2, n)
    ok &= all(legendre(f, p) == 1 for p in ps)
    c["M_n"] += 1
    c["M"] += ok
    h, k = gmul(pn, pn)
    c["M_c"] += (h - k * beta) % (n * n) == 0
    return e, f, m, (A, B, C, D)


def kfac(n, e, f, tr, ti):
    """K(τ) = c/(16|f|n) · H(0) · e(X/16f), with c the principal root of −128 i n² f² s, s = τ + e/16f"""
    s = complex(float(tr), float(ti)) + e / (16 * f)
    cc = np.sqrt(-128j * n * n * f * f * s)
    F = 16 * abs(f)
    x = np.arange(F)
    H0 = complex(np.sum(np.exp(2j * np.pi * ((e * x * x) % F) / (16 * f))))
    X = (e - pow(e, -1, F) * pow(n, -2, F)) % F
    return cc / (F * n) * H0 * np.exp(2j * np.pi * X / (16 * f)), H0, X


def quartic_combos(ps, b):
    q4 = [quartic_index(p, b % p) for p in ps]
    return [([(q4[j], a, 4) for j, a in enumerate(ex)], ex) for ex in itertools.product((1, 2, 3), repeat=len(ps))]


def all_combos(ps):
    idx = [index_table(p) for p in ps]
    return [([(idx[j], a, p - 1) for j, (p, a) in enumerate(zip(ps, ex))], None)
            for ex in itertools.product(*[range(1, p - 1) for p in ps])]


def epsilon(ps, ex):
    n1 = [p for p, a in zip(ps, ex) if a % 2]
    n2 = math.prod(ps) // math.prod(n1)
    return (-1) ** len(n1) * math.prod(legendre(n2, p) for p in n1)


def phases(c):
    cases = [([p], True) for p in PRIMES_ALL] + [(list(q), True) for q in PAIRS_ALL]
    cases += [([p], False) for p in PRIMES_Q if p not in PRIMES_ALL]
    cases += [(list(q), False) for q in PAIRS_Q if q not in PAIRS_ALL] + [(list(t), False) for t in TRIPLES_Q]
    for ps, every in cases:
        n, b, pis = point(ps)
        pn = complex(1, 0)
        for q in pis:
            pn *= complex(*q)
        combos = all_combos(ps) if every else []
        combos += quartic_combos(ps, b)
        for beta in (b, b + n * n):
            e, f, m, (A, B, C, D) = lemma_m(n, beta, pis, ps, c)
            wr, wi = Fraction(beta, 16 * n * n), Fraction(1, 16 * n * n)
            tr, ti = wr + Fraction(13, 16000 * n * n), Fraction(1021, 16000 * n * n)
            Mr, Mi = mobius(A, B, C, D, tr, ti)
            K, H0, X = kfac(n, e, f, tr, ti)
            Kw, _, _ = kfac(n, e, f, wr, wi)
            one = np.ones(1, dtype=complex)
            c["A1_n"] += 1
            c["A1"] += close(S(one, 1, Mr, Mi), n * K * S(one, 1, n * n * tr, n * n * ti), 1e-7)
            c["G_n"] += 1
            sgn = 1j ** (beta % 4) * (-1) ** ((m * f // 4) % 2)
            c["G"] += (close(H0 * H0, 32j * f, 1e-9) and close(np.exp(-2j * np.pi * X / (8 * f)), sgn, 1e-12)
                       and close(Kw * Kw, pn.conjugate() ** 2 * np.exp(2j * np.pi * X / (8 * f)) / (n * n), 1e-9))
            c["G_c1"] += close(H0 * H0, -32j * f, 1e-9)
            if sgn != 1j ** (beta % 4):
                c["G_cn"] += 1
                c["G_c2"] += close(np.exp(-2j * np.pi * X / (8 * f)), 1j ** (beta % 4), 1e-12)
            seen = set()
            for parts, ex in combos:
                chi = char_values(n, ps, parts)
                key = tuple(np.round(chi, 6))
                if key in seen and ex is None:
                    continue
                seen.add(key)
                cb = chi.conjugate()
                odd = close(chi[n - 1], -1)
                if ex is None or not every:
                    G = gauss(n, chi)
                    lhs, rhs = S(chi, n, Mr, Mi), S(cb, n, tr, ti)
                    c["A_n"] += 1
                    c["A"] += close(lhs, K * G * chi[(-8 * f) % n] * rhs, 1e-7)
                    if odd:
                        c["A_cn"] += 1
                        c["A_c"] += close(lhs, K * G * chi[(8 * f) % n] * rhs, 1e-7)
                sw = S(chi, n, wr, wi)
                if abs(sw) < 1e-8:
                    continue
                if ex is None or not every:
                    kap = Kw * gauss(n, cb) * cb[(-8 * f) % n]
                    c["P_n"] += 1
                    c["P"] += close(sw.conjugate(), kap * sw, 1e-7)
                    if odd:
                        c["P_cn"] += 1
                        c["P_c"] += close(sw.conjugate(), Kw * gauss(n, cb) * cb[(8 * f) % n] * sw, 1e-7)
                if ex is None:
                    continue
                prod = complex(1, 0)
                for p, a, q in zip(ps, ex, pis):
                    prod *= complex(*q) ** (4 - a)
                rad = math.prod(p ** ((4 - a) / 4) for p, a in zip(ps, ex))
                eps = epsilon(ps, ex)
                if beta % 2:
                    Bv = abs(sw) ** 2 / (2 * math.sqrt(2) * TH3 ** 2 * rad)
                    lhs4, unit = sw ** 4, 8 * 1j ** (beta % 4)
                else:
                    Bv = 2 ** 0.25 * abs(sw) ** 2 / (TH3 ** 2 * rad)
                    lhs4, unit = math.sqrt(2) * sw ** 4, (-1) ** ((beta // 2) % 2) * jacobi(2, n)
                rhs4 = TH3 ** 4 * Bv * Bv * prod
                c["F_n"] += 1
                c["F"] += close(lhs4, unit * eps * rhs4, 1e-7)
                if unit not in (1, 8):
                    c["F_c1n"] += 1
                    c["F_c1"] += close(lhs4, (8 if beta % 2 else 1) * eps * rhs4, 1e-7)
                if eps != (-1) ** len(ps):
                    c["F_cn"] += 1
                    c["F_c2"] += close(lhs4, unit * (-1) ** len(ps) * rhs4, 1e-7)
                c["F_odd"] += odd


def quart(a, x, y, q):
    """(a/π)₄ at the prime π = x + yi of norm q, a prime to q, by Euler's criterion"""
    r = (-x * pow(y, -1, q)) % q
    t = pow(a % q, (q - 1) // 4, q)
    return 1j ** next(j for j in range(4) if pow(r, j, q) == t)


def primary_split(q):
    from square import ggcd, primary
    r = next(r for r in range(q) if (r * r + 1) % q == 0)
    return primary(ggcd((r, -1), (q, 0)))


def omega(E):
    om = float(E.omega()[0].real())
    return 2 * om if int(E.disc()) > 0 else om


def bsd(c):
    # (S), (T)
    for q in range(5, 2000, 4):
        if not isprime(q):
            continue
        x, y = primary_split(q)
        for (u, v) in ((x, y), (x, -y)):
            c["S_n"] += 1
            c["S"] += close(quart(-2, u, v, q), 1j ** ((v // 2) % 4))
            c["S_c"] += close(quart(2, u, v, q), 1j ** ((v // 2) % 4))
    for D in (5, 13, 17, 25, 125, 65, 85, 13**3, 5 * 13**2, 5**3 * 17, 29 * 37):
        E = pari.ellinit([0, 0, 0, 2 * D, 0])
        for q in range(5, 600, 4):
            if not isprime(q) or D % q == 0:
                continue
            x, y = primary_split(q)
            pz = complex(x, y)
            psi = 1j ** ((3 * y // 2) % 4) * quart(D, x, y, q).conjugate() * pz
            ap = int(pari.ellap(E, q))
            c["T_n"] += 1
            c["T"] += abs(2 * psi.real - ap) < 1e-9
            psic = 1j ** ((y // 2) % 4) * quart(D, x, y, q).conjugate() * pz
            c["T_c"] += abs(2 * psic.real - ap) < 1e-9
    # (Ω)
    for D in (1, 5, 13, 25, 65, 125, 5 * 13**2, 17**3, 5 * 13 * 17):
        E = pari.ellinit([0, 0, 0, 2 * D, 0])
        c["O_n"] += 1
        c["O"] += abs(omega(E) - 2 ** 0.25 * VARPI / D ** 0.25) < 1e-9
        c["O_c"] += abs(omega(E) - math.sqrt(2) * VARPI / D ** 0.25) < 1e-9
    # (L), (B)
    for ps in ([5], [13], [17], [29], [37], [41], [53], [5, 13], [5, 17], [13, 17], [5, 29]):
        n, b, pis = point(ps)
        w = len(ps)
        for parts, ex in quartic_combos(ps, b):
            chi = char_values(n, ps, parts)
            D = math.prod(p ** a for p, a in zip(ps, ex))
            rad = math.prod(p ** ((4 - a) / 4) for p, a in zip(ps, ex))
            for beta in (b, b + n * n):
                sw = S(chi, n, Fraction(beta, 16 * n * n), Fraction(1, 16 * n * n))
                if beta % 2:
                    Bv = abs(sw) ** 2 / (2 * math.sqrt(2) * TH3 ** 2 * rad)
                    E, Ec = pari.ellinit([0, 0, 0, -D, 0]), pari.ellinit([0, 0, 0, 2 * D, 0])
                else:
                    Bv = 2 ** 0.25 * abs(sw) ** 2 / (TH3 ** 2 * rad)
                    E, Ec = pari.ellinit([0, 0, 0, 2 * D, 0]), pari.ellinit([0, 0, 0, -D, 0])
                lq = float(pari.lfun(E, 1)) / omega(E)
                c["L_n"] += 1
                c["L"] += abs(lq - Bv) < 1e-7 * max(1, lq)
                if lq > 1e-6:
                    c["L_cn"] += 1
                    c["L_c"] += abs(float(pari.lfun(Ec, 1)) / omega(Ec) - Bv) < 1e-7 * max(1, lq)
                cs = [int(pari.elllocalred(E, p)[3]) for p in [2] + ps]
                tors = int(pari.elltors(E)[0])
                sha = lq * tors * tors / math.prod(cs)
                sq = math.isqrt(D) ** 2 == D
                if beta % 2:
                    k = sum(1 for p, a in zip(ps, ex) if a == 2 and legendre(D // (p * p), p) == 1)
                    want = 2.0 ** (2 * w - 3) if sq else 2.0 ** (w + k - 1)
                else:
                    k = sum(1 for p, a in zip(ps, ex) if a == 2 and legendre(2 * D // (p * p), p) == 1)
                    want = 2.0 ** (w + k - 1)
                c["B_n"] += 1
                c["B"] += abs(Bv - want * sha) < 1e-6 * max(1, Bv) and abs(sha - round(sha)) < 1e-6
                c["B_z"] += Bv < 1e-6
    # (p)
    tab = {}
    for D in range(1, 400, 4):
        if any(D % (p ** 4) == 0 for p in (5, 13, 17)):
            continue
        E = pari.ellinit([0, 0, 0, 2 * D, 0])
        loc = pari.elllocalred(E, 2)
        tab.setdefault(D % 16, set()).add((int(loc[1]), int(loc[3]), int(pari.elltors(E)[0])))
    c["2"] = all(tab[r] == {(3, 2, 2)} for r in (1, 5, 9, 13))
    for ps in ([5], [13], [17], [29], [5, 13], [5, 17], [13, 29], [5, 13, 17]):
        for ex in itertools.product((1, 2, 3), repeat=len(ps)):
            D = math.prod(p ** a for p, a in zip(ps, ex))
            E = pari.ellinit([0, 0, 0, 2 * D, 0])
            for p, a in zip(ps, ex):
                cp = int(pari.elllocalred(E, p)[3])
                d = legendre(2 * D // (p * p), p) if a == 2 else 0
                c["p_n"] += 1
                c["p"] += cp == (2 if a % 2 else 3 + d)
                if a == 2 and legendre(2, p) == -1:
                    c["p_cn"] += 1
                    c["p_c"] += cp == 3 + legendre(D // (p * p), p)
            c["t_n"] += 1
            c["t"] += int(pari.elltors(E)[0]) == 2


def main():
    c = collections.Counter()
    phases(c)
    print(f"(M) form, e ≡ 1, f ≡ 0 mod 4, det M = n², Mw = −w̄, (−1)^(f/4) = (2/n), (f/p) = 1: {c['M']} of {c['M_n']} "
          f"(n, b); with π_n² for π̄_n² (control) e is an integer at {c['M_c']}")
    print(f"(A) S_φ(Mτ) = K G(φ) φ(−8f) S_φ̄(τ): {c['A']} of {c['A_n']} (n, b, φ), every order at the primes below 70 "
          f"and four pairs, quartic elsewhere; S_1(Mτ) = nK S_1(n²τ): {c['A1']} of {c['A1_n']}; "
          f"φ(8f) at odd φ (control): {c['A_c']} of {c['A_cn']}")
    print(f"(G) H(0)² = 32if, e(−X/8f) = i^b (−1)^(mf/4), K(w)² = π̄_n² e(X/8f)/n²: {c['G']} of {c['G_n']}; "
          f"−32if (control): {c['G_c1']}; i^b alone where (2/n) = −1 at b even (control): {c['G_c2']} of {c['G_cn']}")
    print(f"(P) conj S_φ(w) = K(w) G(φ̄) φ̄(−8f) S_φ(w): {c['P']} of {c['P_n']} nonzero; φ̄(8f) at odd φ (control): "
          f"{c['P_c']} of {c['P_cn']}")
    print(f"(F) the fourth powers of (188), both lines: {c['F']} of {c['F_n']} nonzero (n, b, φ) at quartic φ, "
          f"{c['F_odd']} of them odd; without i^b or (−1)^(b/2)(2/n) (control): {c['F_c1']} of {c['F_c1n']}; "
          f"(−1)^ω for ε_φ "
          f"(control): {c['F_c2']} of {c['F_cn']}")
    bsd(c)
    print(f"(S) (−2/β)₄ = i^(c/2) at the primary primes of norm below 2000: {c['S']} of {c['S_n']}; (2/β)₄ (control): "
          f"{c['S_c']}")
    print(f"(T) a_ℓ(y² = x³ + 2Dx) = i^(3c/2) conj (D/π)₄ π + conj: {c['T']} of {c['T_n']} (D, ℓ); i^(c/2) (control): "
          f"{c['T_c']}")
    print(f"(Ω) Ω(y² = x³ + 2Dx) = 2^(1/4) ϖ/D^(1/4): {c['O']} of {c['O_n']}; √2ϖ/D^(1/4) (control): {c['O_c']}")
    print(f"(L) B = L(E, 1)/Ω(E), E_D at b odd and E_−2D at b even: {c['L']} of {c['L_n']} (n, b, φ); the other curve "
          f"(control): {c['L_c']} of {c['L_cn']} nonzero")
    print(f"(B) B = 2^(ω+k−1) Ш, 2^(2ω−3) Ш at D = n², 2^(ω+k'−1) Ш at b even, Ш an integer: {c['B']} of {c['B_n']}, "
          f"{c['B_z']} of them 0")
    print(f"(p) y² = x³ + 2Dx: type III, c₂ = 2, |tors| = 2 at D ≡ 1, 5, 9, 13 mod 16, every D ≡ 1 mod 4 below 400: "
          f"{c['2']}; c_p = 2, 2, 3 + (2Dp⁻²/p): {c['p']} of {c['p_n']}; 3 + (Dp⁻²/p) at p ≡ 5 mod 8 (control): "
          f"{c['p_c']} of {c['p_cn']}; |tors| = 2: {c['t']} of {c['t_n']}")


if __name__ == "__main__":
    main()
