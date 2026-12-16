"""Finite checks of the sign in (48) and (49) at split p, for proofs/weights-p-adic.md.

A. For each CM curve E of (48), with periods Ω⁺, Ω⁻ from PARI and c a generator of the O_K-hull O_K Λ_E of its
   period lattice, and for each split p ∤ 6N below --max, the algebraic number

       P_j = (c/Ω_j)^(p−1) (√|D_K|/2)^((p−1)/2) (c_p/p) (g_p/√p),   c_p = i_p(√D_K),

   read in F_p(i) through both embeddings i_p, against (−1/p)^j. It also counts the same number with (−c_p/p),
   the factor of the printed Hida–Tilouine (0.10).
B. End to end at a few (E, p, j) with p ≡ 3 mod 4: V(k + j) and W_j from PARI's lfun, and
   V(k + j) ≡ P_j a_p^(−2j) W_j mod p with P_j of part A.

usage: uv run -q --with numpy --with cypari2 python proofs/weights-p-adic/sign.py [--max 60]
"""
import argparse
import math
import os
import sys
from collections import Counter

import cypari2

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from cmuniv import curves, psi_power, rational  # noqa: E402
from common import isprime, legendre  # noqa: E402

pari = cypari2.Pari()
pari.allocatemem(400 * 10**6)
pari.set_real_precision(80)

DK = {-3: -3, -4: -4, -7: -7, -8: -8, -11: -11, -12: -3, -16: -4, -19: -19, -27: -3, -28: -7, -43: -43,
      -67: -67, -163: -163}


class Fp2:
    """F_p(ι) with ι² = −1: F_p² at p ≡ 3 mod 4, F_p with ι a root of −1 at p ≡ 1 mod 4"""

    def __init__(self, p):
        self.p = p
        self.root = None if p % 4 == 3 else next(x for x in range(2, p) if (x * x + 1) % p == 0)

    def mul(self, a, b):
        p = self.p
        if self.root is not None:
            return ((a[0] * b[0]) % p, 0)
        return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)

    def pow(self, a, n):
        r = (1, 0)
        while n:
            if n & 1:
                r = self.mul(r, a)
            a = self.mul(a, a)
            n >>= 1
        return r

    def iota(self):
        return (self.root, 0) if self.root is not None else (0, 1)

    def num(self, x):
        return (x % self.p, 0)


def periods(ainv):
    """[ω₁, ω₂] of PARI at the current real precision"""
    return pari(f"ellinit({ainv}).omega")


def hull(ainv, dk):
    """(γ, q) with c = ω₁ γ a generator of O_K Λ_E, γ = a + b √D_K, and Ω⁻/Ω⁺ = q √|D_K|"""
    w1, w2 = periods(ainv)
    tau = w2 / w1
    s = pari.sqrt(-dk)                                                  # √|D_K|
    a = pari.bestappr(pari.real(tau), 10**12)
    b = pari.bestappr(pari.imag(tau) / s, 10**12)
    bnf = pari.bnfinit(pari(f"x^2 - ({dk})"), 1)
    t = pari.Mod(pari("x"), pari(f"x^2 - ({dk})"))
    ideal = pari.idealadd(bnf, 1, a + b * t)
    gen = pari.bnfisprincipal(bnf, ideal)[1]
    g = pari.lift(pari.nfbasistoalg(bnf, gen))
    ga, gb = pari.polcoef(g, 0), pari.polcoef(g, 1)                     # γ = ga + gb √D_K
    plus, minus = pari.real(w1), pari.abs(pari.imag(w2))
    q = pari.bestappr(minus / plus / s, 10**12)
    assert abs(minus / plus / s - q) < pari(10) ** -25
    return (ga, gb), q


def frac(x, p):
    return int(pari.numerator(x)) * pow(int(pari.denominator(x)), -1, p) % p


def pj(F, gam, q, dk, j, cp, ht=False):
    """P_j in F_p(ι), with √D_K ↦ cp and √|D_K| = −i √D_K ↦ −ι cp"""
    p = F.p
    g = F.num(frac(gam[0], p) + frac(gam[1], p) * cp)
    sabs = F.mul(F.iota(), F.num(-cp))
    plus = (j + (p - 1) // 2) % 2 == 0
    if plus:
        r = g
    else:                                                               # c/Ω⁻ = γ/(q √|D_K|)
        den = F.mul(F.num(frac(q, p)), sabs)
        inv = F.pow(den, p * p - 2) if F.root is None else F.pow(den, p - 2)
        r = F.mul(g, inv)
    out = F.pow(r, p - 1)
    half = F.mul(sabs, F.num(pow(2, -1, p)))
    out = F.mul(out, F.pow(half, (p - 1) // 2))
    sym = legendre(-cp if ht else cp, p)
    out = F.mul(out, F.num(sym))
    if p % 4 == 3:
        out = F.mul(out, F.iota())                                      # g_p/√p = i
    return out


def part_a(cs, top):
    print(f"A. P_j against (−1/p)^j, 91 curves, split p ∤ 6N below {top}, j = 0..3, both embeddings i_p")
    c = Counter()
    for D, d, ainv, N in cs:
        dk = DK[D]
        gam, q = hull(ainv, dk)
        for p in range(5, top):
            if not isprime(p) or N % p == 0 or legendre(dk % p, p) != 1:
                continue
            F = Fp2(p)
            roots = [x for x in range(1, p) if (x * x - dk) % p == 0]
            for cp in roots:
                for j in range(4):
                    want = F.num(legendre(-1, p) ** j)
                    key = "1 mod 4" if p % 4 == 1 else "3 mod 4"
                    c[key, "n"] += 1
                    c[key, "ok"] += pj(F, gam, q, dk, j, cp) == want
                    c[key, "ht"] += pj(F, gam, q, dk, j, cp, ht=True) == want
    for key in ("1 mod 4", "3 mod 4"):
        print(f"   p ≡ {key}: {c[key, 'ok']}/{c[key, 'n']} with (c_p/p); "
              f"{c[key, 'ht']}/{c[key, 'n']} with (−c_p/p)")
    return c


def lval(coefs, weight, level, s, bits):
    """L(s) of the self-dual form with coefficients coefs(top), root number by the functional equation"""
    top = 2000
    while True:
        coef = coefs(top)
        L = pari.lfuncreate([pari.vector(top, coef[1:]), 0, [0, 1], weight, level, 1])
        need = int(pari.lfuncost(L, [s, 0, 0], precision=bits)[0])
        if need * 6 // 5 + 200 <= top:
            break
        top = need * 6 // 5 + 500
    for root in (1, -1):
        L = pari.lfuncreate([pari.vector(top, coef[1:]), 0, [0, 1], weight, level, root])
        if int(pari.lfuncheckfeq(L, precision=bits)) < -32:
            return pari.lfun(L, s, precision=bits) if root == 1 else pari(0)
    raise AssertionError("no root number fits")


def part_b(cases):
    print("B. V(k + j) ≡ P_j a_p^(−2j) W_j mod p, end to end")
    for D, ainv, p, j in cases:
        dk = DK[D]
        digits = 120
        bits = int(digits * 3.33) + 64
        pari.set_real_precision(digits)
        E = pari.ellinit(pari(str(ainv)))
        N = int(pari.ellglobalred(E)[0])
        ap_p = int(pari.ellap(E, p))
        k = (p + 1) // 2
        plus = (j + (p - 1) // 2) % 2 == 0
        w = periods(ainv)
        om = pari.real(w[0]) if plus else pari.abs(pari.imag(w[1]))
        eA, eB = p + 2 * j, 2 * j + 1

        def coefs(e, twist):
            def f(top):
                an = pari.ellan(E, top)
                ap = [0, 0] + [int(an[q - 1]) for q in range(2, top + 1)]
                c = psi_power(ap, top, e, N)
                return [x * legendre(n, p) if n else 0 for n, x in enumerate(c)] if twist else c
            return f

        LA = lval(coefs(eA, False), eA + 1, N, k + j, bits)
        LB = lval(coefs(eB, True), eB + 1, N * p * p, j + 1, bits)
        V = pari(math.factorial(k + j - 1)) * pari("Pi") ** (k + j - 1) * LA / om ** eA
        W = (pari(math.factorial(j)) * pari("Pi") ** j * pari(p) ** j * pari(f"sqrt({p})") * LB / om ** eB)
        v = rational(pari, V, digits, 6 * N)
        w = rational(pari, W, digits, 6 * N)
        pari.set_real_precision(80)
        gam, q = hull(ainv, dk)
        F = Fp2(p)
        cp = next(x for x in range(1, p) if (x * x - dk) % p == 0)
        P = pj(F, gam, q, dk, j, cp)
        assert P[1] == 0
        vm = v[0] * pow(v[1], -1, p) % p
        wm = w[0] * pow(w[1], -1, p) % p
        rhs = P[0] * pow(ap_p, -2 * j, p) * wm % p
        print(f"   {ainv} p = {p} j = {j}: V = {v[0]}/{v[1]}, W = {w[0]}/{w[1]}, P = {1 if P[0] == 1 else -1}; "
              f"V ≡ P a^(−2j) W: {vm == rhs}; with −P: {vm == (-rhs) % p}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=60)
    args = ap.parse_args()
    cs = curves(pari, [1, -4, 8, -8, -3, 5, -7])
    part_a(cs, args.max)
    part_b([(-7, [1, -1, 0, -2, -1], 11, 1), (-7, [1, -1, 0, -2, -1], 11, 2),
            (-3, [0, 0, 1, 0, 0], 7, 0), (-11, [0, -1, 1, -7, 10], 23, 0), (-11, [0, -1, 1, -7, 10], 23, 2)])


if __name__ == "__main__":
    main()
