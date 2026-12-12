"""Central values L(ψ^(2k−1) ⊗ χ, k) of the Hecke characters ψ of 49a1 and 36a1, from their coefficients, by PARI.

ψ₇ is the character of 49a1 over Q(√−7): ψ₇((α)) = (a/7)·α for α = (a + b√−7)/2.
ψ₃ is that of 36a1, y² = x³ + 1, over Q(ω): ψ₃((α)) = α for the generator α ≡ 1 mod 2√−3.
ψ₄ is that of 32a2, y² = x³ − x, over Q(i): ψ₄((α)) = α for the generator α ≡ 1 mod 2 + 2i.
ψ^(2k−1) ⊗ χ, with χ a Dirichlet character, is a form of weight 2k, and s = k is its center.
"""

import math

import cypari2

pari = cypari2.Pari(sizemax=8 * 10**9)

CHI = {
    "1": lambda n: 1,
    "-4": lambda n: (0, 1, 0, -1)[n % 4],
    "8": lambda n: (0, 1, 0, -1, 0, -1, 0, 1)[n % 8],
    "-8": lambda n: (0, 1, 0, 1, 0, -1, 0, -1)[n % 8],
}


def psi7(top, e, chi):
    """2^e·a_n for n ≤ top, a_n the coefficients of ψ₇^e ⊗ χ"""
    out = [0] * (top + 1)
    ra = 2 * math.isqrt(top) + 2
    rb = math.isqrt(4 * top // 7) + 1
    for b in range(-rb, rb + 1):
        for a in range(-ra, ra + 1):
            n4 = a * a + 7 * b * b
            if (a - b) % 2 or n4 == 0 or n4 > 4 * top or a % 7 == 0 or chi(n4 // 4) == 0:
                continue
            x, y = 1, 0                                                 # x + y√−7 = (a + b√−7)^e
            for _ in range(e):
                x, y = x * a - 7 * y * b, x * b + y * a
            out[n4 // 4] += (0, 1, 1, -1, 1, -1, -1)[a % 7] ** e * chi(n4 // 4) * x
    return [v // 2 for v in out]                                        # α and ᾱ both appear: half the sum of 2·Re


def _normalized(x, y):
    """the associate of x + yω that is ≡ 1 mod 2√−3, or None"""
    for u in ((1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)):
        a, b = u[0] * x - u[1] * y, u[0] * y + u[1] * x - u[1] * y
        if a % 2 == 1 and b % 2 == 0 and (a - 1 + b) % 3 == 0:
            return a, b
    return None


def psi3(top, e, chi):
    """12·a_n for n ≤ top, a_n the coefficients of ψ₃^e ⊗ χ"""
    out = [0] * (top + 1)
    r = 2 * math.isqrt(top) + 2
    for x in range(-r, r + 1):
        for y in range(-r, r + 1):
            n = x * x - x * y + y * y
            if n == 0 or n > top or n % 2 == 0 or n % 3 == 0 or chi(n) == 0:
                continue
            a, b = _normalized(x, y)
            X, Y = 1, 0                                                 # X + Yω = (a + bω)^e
            for _ in range(e):
                X, Y = X * a - Y * b, X * b + Y * a - Y * b
            out[n] += chi(n) * (2 * X - Y)                              # 2·Re; six associates per ideal
    return out


def psi4(top, e, chi):
    """a_n for n ≤ top, a_n the coefficients of ψ₄^e ⊗ χ"""
    out = [0] * (top + 1)
    r = math.isqrt(top) + 1
    for a in range(-r, r + 1):
        for b in range(-r, r + 1):
            n = a * a + b * b
            if n == 0 or n > top or a % 2 == 0 or b % 2 or (a + b) % 4 != 1 or chi(n) == 0:
                continue                                                # one generator ≡ 1 mod 2 + 2i per ideal
            x, y = 1, 0                                                 # x + yi = (a + bi)^e
            for _ in range(e):
                x, y = x * a - y * b, x * b + y * a
            out[n] += chi(n) * x                                        # α and ᾱ both appear: the sum is real
    return out


FIELDS = {7: (psi7, lambda e: pari(2) ** e), 3: (psi3, lambda e: pari(12)), 4: (psi4, lambda e: pari(1))}


def central(d, k, chi, cond, bits, top=3000, root=1):
    """L(ψ_d^(2k−1) ⊗ χ, k) and log₂ of the error of its functional equation, with the given root number"""
    gen, den = FIELDS[d]
    e = 2 * k - 1
    while True:
        a = gen(top, e, CHI[chi])
        L = pari.lfuncreate([pari.vector(top, [pari(v) / den(e) for v in a[1:]]), 0, [0, 1], 2 * k, cond, root])
        need = int(pari.lfuncost(L, [k, 0, 0], precision=bits)[0])
        if need <= top:
            return pari.lfun(L, k, precision=bits), int(pari.lfuncheckfeq(L, precision=bits))
        top = need + 100
