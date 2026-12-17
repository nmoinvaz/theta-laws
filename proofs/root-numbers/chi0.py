"""The fitted χ₀ of eisenstein.py against the closed form from Jacobi sums and cubic reciprocity.

For a primary prime π (π ≡ 2 mod 3) of degree 1, ψ((π)) = −c̄ π with c the cube root of unity ≡ π mod 2. So at
β = ζπ the character is F(β) = −c̄ ζ⁻¹, a function of β mod 6. The script checks F = χ₀ on all of (O/24)*, that F is
ramified at 2 and at √−3, and, as a check of the transcription only, Tr ψ(𝔭) = a_p at small p.
"""

import cmath
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "laws"))

import eisenstein  # noqa: E402
from eisenstein import MOD, UNITS, mul  # noqa: E402


def red(x, m):
    return x[0] % m, x[1] % m


def closed_form(b):
    """F(β) as an exponent of e^(2πi/6), or None where β is not prime to 6"""
    if (b[0] * b[0] + b[0] * b[1] + b[1] * b[1]) % 2 == 0 or (b[0] * b[0] + b[0] * b[1] + b[1] * b[1]) % 3 == 0:
        return None
    ks = [k for k in range(6) if red(mul(UNITS[(6 - k) % 6], b), 3) == (2, 0)]     # ω^(−k) β ≡ 2 mod 3
    assert len(ks) == 1, b
    k = ks[0]
    p2 = red(mul(UNITS[(6 - k) % 6], b), 2)
    ls = [h for h in range(3) if red(UNITS[2 * h], 2) == p2]                      # c = ω^(2l) ≡ π mod 2
    assert len(ls) == 1, b
    return (3 - 2 * ls[0] - k) % 6                                                # −c̄ ζ⁻¹ = ω^(3 − 2l − k)


def root(e):
    return cmath.exp(2j * math.pi * e / 6)


def main():
    E = eisenstein.Eisen()
    keys = sorted(E.chi0)
    bad = [x for x in keys if abs(E.chi0[x] - root(closed_form(x))) > 1e-9]
    print(f"# χ₀ of eisenstein.py is defined on {len(keys)} classes mod {MOD}, all of (O/{MOD})*")
    print(f"χ₀ = F at {len(keys) - len(bad)} of {len(keys)} classes")
    assert not bad

    cls = [(a, b) for a in range(6) for b in range(6) if closed_form((a, b)) is not None]
    mult = sum(closed_form(mul(x, y, 6)) != (closed_form(x) + closed_form(y)) % 6 for x in cls for y in cls)
    print(f"F is a character of (O/6)*: {len(cls) ** 2 - mult} of {len(cls) ** 2} products")
    assert mult == 0
    at2 = sorted({closed_form(x) for x in cls if red(x, 3) == (1, 0)})
    at3 = sorted({closed_form(x) for x in cls if red(x, 2) == (1, 0)})
    print(f"F on β ≡ 1 mod 3 takes ω^{at2}, on β ≡ 1 mod 2 takes ω^{at3}: ramified at 2 and at √−3")
    assert at2 != [0] and at3 != [0]
    inert = {closed_form((p % 6, 0)) for p in (5, 11)}
    print(f"F at rational p ≡ 2 mod 3: ω^{sorted(inert)}, so ψ((p)) = −p")
    assert inert == {3}

    pari = E.pari
    curve = pari.ellinit(pari("[0, 0, 0, 0, 1]"))
    split = inert = 0
    for p in range(5, 3000):
        if not pari.isprime(p):
            continue
        ap = int(pari.ellap(curve, p))
        if p % 3 == 2:
            assert ap == 0
            inert += 1
            continue
        A, B = (int(x) for x in pari(f"qfbsolve(Qfb(1, 1, 1), {p})"))
        for lam in ((A, B), (A + B, -B)):                                         # λ and its conjugate
            e = closed_form(red(lam, 6))
            x = mul(UNITS[e], lam, 10 ** 9)
            x = tuple(v - 10 ** 9 if v > 10 ** 8 else v for v in x)
            assert 2 * x[0] + x[1] == ap, (p, lam)
            split += 1
    print(f"transcription check: Tr F(λ)λ = a_p at {split} generators of split p < 3000, a_p = 0 at {inert} inert p")


if __name__ == "__main__":
    main()
